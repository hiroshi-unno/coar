(* The side condition of the pfwnCSP-to-UCHC translation ([MuCyc.PfwnUchc]),
   checked on its output for every clause file of the relational corpus.

   The translation is sound for refutation only under two conditions the
   output must show, independently of how the translation built it:
   (1) no rank enters a refuter's instance: every atom that mentions a rank
       variable mentions rank variables and constants only (the guards
       [0 <= m < n], [m = n], [m >= 0]), and a carrier application carries
       ranks in its rank positions and nothing else there, and no rank in its
       state positions.  A refuter that may pick a loop count equal to the
       rank wins against every finite rank on a system that a well-founded
       relation of height omega + 1 solves, so a rank in a state position or
       in a clause's constraint would make a satisfiable input refutable.
   (2) every clause of the translated system has no existential witness, the
       class the ranked refutation decides; the UCHC reader's own conversion
       is asked, so a change to the translated shape that the reader turns
       into witnesses is seen.
   Each file is translated in four variants (well-founded projection on or
   off, Boolean split on or off).  A refusal is counted and is not a failure
   (the file is outside the translation's shapes); a refusal that names the
   side condition is a failure.

   Build and run from the repository root with
     dune build test/pfwn_uchc_side.exe && ./_build/default/test/pfwn_uchc_side.exe
   Expected: no line starting with FAIL, and a last line "DONE ... fail=0". *)

open Core
open Ast
open Ast.LogicOld

let fails = ref 0
let passes = ref 0
let refused = ref 0

let fail fmt =
  Printf.ksprintf
    (fun s ->
      incr fails;
      print_endline ("FAIL " ^ s))
    fmt

let rec clp_files dir =
  Sys_unix.readdir dir |> Array.to_list
  |> List.sort ~compare:String.compare
  |> List.concat_map ~f:(fun f ->
      let p = Filename.concat dir f in
      if Sys_unix.is_directory_exn p then clp_files p
      else if String.is_suffix f ~suffix:".clp" then [ p ]
      else [])

let check_side file label (tr : MuCyc.PfwnUchc.t) =
  let ranks = tr.rank_vars in
  let carriers = List.map tr.carriers ~f:fst in
  let ok = ref true in
  List.iter tr.phis ~f:(fun phi ->
      let pos, neg = Formula.atoms_of phi in
      Set.iter (Set.union pos neg) ~f:(fun atm ->
          match atm with
          | Atom.App (Predicate.Var (p, _), args, _)
            when List.mem carriers p ~equal:Ident.pvar_equal ->
              let k = List.length args - tr.ranks in
              List.iteri args ~f:(fun i t ->
                  let vs = Term.tvs_of t in
                  if i < k then (
                    if not (Set.is_empty (Set.inter vs ranks)) then (
                      ok := false;
                      fail "%s %s: a rank in a state position: %s" file label
                        (Atom.str_of atm)))
                  else if not (Set.is_subset vs ~of_:ranks) then (
                    ok := false;
                    fail "%s %s: a non-rank in a rank position: %s" file label
                      (Atom.str_of atm)))
          | _ ->
              let vs = Atom.tvs_of atm in
              if
                (not (Set.is_empty (Set.inter vs ranks)))
                && not (Set.is_subset vs ~of_:ranks)
              then (
                ok := false;
                fail "%s %s: an atom mixes a rank with other variables: %s"
                  file label (Atom.str_of atm))));
  (* (2): the reader's clause system has no witness *)
  (match
     MuCyc.UchcRefine.system_of ~print:(fun _ -> ()) tr.phis tr.exi_senv
   with
  | exception Common.Refusal.Refused msg ->
      ok := false;
      fail "%s %s: the UCHC reader refused the translation: %s" file label msg
  | preds, _, _ ->
      Map.Poly.iteri preds ~f:(fun ~key ~data:(pr : MuCyc.UchcRefine.pred) ->
          Array.iter pr.clauses ~f:(fun cl ->
              if not (List.is_empty cl.ex) then (
                ok := false;
                fail "%s %s: a clause of %s with a witness" file label
                  (Ident.name_of_pvar key)))));
  if !ok then incr passes

let () =
  let files = clp_files "benchmarks/pfwnCSP/cav2021rel" in
  if List.is_empty files then (
    print_endline "FAIL no input file (run from the repository root)";
    exit 1);
  List.iter files ~f:(fun file ->
      let pcsp = PCSP.Parser.from_clp_file ~print:(fun _ -> ()) file in
      List.iter
        [ (true, false); (false, false); (true, true); (false, true) ]
        ~f:(fun (projection, split_bools) ->
          let label =
            sprintf "projection=%b split=%b" projection split_bools
          in
          match
            MuCyc.PfwnUchc.translate ~print:(fun _ -> ()) ~projection
              ~split_bools pcsp
          with
          | exception Common.Refusal.Refused msg ->
              if String.is_substring msg ~substring:"side condition" then
                fail "%s %s: %s" file label msg
              else (
                incr refused;
                printf "REFUSED %s %s: %s\n" file label msg)
          | tr -> check_side file label tr));
  printf "DONE files=%d pass=%d refused=%d fail=%d\n" (List.length files)
    !passes !refused !fails;
  exit (if !fails = 0 then 0 else 1)
