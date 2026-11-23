open Core
open Ast
open Ast.LogicOld

module V = PCSatCommon.VersionSpace

let example n =
  let atom =
    ExAtom.mk_papp (Ident.Pvar "P") [ T_int.SInt ] [ T_int.from_int n ]
  in
  (ExClause.mk_unit_pos atom, Set.Poly.empty)

let () =
  let examples =
    List.init 5_000 ~f:example |> Set.Poly.of_list
  in
  V.clear_example_multiplicity_counts ();
  List.init 8 ~f:(fun _ -> Domain.spawn (fun () -> V.count_examples examples))
  |> List.iter ~f:Domain.join;
  let received, distinct, max_mult = V.example_multiplicity_counts () in
  if received <> 40_000 then failwithf "received %d, expected 40000" received ();
  if distinct <> 5_000 then failwithf "distinct %d, expected 5000" distinct ();
  if max_mult <> 8 then failwithf "max %d, expected 8" max_mult ();
  V.clear_exdedup_nf_cache ();
  let ex = fst (example 7) in
  let forms =
    List.init 8 ~f:(fun _ ->
        Domain.spawn (fun () ->
            List.init 2_500 ~f:(fun _ ->
                ExClause.str_of (V.exdedup_normal_form ex))))
    |> List.concat_map ~f:Domain.join
  in
  if V.exdedup_nf_cache_size () <> 1 then
    failwithf "exdedup cache size %d, expected 1" (V.exdedup_nf_cache_size ()) ();
  if not (List.for_all forms ~f:(String.equal (List.hd_exn forms))) then
    failwith "exdedup normal forms differ";
  printf "5 version-space diagnostic concurrency checks, 0 violations\n"
