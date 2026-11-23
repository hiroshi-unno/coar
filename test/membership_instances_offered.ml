(* The qualifier generator's [families.membership_instances]: a precondition
 * [forall q. G(q) => t(q) = k1 \/ t(q) = k2] stated inside a clause is offered
 * at every parameter [x] of its bound's sort, as the ONE qualifier
 * [t(x) = k1 \/ t(x) = k2].  The family is off by default (it adds vocabulary
 * only, and gained nothing on the input it was built for), so this pins that
 * the variant still does what it says.  What is held, on a three-clause
 * problem over one unknown [P : Int -> Bool] whose first clause carries the
 * precondition [forall q. q < x \/ 2 * q = 4 \/ 2 * q = 8]:
 *
 *   read:    [MembershipFacts.facts] reads exactly one fact off the problem's
 *            formulas, a two-way disjunction, and [MembershipFacts.instances]
 *            puts [P]'s parameter in place of [q];
 *   on:      with the switch on, [extracted_qualifiers] holds that instance
 *            for [P], with its parameter position as its ids, as one
 *            qualifier (compared by its printed form);
 *   off:     with the switch off, it does not: the extraction offers the
 *            equations only as separate atoms.
 *
 * No solver is run beyond what the generator's extraction asks.  Build and run
 * from the repository root with
 *   dune build test/membership_instances_offered.exe
 *   ./_build/default/test/membership_instances_offered.exe *)

open Core
open Ast
open Ast.LogicOld
open Common.Ext

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

let input =
  String.concat ~sep:"\n"
    [
      "(set-logic HORN)";
      "(declare-fun P (Int) Bool)";
      "(assert (forall ((x Int)) (=> (and (= x 0) (forall ((q Int)) (or (< q \
       x) (= (* 2 q) 4) (= (* 2 q) 8)))) (P x))))";
      "(assert (forall ((x Int)) (=> (P x) (P (+ x 1)))))";
      "(assert (forall ((x Int)) (=> (and (P x) (< x 0)) false)))";
      "(check-sat)";
    ]

let parse_text text =
  let file = Filename_unix.temp_file "membership_instances" ".smt2" in
  Out_channel.write_all file ~data:text;
  let res =
    PCSP.Problem.to_cnf
    @@ PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file
  in
  Sys_unix.remove file;
  res

let base_cfg =
  match
    Qualifier.Generator.Config.load_ext_file
      (Common.Util.ExtFile.Filename "./config/pcsat/qualifier/tb_cell.json")
  with
  | Ok (Common.Util.ExtFile.Instance c) -> c
  | Ok _ -> failwith "config not loaded"
  | Error e -> failwith (Error.to_string_hum e)

(* the printed qualifiers the generator extracts for each unknown, with the
   family on or off *)
let extracted ~on pcsp =
  let module G =
    Qualifier.Generator.Make
      (struct
        let config =
          {
            base_cfg with
            Qualifier.Generator.Config.families =
              { base_cfg.families with membership_instances = on };
          }
      end)
      (struct
        let problem = pcsp
      end)
  in
  G.extracted_qualifiers

let printed quals =
  Set.Poly.map quals ~f:(fun (ids, phi) ->
      (Set.to_list ids, Formula.str_of phi))

let () =
  let pcsp = parse_text input in
  let facts =
    PCSatCommon.MembershipFacts.facts
      (Set.to_list (PCSP.Problem.old_formulas_of pcsp))
  in
  check "read: exactly one fact" (List.length facts = 1);
  List.iter facts ~f:(fun f ->
      check "read: the fact is a two-way disjunction"
        (List.length
           (Formula.disjuncts_list_of f.PCSatCommon.MembershipFacts.disj)
        = 2));
  let on = extracted ~on:true pcsp and off = extracted ~on:false pcsp in
  let unknowns = Map.Poly.to_alist (PCSP.Problem.senv_of pcsp) in
  check "one unknown" (List.length unknowns = 1);
  List.iter unknowns ~f:(fun (x, s) ->
      let params =
        sort_env_list_of_sorts
          (List.map (Logic.Sort.args_of s) ~f:Logic.ExtTerm.to_old_sort)
      in
      let insts = PCSatCommon.MembershipFacts.instances facts params in
      check "read: one instance at the parameter" (List.length insts = 1);
      let want =
        List.map insts ~f:(fun (i, phi) -> ([ i ], Formula.str_of phi))
      in
      let quals m =
        match Map.Poly.find m (Ident.tvar_to_pvar x) with
        | Some qs -> printed qs
        | None -> Set.Poly.empty
      in
      let q_on = quals on and q_off = quals off in
      List.iter want ~f:(fun (ids, s) ->
          check
            (sprintf "on: %s offers %s" (Ident.name_of_tvar x) s)
            (Set.mem q_on (ids, s));
          check
            (sprintf "off: %s does not offer %s" (Ident.name_of_tvar x) s)
            (not (Set.mem q_off (ids, s))));
      printf "%s: %d qualifiers on, %d off\n" (Ident.name_of_tvar x)
        (Set.length q_on) (Set.length q_off));
  printf "%d checks, %d failed\n" (!ok + !bad) !bad;
  if !bad > 0 then Stdlib.exit 1
