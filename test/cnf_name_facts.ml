(* Does the function-reconstruction pre-check read off the facts of the names
   form ([Logic.cnf_name_facts]) what it read off the set of pairs?  Held:
   (1) on random sets of pairs, the facts built by the algebra (a union over
   pairs of the product of their one-atom facts) equal the facts computed
   from the definitions ([cnf_name_facts_of_pairs]); (2) on random formulas
   over unknowns of arity 0, 1 and 2 (atoms of both polarities, pure
   comparisons, conjunctions, disjunctions, Boolean equalities),
   [cnf_pvar_name_facts_of] equals the facts of [cnf_pvar_name_ids_of]'s set
   under the same naming; (3) on random problems of such formulas,
   [RecFunReconstruct.precheck] returns what [precheck_by_image] returns,
   with and without compositions, and both outcomes occur.  Mutation: facts
   of a set with one pair dropped differ from the full set's on some case,
   so the comparison can fail.

   Build and run from the repository root with
     dune build test/cnf_name_facts.exe && ./_build/default/test/cnf_name_facts.exe *)

open Core
open Common.Ext
open Ast
module B = Logic.BoolTerm
module R = PCSatCommon.RecFunReconstruct

let oks = ref 0
let fails = ref 0

let check name ok =
  if ok then incr oks
  else (
    incr fails;
    printf "FAIL %s\n" name)

let equal_facts (f1 : Logic.cnf_name_facts) (f2 : Logic.cnf_name_facts) =
  let rel = Map.equal Set.equal in
  Bool.equal f1.nonempty f2.nonempty
  && Set.equal f1.pos f2.pos && Set.equal f1.neg f2.neg
  && ((not f1.nonempty) || Set.equal f1.always_pos f2.always_pos)
  && rel f1.co_pos f2.co_pos
  && Set.equal f1.neg_only f2.neg_only
  && Set.equal f1.accompanied f2.accompanied
  && rel f1.pos_with f2.pos_with
  && rel f1.neg_only_with_pos f2.neg_only_with_pos

let facts_by_algebra pairs =
  List.fold pairs ~init:B.cnf_name_facts_empty ~f:(fun acc (ps, ns) ->
      let c =
        List.fold ns
          ~init:
            (List.fold ps ~init:B.cnf_name_facts_unit ~f:(fun f a ->
                 B.cnf_name_facts_product f (B.cnf_name_facts_pos a)))
          ~f:(fun f g -> B.cnf_name_facts_product f (B.cnf_name_facts_neg g))
      in
      B.cnf_name_facts_union acc c)

let random_subset rng n =
  List.filter (List.init n ~f:Fn.id) ~f:(fun _ -> Random.State.int rng 3 = 0)

let preds = List.init 6 ~f:(fun i -> (Ident.Tvar (sprintf "P%d" i), i mod 3))
let xs = List.init 2 ~f:(fun i -> Ident.Tvar (sprintf "x%d" i))

let exi_senv =
  Map.Poly.of_alist_exn
    (List.map preds ~f:(fun (p, ar) ->
         ( p,
           Logic.Sort.mk_fun
             (List.init ar ~f:(fun _ -> Logic.IntTerm.SInt)
             @ [ Logic.BoolTerm.SBool ]) )))

let uni_senv =
  Map.Poly.of_alist_exn (List.map xs ~f:(fun x -> (x, Logic.IntTerm.SInt)))

let rand_x rng =
  Logic.ExtTerm.mk_var (List.random_element_exn ~random_state:rng xs)

let rec random_term rng ~npreds depth =
  if depth = 0 || Random.State.int rng 5 = 0 then
    if Random.State.int rng 4 > 0 then
      let p, ar = List.nth_exn preds (Random.State.int rng npreds) in
      let a =
        if ar = 0 then Logic.ExtTerm.mk_var p
        else Logic.ExtTerm.mk_var_app p (List.init ar ~f:(fun _ -> rand_x rng))
      in
      if Random.State.bool rng then a else B.neg_of a
    else
      Logic.ExtTerm.geq_of (rand_x rng)
        (Logic.ExtTerm.mk_int (Z.of_int (Random.State.int rng 5)))
  else
    match Random.State.int rng 7 with
    | 0 ->
        B.mk_apps
          (B.mk_eq Logic.BoolTerm.SBool)
          [
            random_term rng ~npreds (depth - 1);
            random_term rng ~npreds (depth - 1);
          ]
    | k ->
        let args =
          List.init
            (2 + Random.State.int rng 2)
            ~f:(fun _ -> random_term rng ~npreds (depth - 1))
        in
        if k <= 3 then B.and_of args else B.or_of args

let () =
  let rng = Random.State.make [| 30102026 |] in
  (* (1) the algebra against the definitions, and the mutation *)
  let mutant_differs = ref 0 in
  for i = 1 to 3000 do
    let pairs =
      List.init (Random.State.int rng 6) ~f:(fun _ ->
          (random_subset rng 5, random_subset rng 5))
    in
    let reference = B.cnf_name_facts_of_pairs pairs in
    check (sprintf "pairs %d" i)
      (equal_facts (facts_by_algebra pairs) reference);
    match pairs with
    | _ :: rest
      when not (equal_facts (B.cnf_name_facts_of_pairs rest) reference) ->
        incr mutant_differs
    | _ -> ()
  done;
  check
    (sprintf "a dropped pair changes the facts (%d cases)" !mutant_differs)
    (!mutant_differs > 1000);
  (* (2) the walk over formulas *)
  for i = 1 to 1500 do
    let t = B.nnf_of (random_term rng ~npreds:6 (2 + Random.State.int rng 4)) in
    let ids = Hashtbl.Poly.create () in
    let id_of x =
      match Hashtbl.Poly.find ids x with
      | Some i -> i
      | None ->
          let i = Hashtbl.Poly.length ids in
          Hashtbl.Poly.set ids ~key:x ~data:i;
          i
    in
    let image = B.cnf_pvar_name_ids_of id_of exi_senv uni_senv t in
    let facts = B.cnf_pvar_name_facts_of id_of exi_senv uni_senv t in
    check (sprintf "formula %d" i)
      (equal_facts facts (B.cnf_name_facts_of_pairs (Set.to_list image)))
  done;
  (* (3) the pre-check *)
  let some = ref 0 and none = ref 0 in
  for i = 1 to 1500 do
    let formulas =
      List.init
        (1 + Random.State.int rng 4)
        ~f:(fun _ ->
          (uni_senv, random_term rng ~npreds:6 (1 + Random.State.int rng 4)))
    in
    let pcsp =
      PCSP.Problem.of_formulas
        ~params:(PCSP.Params.make exi_senv)
        (Set.Poly.of_list formulas)
    in
    List.iter [ false; true ] ~f:(fun compose ->
        let r = R.precheck ~compose pcsp in
        let r' = R.precheck_by_image ~compose pcsp in
        (match r with Some _ -> incr some | None -> incr none);
        check
          (sprintf "problem %d compose=%b" i compose)
          (Option.equal
             (List.equal (fun (p, w) (p', w') ->
                  Stdlib.(p = p') && String.equal w w'))
             r r'))
  done;
  check
    (sprintf "both outcomes (%d some, %d none)" !some !none)
    (!some > 100 && !none > 100);
  printf "%d ok, %d failed\n" !oks !fails;
  if !fails > 0 then exit 1
