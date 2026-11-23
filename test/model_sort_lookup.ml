(* Is a model read by name AND sort, never by name alone?

   A Z3 context is pooled and keeps the declarations of every query that ran
   on it, and clause variables are named per clause, so one name exists at two
   sorts in one context and a model can offer it at a sort the reader did not
   ask for.  Every reader goes through the accessors checked here:

   1. [LogicOld.model_find model (x, s)] returns only an entry of [x] at a sort
      printing as [s] (the first such), and [None] when there is none -- on
      3000 random models over a pool of four names at three sorts, against a
      reference scan, and with every answer traced back to an entry of the
      requested sort;
   2. [LogicOld.model_restrict ~target] drops exactly the entries [target]
      holds at another sort, and [model_subst] / [model_assigned_subst] never
      bind a name of [target] to a value of another sort;
   3. [Z3interface.restrict_model_to_query] keeps an entry the query uses only
      at the query's sort, keeps a name the query does not use only when the
      model holds it once, and returns a collision-free model unchanged
      (physically);
   4. [Logic.model_find] and [Logic.model_table] agree with a reference scan by
      name and sort (the table replaced a by-name table on the synthesis
      path);
   5. live, through the pooled context of [Z3interface.check_sat ~id:None]:
      after a query declaring [x0 : Bool], a query over [x0 : Int] gets a
      model that holds [x0] at [Int] only.

   Build and run with
     dune build test/model_sort_lookup.exe && ./_build/default/test/model_sort_lookup.exe *)
open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    printf "VIOLATION: %s\n" name)

let var i = Ident.Tvar (sprintf "x%d" i)
let sorts = [| T_int.SInt; T_bool.SBool; T_real.SReal |]

let value_of st s =
  if Random.State.int st 4 = 0 then None
  else
    let k = Random.State.int st 1000 in
    Some
      (match s with
      | T_bool.SBool -> T_bool.make (k mod 2 = 0)
      | T_real.SReal -> T_real.mk_real (Q.of_int k)
      | _ -> T_int.mk_int (Z.of_int k))

let elem st : sort_bind * Term.t option =
  let s = sorts.(Random.State.int st 3) in
  ((var (Random.State.int st 4), s), value_of st s)

let same_sort a b = String.equal (Term.str_of_sort a) (Term.str_of_sort b)

let reference (model : model) (x, s) =
  List.find_map model ~f:(fun ((y, s'), v) ->
      if Stdlib.(x = y) && same_sort s s' then Some v else None)

(* the sort a closed value of this test denotes *)
let sort_of_value t = Term.sort_of t

let () =
  (* 1. model_find against the reference, and no answer of another sort *)
  let st = Random.State.make [| 11 |] in
  let collided = ref 0 in
  for _ = 1 to 3000 do
    let model = List.init (Random.State.int st 12) ~f:(fun _ -> elem st) in
    let names = List.map model ~f:(fun ((x, _), _) -> x) in
    let pairs = List.map model ~f:(fun ((x, s), _) -> (x, Term.str_of_sort s)) in
    if
      List.length (List.dedup_and_sort names ~compare:Stdlib.compare)
      < List.length (List.dedup_and_sort pairs ~compare:Stdlib.compare)
    then incr collided;
    List.iter (List.init 5 ~f:var) ~f:(fun x ->
        Array.iter sorts ~f:(fun s ->
            let got = model_find model (x, s) in
            check
              (sprintf "model_find %s : %s differs from the reference"
                 (Ident.name_of_tvar x) (Term.str_of_sort s))
              (match (got, reference model (x, s)) with
              | None, None -> true
              | Some a, Some b -> Option.equal Stdlib.( = ) a b
              | _ -> false);
            match model_value model (x, s) with
            | Some t ->
                check "model_value returned a value of another sort"
                  (same_sort (sort_of_value t) s)
            | None -> ()))
  done;
  check
    (sprintf "random models holding a name at two sorts: %d" !collided)
    (!collided > 1000);
  (* 2. restrict / subst over a target *)
  let x0 = var 0 and x1 = var 1 and x2 = var 2 in
  let model : model =
    [
      ((x0, T_bool.SBool), Some (T_bool.mk_true ()));
      ((x0, T_int.SInt), Some (T_int.mk_int (Z.of_int 5)));
      ((x1, T_bool.SBool), Some (T_bool.mk_false ()));
      ((x2, T_int.SInt), None);
    ]
  in
  let target = Set.Poly.of_list [ (x0, T_int.SInt); (x1, T_int.SInt) ] in
  let restricted = model_restrict ~target model in
  check "model_restrict keeps x0 at Int only, drops x1 at Bool, keeps x2"
    (List.equal
       (fun ((a, s), _) ((b, s'), _) -> Stdlib.(a = b) && same_sort s s')
       restricted
       [ ((x0, T_int.SInt), None); ((x2, T_int.SInt), None) ]);
  check "model_restrict on an empty target is the identity"
    (phys_equal (model_restrict ~target:Set.Poly.empty model) model);
  let sub = model_subst ~target model in
  check "model_subst binds x0 to the Int value"
    (match Map.Poly.find sub x0 with
    | Some t -> Stdlib.(t = T_int.mk_int (Z.of_int 5))
    | None -> false);
  check "model_subst leaves x1 unbound (only a Bool entry)"
    (not (Map.Poly.mem sub x1));
  let asub = model_assigned_subst ~target model in
  check "model_assigned_subst binds x0 to the Int value, not x2"
    ((match Map.Poly.find asub x0 with
     | Some t -> Stdlib.(t = T_int.mk_int (Z.of_int 5))
     | None -> false)
    && not (Map.Poly.mem asub x2));
  (* 3. the boundary restriction *)
  let q = Formula.eq (Term.mk_var x0 T_int.SInt) (T_int.mk_int (Z.of_int 5)) in
  let y = Ident.Tvar "y" and z = Ident.Tvar "z" in
  let m3 : model =
    [
      ((x0, T_bool.SBool), Some (T_bool.mk_true ()));
      ((x0, T_int.SInt), Some (T_int.mk_int (Z.of_int 5)));
      ((y, T_bool.SBool), Some (T_bool.mk_true ()));
      ((y, T_int.SInt), Some (T_int.mk_int Z.one));
      ((z, T_int.SInt), Some (T_int.mk_int Z.one));
    ]
  in
  let r3 = Z3Smt.Z3interface.restrict_model_to_query [ q ] m3 in
  check "restrict_model_to_query: x0 at the query's sort, z kept, y dropped"
    (List.equal
       (fun ((a, s), _) ((b, s'), _) -> Stdlib.(a = b) && same_sort s s')
       r3
       [ ((x0, T_int.SInt), None); ((z, T_int.SInt), None) ]);
  let m3' : model =
    [
      ((x0, T_int.SInt), Some (T_int.mk_int (Z.of_int 5)));
      ((z, T_bool.SBool), Some (T_bool.mk_true ()));
    ]
  in
  check "restrict_model_to_query returns a collision-free model unchanged"
    (phys_equal (Z3Smt.Z3interface.restrict_model_to_query [ q ] m3') m3');
  let m3'' : model = [ ((x0, T_bool.SBool), Some (T_bool.mk_true ())) ] in
  check "restrict_model_to_query drops a lone entry at a sort the query does \
         not use its name at"
    (List.is_empty (Z3Smt.Z3interface.restrict_model_to_query [ q ] m3''));
  (* 4. the new term language *)
  let st = Random.State.make [| 13 |] in
  let lsorts = [| Logic.IntTerm.SInt; Logic.BoolTerm.SBool |] in
  for _ = 1 to 2000 do
    let model : Logic.model =
      List.init (Random.State.int st 12) ~f:(fun _ ->
          let s = lsorts.(Random.State.int st 2) in
          ( (var (Random.State.int st 4), s),
            if Random.State.int st 4 = 0 then None
            else Some (Logic.IntTerm.mk_int (Z.of_int (Random.State.int st 9))) ))
    in
    let tbl = Logic.model_table model in
    List.iter (List.init 5 ~f:var) ~f:(fun x ->
        Array.iter lsorts ~f:(fun s ->
            let refv =
              List.find_map model ~f:(fun ((y, s'), v) ->
                  if Stdlib.(x = y) && Stdlib.(s = s') then Some v else None)
            in
            let eq = Option.equal (Option.equal Stdlib.( = )) in
            check "Logic.model_find differs from the reference"
              (eq (Logic.model_find model (x, s)) refv);
            check "Logic.model_table differs from the reference"
              (eq (Logic.model_table_find tbl (x, s)) refv)))
  done;
  (* 5. live, through the pooled context *)
  let fenv = Map.Poly.empty in
  let qb = Formula.of_bool_term (Term.mk_var x0 T_bool.SBool) in
  (match Z3Smt.Z3interface.check_sat ~id:None fenv [ qb ] with
  | `Sat m ->
      check "live: the Bool query's model holds x0 at Bool"
        (Option.is_some (model_find m (x0, T_bool.SBool)))
  | _ -> check "live: the Bool query is sat" false);
  match Z3Smt.Z3interface.check_sat ~id:None fenv [ q ] with
  | `Sat m ->
      check "live: the Int query's model holds x0 at Int"
        (Option.is_some (model_find m (x0, T_int.SInt)));
      check "live: the Int query's model holds x0 at no other sort"
        (List.for_all m ~f:(fun ((y, s), _) ->
             (not Stdlib.(y = x0)) || same_sort s T_int.SInt));
      printf "%d ok, %d failed\n" !ok !bad;
      if !bad > 0 then exit 1
  | _ ->
      check "live: the Int query is sat" false;
      printf "%d ok, %d failed\n" !ok !bad;
      exit 1
