(* Does the clause-definition substitution behind [Evaluator.subst_var_definitions]
   and [Evaluator.subst_seq_definitions] give exactly what it gave before its sibling
   context was answered from occurrence counts?

   The definition law is applied at a disjunction only to a variable free nowhere
   outside it; the earlier code built, for each of n siblings, the union of the
   other siblings' free variables (quadratic in n), and the current one counts in
   how many siblings each variable occurs.  The reference below is the earlier code,
   copied.  Checked: on 3000 random clauses -- nested conjunctions and disjunctions
   of definitions [x != t], their [not (x = t)] spelling and bounds over six
   variables -- both settings ([conjunct_siblings] true and false) give the same
   formula, structurally; then one clause of 1500 disjuncts is timed both ways
   (information).

   Build and run with
     dune build test/clause_definitions_linear.exe && ./_build/default/test/clause_definitions_linear.exe *)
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

let reference_subst_clause_definitions ?(conjunct_siblings = true) ~accept phi =
  let def_of x sort t =
    if accept sort t && not (Set.mem (Term.tvs_of t) x) then Some (x, t)
    else None
  in
  let definition = function
    | Formula.UnaryOp
        ( Formula.Not,
          Formula.Atom (Atom.App (Predicate.Psym T_bool.Eq, [ t1; t2 ], _), _),
          _ )
    | Formula.Atom (Atom.App (Predicate.Psym T_bool.Neq, [ t1; t2 ], _), _) -> (
        match (t1, t2) with
        | Term.Var (x, sort, _), t when Option.is_some (def_of x sort t) ->
            def_of x sort t
        | t, Term.Var (x, sort, _) -> def_of x sort t
        | _ -> None)
    | _ -> None
  in
  let changed = ref false in
  (* [ctx] holds the variables free somewhere outside the current subformula *)
  let rec go ctx phi =
    match phi with
    | Formula.BinaryOp (Formula.And, _, _, _) ->
        Formula.and_of
        @@
        if conjunct_siblings then
          with_siblings ctx @@ Formula.conjuncts_list_of phi
        else List.map ~f:(go ctx) @@ Formula.conjuncts_list_of phi
    | Formula.BinaryOp (Formula.Or, _, _, _) ->
        let rec elim ds =
          match
            List.find_mapi ds ~f:(fun k d ->
                match definition d with
                | Some (x, t) when not (Set.mem ctx x) -> Some (k, x, t)
                | _ -> None)
          with
          | None -> ds
          | Some (k, x, t) ->
              changed := true;
              let sub = Map.Poly.singleton x t in
              elim
              @@ List.filter_mapi ds ~f:(fun k' d ->
                  if k = k' then None else Some (Formula.subst sub d))
        in
        Formula.or_of @@ with_siblings ctx @@ elim
        @@ Formula.disjuncts_list_of phi
    | _ -> phi
  and with_siblings ctx fs =
    List.mapi fs ~f:(fun k f ->
        go
          (List.foldi fs ~init:ctx ~f:(fun k' acc g ->
               if k = k' then acc else Set.union acc (Formula.tvs_of g)))
          f)
  in
  let phi' = go Set.Poly.empty (Formula.nnf_of phi) in
  if !changed then phi' else phi


let var i = Term.mk_var (Ident.Tvar (sprintf "x%d" i)) T_int.SInt
let int n = T_int.mk_int (Z.of_int n)

let rec gen st depth =
  let r = Random.State.int st 10 in
  if depth = 0 || r < 5 then
    let i = Random.State.int st 6 in
    match Random.State.int st 4 with
    | 0 ->
        Formula.neq (var i)
          (if Random.State.bool st then int (Random.State.int st 5)
           else T_int.mk_add (var (Random.State.int st 6)) (int 1))
    | 1 -> Formula.mk_neg (Formula.eq (var i) (var (Random.State.int st 6)))
    | _ -> Formula.geq (var i) (int (Random.State.int st 5))
  else
    let n = 2 + Random.State.int st 4 in
    let fs = List.init n ~f:(fun _ -> gen st (depth - 1)) in
    if r < 8 then Formula.or_of fs else Formula.and_of fs

let () =
  let st = Random.State.make [| 7 |] in
  let differ = ref 0 and changed = ref 0 in
  for _ = 1 to 3000 do
    let phi = gen st 3 in
    List.iter [ true; false ] ~f:(fun conjunct_siblings ->
        let accept _ _ = true in
        let a =
          reference_subst_clause_definitions ~conjunct_siblings ~accept phi
        in
        let b =
          if conjunct_siblings then
            Evaluator.subst_clause_definitions ~accept phi
          else Evaluator.subst_var_definitions phi
        in
        if not (Stdlib.( == ) a phi) then incr changed;
        if not (Stdlib.( = ) a b) then incr differ)
  done;
  check (sprintf "random clauses: %d of 6000 differ" !differ) (!differ = 0);
  check (sprintf "the generator reaches the rewrite (%d rewritten)" !changed)
    (!changed > 100);
  (* one wide clause, timed *)
  let wide =
    Formula.or_of
      (List.init 1500 ~f:(fun k ->
           if k % 100 = 0 then Formula.neq (var (k % 6)) (int k)
           else Formula.geq (var (k % 6)) (int k)))
  in
  let time f =
    let t0 = Time_float.now () in
    let r = f () in
    (r, Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) t0))
  in
  let a, ta =
    time (fun () ->
        reference_subst_clause_definitions ~conjunct_siblings:false
          ~accept:(fun _ _ -> true) wide)
  in
  let b, tb = time (fun () -> Evaluator.subst_var_definitions wide) in
  check "wide clause: same formula" (Stdlib.( = ) a b);
  printf "wide clause (information): reference %.3f s, current %.3f s\n" ta tb;
  printf "clause_definitions_linear: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
