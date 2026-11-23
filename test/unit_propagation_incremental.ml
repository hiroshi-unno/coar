(* Does the incremental unit propagation give the reference implementation's answer?
 *
 * [ExClauseSet.unit_propagation_incremental] indexes the units (ground atoms by a hash of the
 * whole atom, parametric ones by predicate) and re-simplifies only the undecided clauses a new
 * unit can reach; [ExClauseSet.unit_propagation_reference] re-simplifies every clause against
 * every unit in every round.  The contract is the same answer: the same positive, negative and
 * undecided examples, each with the same sources, or the same conflicting atoms.
 *
 * Inputs: random example sets over P(int), Q(int), R(int, int) mixing ground atoms, parametric
 * atoms (a parameter alone, plus one, repeated across arguments, with a dontcare name or not), a
 * guarded parametric atom (no first-order form, so it is matched by equality) and an unknown as
 * an argument; units of both polarities, some of them the same atom with different sources, so
 * which unit removes a literal decides the sources; and two structured families: the ladder of
 * two-headed clauses and a chain P(i) => P(i+1) of the length the seeded primal examples reach,
 * timed for both implementations.
 *
 * Build and run with
 *   dune build test/unit_propagation_incremental.exe && ./_build/default/test/unit_propagation_incremental.exe *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

let int n = T_int.mk_int (Z.of_int n)
let isorts n = List.init n ~f:(fun _ -> T_int.SInt)
let sk = Ident.Tvar "sk"
let unknowns = Set.Poly.singleton sk

let papp name args =
  ExAtom.mk_papp (Ident.Pvar name) (isorts (List.length args)) args

let ppapp ?(guard = Formula.mk_true ()) x name args =
  ExAtom.mk_ppapp
    (Map.Poly.singleton x T_int.SInt, guard)
    (Ident.Pvar name)
    (isorts (List.length args))
    args

let clause pos neg =
  ExClause.canon
    {
      ExClause.positive = Set.Poly.of_list pos;
      negative = Set.Poly.of_list neg;
    }

let random_atom st =
  let pred = [| "P"; "Q"; "R" |].(Random.State.int st 3) in
  let arity = if String.equal pred "R" then 2 else 1 in
  let const () = int (Random.State.int st 4) in
  match Random.State.int st 10 with
  | 0 | 1 | 2 | 3 -> papp pred (List.init arity ~f:(fun _ -> const ()))
  | 4 | 5 | 6 ->
      let x =
        if Random.State.bool st then Ident.mk_dontcare "1" else Ident.Tvar "x"
      in
      let v = Term.mk_var x T_int.SInt in
      let arg () =
        match Random.State.int st 3 with
        | 0 -> v
        | 1 -> T_int.mk_add v (int 1)
        | _ -> const ()
      in
      let args = List.init arity ~f:(fun _ -> arg ()) in
      if List.exists args ~f:(fun t -> not (Set.is_empty (Term.tvs_of t))) then
        ppapp x pred args
      else papp pred args
  | 7 ->
      let x = Ident.Tvar "x" in
      let v = Term.mk_var x T_int.SInt in
      ppapp
        ~guard:(Formula.mk_atom (T_int.mk_geq v (int 1)))
        x pred
        (v :: List.init (arity - 1) ~f:(fun _ -> const ()))
  | 8 ->
      papp pred
        (Term.mk_var sk T_int.SInt
        :: List.init (arity - 1) ~f:(fun _ -> const ()))
  | _ -> papp pred (List.init arity ~f:(fun _ -> const ()))

let sources = List.init 6 ~f:(fun i -> clause [ papp "S" [ int i ] ] [])

let random_srcs st ex =
  ex :: List.filter sources ~f:(fun _ -> Random.State.int st 4 = 0)

let random_instance st =
  let units n pos =
    List.init n ~f:(fun _ ->
        let a = random_atom st in
        if pos then clause [ a ] [] else clause [] [ a ])
  in
  let tag exs =
    Set.Poly.of_list
    @@ List.concat_map exs ~f:(fun ex ->
        (* the same unit twice with different sources, now and then *)
        if Random.State.int st 5 = 0 then
          [ (ex, random_srcs st ex); (ex, random_srcs st ex) ]
        else [ (ex, random_srcs st ex) ])
  in
  let undecided =
    List.init (Random.State.int st 14) ~f:(fun _ ->
        let n = 1 + Random.State.int st 3 in
        let lits =
          List.init n ~f:(fun _ -> (Random.State.bool st, random_atom st))
        in
        clause
          (List.filter_map lits ~f:(fun (p, a) -> if p then Some a else None))
          (List.filter_map lits ~f:(fun (p, a) -> if p then None else Some a)))
  in
  ( tag (units (Random.State.int st 4) true),
    tag (units (Random.State.int st 4) false),
    tag undecided )

let kind = function
  | `Unsat c when Set.is_empty c -> "unsat by an empty clause"
  | `Unsat _ -> "unsat by conflicting units"
  | `Result (p, n, _) when Set.length p + Set.length n > 0 -> "result"
  | `Result _ -> "result with no unit"

let compare_on name (pos, neg, und) =
  let run f =
    try Ok (f unknowns pos neg und) with e -> Error (Exn.to_string e)
  in
  let reference = run ExClauseSet.unit_propagation_reference in
  let incremental = run ExClauseSet.unit_propagation_incremental in
  match (reference, incremental) with
  | Ok r, Ok i ->
      check name (ExClauseSet.same_propagation_result r i);
      Some (kind r)
  | Error e1, Error e2 ->
      check (name ^ " (both raise)") (String.equal e1 e2);
      Some "both raise"
  | Error e, Ok _ | Ok _, Error e ->
      check (name ^ " (one raises: " ^ e ^ ")") false;
      None

let time f =
  let t0 = Time_float.now () in
  let r = f () in
  (r, Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) t0))

let () =
  let st = Random.State.make [| 20261104 |] in
  let kinds = Hashtbl.create (module String) in
  let n = 4000 in
  for i = 1 to n do
    match compare_on (sprintf "random instance %d" i) (random_instance st) with
    | Some k -> Hashtbl.incr kinds k
    | None -> ()
  done;
  printf "=== %d random instances\n" n;
  Hashtbl.iteri kinds ~f:(fun ~key ~data -> printf "     %-28s %d\n" key data);
  (* with a memo carried between calls, as the labeller carries it: each
     second call propagates the first call's answer (sources reset to the
     example itself) together with a fresh random instance, and a third call
     an unrelated instance, whose units need not contain the memo's *)
  let retag = Set.Poly.map ~f:(fun (ex, _) -> (ex, [ ex ])) in
  let memo_calls = ref 0 in
  for i = 1 to 1500 do
    let memo = ExClauseSet.unitprop_memo () in
    let first = random_instance st in
    let p1, n1, u1 = first in
    match ExClauseSet.unit_propagation_incremental ~memo unknowns p1 n1 u1 with
    | `Unsat _ -> ()
    | `Result (p, n, u) ->
        let p2, n2, u2 = random_instance st in
        let second =
          ( Set.union (retag p) p2,
            Set.union (retag n) n2,
            Set.union (retag u) u2 )
        in
        List.iteri [ second; random_instance st ] ~f:(fun j (pos, neg, und) ->
            incr memo_calls;
            let name = sprintf "memo call %d of instance %d" (j + 2) i in
            match
              ( (try Ok (ExClauseSet.unit_propagation_reference unknowns pos neg und)
                 with e -> Error (Exn.to_string e)),
                try
                  Ok
                    (ExClauseSet.unit_propagation_incremental ~memo unknowns pos
                       neg und)
                with e -> Error (Exn.to_string e) )
            with
            | Ok r, Ok m -> check name (ExClauseSet.same_propagation_result r m)
            | Error e1, Error e2 -> check (name ^ " (both raise)") (String.equal e1 e2)
            | Error e, Ok _ | Ok _, Error e ->
                check (name ^ " (one raises: " ^ e ^ ")") false)
  done;
  printf "=== %d calls with a carried memo\n" !memo_calls;
  (* the ladder of two-headed clauses *)
  let depth = 12 in
  let p i = papp "P" [ int i ] and q i = papp "Q" [ int i ] in
  let tag exs = Set.Poly.of_list @@ List.map exs ~f:(fun ex -> (ex, [ ex ])) in
  let ladder =
    ( Set.Poly.empty,
      tag [ clause [] [ p depth ]; clause [] [ q depth ] ],
      tag
        (List.concat
        @@ List.init depth ~f:(fun i ->
            [
              clause [ p (i + 1); q (i + 1) ] [ p i ];
              clause [ p (i + 1); q (i + 1) ] [ q i ];
            ])) )
  in
  ignore (compare_on "the ladder" ladder : string option);
  (* a chain P(0), P(i) => P(i+1), with side clauses that never fire *)
  let length = 120 in
  let chain =
    ( tag [ clause [ p 0 ] [] ],
      Set.Poly.empty,
      tag
        (List.init length ~f:(fun i -> clause [ p (i + 1) ] [ p i ])
        @ List.init length ~f:(fun i ->
            clause [ q (i + 1) ] [ q i; p (i + 1000) ])) )
  in
  let pos, neg, und = chain in
  let r, t_ref =
    time (fun () -> ExClauseSet.unit_propagation_reference unknowns pos neg und)
  in
  let i, t_inc =
    time (fun () ->
        ExClauseSet.unit_propagation_incremental unknowns pos neg und)
  in
  check "the chain" (ExClauseSet.same_propagation_result r i);
  check "the chain derives every P(i)"
    (match i with
    | `Result (pos, _, _) -> Set.length pos = length + 1
    | `Unsat _ -> false);
  printf "=== a chain of %d: reference %.2f s, incremental %.2f s\n" length
    t_ref t_inc;
  printf "%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
