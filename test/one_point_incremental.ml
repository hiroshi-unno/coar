(* Does the lower-bound relaxation's one-point elimination computed incrementally
 * ([PCSP.Parser.one_point_incremental]: each condition's form kept, only the conditions that
 * mention the eliminated variable substituted, the least point position taken) give the
 * conditions the rescan gives ([one_point_by_rescan]: the first point found from the list's
 * start, substituted into every other condition), printed alike, on random condition lists --
 * equations between bound and free variables and sums, chains that become points only after a
 * substitution, cycles, conditions under a binder of a name a replacement mentions, compared up
 * to the fresh names of renamed binders -- and on
 * a chain of 1,500 equations, where the rescan is quadratic?  A mutant that takes the greatest
 * point position instead is told apart.
 *   dune build test/one_point_incremental.exe && ./_build/default/test/one_point_incremental.exe *)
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

let v i = Ident.Tvar (sprintf "v%d" i)
let var i = Term.mk_var (v i) T_int.SInt

(* the point test of the relaxation's [close]: an equation one side of which is a bound
   variable not occurring in the other *)
let point_of bound c =
  let is_bound y = Set.mem bound y in
  if not (Formula.is_eq c) then None
  else
    let t1, t2, _ = Formula.let_eq c in
    let var a t =
      match a with
      | Term.Var (y, _, _) when is_bound y && not (Set.mem (Term.tvs_of t) y) -> Some (y, t)
      | _ -> None
    in
    match var t1 t2 with Some r -> Some r | None -> var t2 t1

(* printed up to the names of bound variables: each binder renamed to [_b<depth>] (the random
   conditions bind one variable at a time).  The rescan renames a binder whenever a replacement
   mentions its name, also where the substituted variable is not free beneath it, so the two can
   name the same binder differently *)
let rec canon k phi =
  match phi with
  | Formula.Bind (b, senv, body, info) ->
      let senv' = List.mapi senv ~f:(fun i (_, s) -> (Ident.Tvar (sprintf "_b%d" (k + i)), s)) in
      let map =
        Map.Poly.of_alist_exn (List.map2_exn senv senv' ~f:(fun (x, _) (y, _) -> (x, y)))
      in
      Formula.mk_bind ~info b senv' (canon (k + List.length senv) (Formula.rename map body))
  | Formula.UnaryOp (Formula.Not, a, info) -> Formula.mk_neg ~info (canon k a)
  | Formula.BinaryOp (op, a, b, info) -> Formula.mk_binop ~info op (canon k a) (canon k b)
  | phi -> phi

let printed l = List.map l ~f:(fun c -> Formula.str_of (canon 0 c))

(* the greatest point position first: differs from the rescan wherever two points compete *)
let mutant ~point conds =
  let rec go conds =
    match
      List.filter_mapi conds ~f:(fun i c -> Option.map (point c) ~f:(fun r -> (i, r)))
      |> List.last
    with
    | None -> conds
    | Some (i, (y, t)) ->
        let sub = Map.Poly.singleton y t in
        go (List.filter_mapi conds ~f:(fun j c -> if j = i then None else Some (Formula.subst sub c)))
  in
  go conds

let random_term st nvars =
  match Random.State.int st 4 with
  | 0 -> T_int.mk_int (Z.of_int (Random.State.int st 5))
  | 1 -> T_int.mk_add (var (Random.State.int st nvars)) (var (Random.State.int st nvars))
  | _ -> var (Random.State.int st nvars)

let random_cond st nvars =
  match Random.State.int st 6 with
  | 0 ->
      (* under a binder whose name a replacement may mention *)
      let b = Random.State.int st nvars in
      Formula.forall [ (v b, T_int.SInt) ]
        (Formula.mk_or
           (Formula.eq (var b) (random_term st nvars))
           (Formula.geq (var (Random.State.int st nvars)) (random_term st nvars)))
  | 1 -> Formula.geq (random_term st nvars) (random_term st nvars)
  | _ -> Formula.eq (var (Random.State.int st nvars)) (random_term st nvars)

let () =
  let st = Random.State.make [| 20261010 |] in
  let told_apart = ref 0 and with_points = ref 0 in
  for k = 1 to 3000 do
    let nvars = 2 + Random.State.int st 8 in
    let bound =
      Set.Poly.of_list (List.filter (List.init nvars ~f:v) ~f:(fun _ -> Random.State.bool st))
    in
    let conds = List.init (1 + Random.State.int st 12) ~f:(fun _ -> random_cond st nvars) in
    let point = point_of bound in
    if List.exists conds ~f:(fun c -> Option.is_some (point c)) then incr with_points;
    let a = PCSP.Parser.one_point_by_rescan ~point conds in
    let b = PCSP.Parser.one_point_incremental ~point conds in
    let same = List.equal String.equal (printed a) (printed b) in
    if (not same) && !bad < 2 then
      printf "conds: %s\nbound: %s\nrescan: %s\nincremental: %s\n"
        (String.concat ~sep:" ; " (printed conds))
        (String.concat ~sep:"," (List.map (Set.to_list bound) ~f:Ident.name_of_tvar))
        (String.concat ~sep:" ; " (printed a)) (String.concat ~sep:" ; " (printed b));
    check (sprintf "random %d: same conditions" k) same;
    if not (List.equal String.equal (printed a) (printed (mutant ~point conds))) then
      incr told_apart
  done;
  check (sprintf "random: %d lists had a point" !with_points) (!with_points > 1000);
  check (sprintf "random: the mutant is told apart on %d lists" !told_apart) (!told_apart > 0);
  (* a chain v_i = v_{i+1} + 1 with every variable bound but the last, written last first: each
     equation becomes the only point after the one before it is eliminated *)
  let n = 1500 in
  let bound = Set.Poly.of_list (List.init n ~f:v) in
  let conds =
    List.rev (List.init n ~f:(fun i -> Formula.eq (var i) (T_int.mk_add (var (i + 1)) (T_int.mk_int Z.one))))
    @ [ Formula.geq (var 0) (T_int.mk_int Z.zero) ]
  in
  let point = point_of bound in
  let time f =
    let t0 = Time_float.now () in
    let r = f () in
    (r, Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) t0))
  in
  let a, ta = time (fun () -> PCSP.Parser.one_point_by_rescan ~point conds) in
  let b, tb = time (fun () -> PCSP.Parser.one_point_incremental ~point conds) in
  check "chain: same conditions" (List.equal String.equal (printed a) (printed b));
  check (sprintf "chain of %d: rescan %.2f s, incremental %.2f s" n ta tb) Float.(tb < ta);
  printf "chain of %d: rescan %.2f s, incremental %.2f s\n" n ta tb;
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
