(* Does the qualifier propagation between unknowns ([QualPropagation.fixpoint])
   give the same qualifiers whether its rounds are computed the fast way (the
   renaming back from temporary names built once per pair, new qualifiers
   found by membership) or the reference way (that renaming built per produced
   qualifier, new qualifiers by a set difference against a per-pair union),
   and is that the least fixpoint an independent naive iteration reaches?

   Random problems: up to six unknowns of arity one to seven, random pairs
   (shared positions, a target position taking one source position twice or
   three times, empty pairs and self-loop-free pairs), random qualifiers over
   the source's positions (comparisons, sums, constants, Boolean combinations,
   a cell column of a renamed or an unrenamed position), [ids] the positions
   mentioned or a superset of them.  The naive iteration re-sends every
   qualifier along every pair until nothing changes.  As a check that the
   comparison can fail, dropping one pair must change the result on some
   problem.

   Build and run with
     dune build test/qual_propagation.exe && ./_build/default/test/qual_propagation.exe *)
open Core
open Ast
open Ast.LogicOld
module QP = Qualifier.QualPropagation
module CellQual = PCSatCommon.CellQual

let ok = ref 0
let bad = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    printf "VIOLATION: %s\n" name)

let var i = Term.mk_var (QP.x_i i) T_int.SInt

let rand_qual st arity =
  let pos () = Random.State.int st arity in
  let atom () =
    match Random.State.int st 6 with
    | 0 -> Formula.leq (var (pos ())) (var (pos ()))
    | 1 -> Formula.eq (var (pos ())) (T_int.from_int (Random.State.int st 3))
    | 2 ->
        Formula.geq
          (T_int.mk_add (var (pos ())) (var (pos ())))
          (T_int.from_int (Random.State.int st 5))
    | 3 -> Formula.neq (var (pos ())) (var (pos ()))
    | 4 ->
        (* a cell column of a position *)
        Formula.leq
          (Term.mk_var (CellQual.idx_of (QP.x_i (pos ()))) T_int.SInt)
          (var (pos ()))
    | _ -> Formula.lt (var (pos ())) (T_int.from_int 0)
  in
  let phi =
    match Random.State.int st 3 with
    | 0 -> atom ()
    | 1 -> Formula.mk_and (atom ()) (atom ())
    | _ -> Formula.mk_or (atom ()) (atom ())
  in
  let mentioned =
    Set.Poly.filter_map (Formula.tvs_of phi) ~f:(fun v ->
        let v = match CellQual.base_of v with Some b -> b | None -> v in
        let s = Ident.name_of_tvar v in
        Option.map (String.chop_prefix s ~prefix:"x") ~f:(fun n ->
            Int.of_string n - 1))
  in
  let ids =
    if Random.State.int st 4 = 0 then
      Set.add mentioned (Random.State.int st arity)
    else mentioned
  in
  (ids, phi)

let rand_problem st =
  let n = 2 + Random.State.int st 5 in
  let pvs = Array.init n ~f:(fun i -> Ident.Pvar (sprintf "P%d" i)) in
  let arity = Array.init n ~f:(fun _ -> 1 + Random.State.int st 7) in
  let quals_map =
    Array.foldi pvs ~init:Map.Poly.empty ~f:(fun i acc p ->
        if Random.State.int st 4 = 0 then acc
        else
          Map.Poly.set acc ~key:p
            ~data:
              (Set.Poly.of_list
              @@ List.init (Random.State.int st 6) ~f:(fun _ ->
                  rand_qual st arity.(i))))
  in
  let npairs = Random.State.int st ((2 * n) + 2) in
  let pairs =
    Set.Poly.of_list
    @@ List.filter_map (List.init npairs ~f:Fn.id) ~f:(fun _ ->
        let a = Random.State.int st n and b = Random.State.int st n in
        if a = b then None
        else
          (* the target [a] takes source position [j] at positions [ks] *)
          let shared =
            List.filter
              (List.init arity.(b) ~f:Fn.id)
              ~f:(fun _ -> Random.State.int st 3 > 0)
          in
          let free =
            ref (List.permute ~random_state:st (List.init arity.(a) ~f:Fn.id))
          in
          let take () =
            match !free with
            | [] -> None
            | k :: rest ->
                free := rest;
                Some k
          in
          let assoc =
            List.filter_map shared ~f:(fun j ->
                let m =
                  1
                  + Random.State.int st (if Random.State.bool st then 1 else 3)
                in
                let ks =
                  List.filter_map (List.init m ~f:Fn.id) ~f:(fun _ -> take ())
                in
                if List.is_empty ks then None else Some (j, ks))
          in
          let sub =
            Map.Poly.of_alist_exn
            @@ List.map assoc ~f:(fun (j, ks) ->
                (QP.x_i j, Set.Poly.of_list (List.map ks ~f:QP.x_i)))
          in
          let ids2 = Set.Poly.of_list (List.map assoc ~f:fst) in
          let ids1 = Set.Poly.of_list (List.concat_map assoc ~f:snd) in
          Some (pvs.(a), pvs.(b), sub, ids1, ids2))
  in
  (pairs, quals_map)

(* every qualifier along every pair until nothing changes *)
let naive pairs quals_map =
  let rec go q =
    let q' =
      Set.fold pairs ~init:q ~f:(fun acc ((p1, p2, _, _, _) as pair) ->
          match Map.Poly.find q p2 with
          | None -> acc
          | Some src ->
              let imgs = QP.images ~fast:false pair src in
              if Set.is_empty imgs then acc
              else
                Map.Poly.update acc p1 ~f:(function
                  | None -> imgs
                  | Some s -> Set.union s imgs))
    in
    if Map.Poly.equal Set.equal q q' then q else go q'
  in
  go quals_map

(* an unknown with no qualifier and an unknown absent from the map are the
   same to every reader of the result *)
let same a b =
  let ne = Map.Poly.filter ~f:(Fn.non Set.is_empty) in
  Map.Poly.equal Set.equal (ne a) (ne b)

let () =
  let st = Random.State.make [| 20261010 |] in
  let differs = ref 0 and nonempty = ref 0 in
  for k = 1 to 1500 do
    let pairs, quals_map = rand_problem st in
    let fast = QP.fixpoint ~fast:true pairs quals_map in
    let reference = QP.fixpoint ~fast:false pairs quals_map in
    let least = naive pairs quals_map in
    check
      (sprintf "problem %d: fast = reference" k)
      (Map.Poly.equal Set.equal fast reference);
    check
      (sprintf "problem %d: reference = naive least fixpoint" k)
      (same reference least);
    if (not (same reference least)) && Option.is_some (Sys.getenv "QP_DEBUG")
    then
      Map.Poly.iteri least ~f:(fun ~key ~data ->
          let r =
            Option.value ~default:Set.Poly.empty (Map.Poly.find reference key)
          in
          Set.iter (Set.diff data r) ~f:(fun (ids, phi) ->
              printf "  only naive %s: {%s} %s\n" (Ident.name_of_pvar key)
                (String.concat ~sep:","
                   (List.map (Set.to_list ids) ~f:string_of_int))
                (Formula.str_of phi));
          Set.iter (Set.diff r data) ~f:(fun (ids, phi) ->
              printf "  only reference %s: {%s} %s\n" (Ident.name_of_pvar key)
                (String.concat ~sep:","
                   (List.map (Set.to_list ids) ~f:string_of_int))
                (Formula.str_of phi)));
    (* sensitivity: drop one pair *)
    (match Set.choose pairs with
    | None -> ()
    | Some p ->
        incr nonempty;
        let fewer = QP.fixpoint ~fast:true (Set.remove pairs p) quals_map in
        if not (same fewer fast) then incr differs);
    ()
  done;
  check "dropping a pair changes the result on some problem" (!differs > 0);
  printf "problems with a pair: %d, of which a dropped pair changed %d\n"
    !nonempty !differs;
  printf "checks: %d passed, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
