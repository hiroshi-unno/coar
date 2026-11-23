(* The canonical disjunctive form of a quantifier-free formula over a few
   boolean variables, read off its truth table.  Used to keep qualifiers that
   are boolean functions from growing as nested combinations of each other. *)
open Core
open LogicOld

(* [canonical_formula phi]: when [phi] is quantifier-free and its free
   variables are between 1 and [max_vars] variables, all boolean, the
   disjunctive form of the same boolean function given by its truth table:
   the prime implicants (Quine-McCluskey) that cover it, the essential ones
   first and then greedily the one covering most rows not yet covered (ties
   to fewer literals, then to the lower cube), the cubes and their literals
   in a fixed order.  So two formulas of the same function over the same
   variables get the same result, and its size is bounded by the number of
   rows.  [Error reason] when [phi] is outside that fragment ([vars]: no
   free variable or more than [max_vars]; [sorts]: a free variable that is
   not boolean, or a quantifier) or a row does not evaluate to [true] or
   [false] ([eval]).  Contract: [Ok psi] implies [psi] and
   [phi] are equivalent (each row is evaluated by substituting constants
   and simplifying). *)
let canonical_formula ?(max_vars = 8) phi =
  let senv = Set.to_list @@ Formula.term_sort_env_of phi in
  let n = List.length senv in
  if n < 1 || n > max_vars then Error "vars"
  else if
    (not (Formula.is_quantifier_free phi))
    || List.exists senv ~f:(fun (_, s) -> not (Term.is_bool_sort s))
    || List.contains_dup (List.map senv ~f:fst) ~compare:Stdlib.compare
  then Error "sorts"
  else
    let vars = List.map senv ~f:fst in
    let row r =
      let sub =
        Map.Poly.of_alist_exn
        @@ List.mapi vars ~f:(fun i x ->
            ( x,
              if (r lsr i) land 1 = 1 then T_bool.mk_true ()
              else T_bool.mk_false () ))
      in
      let v = Evaluator.simplify @@ Formula.subst sub phi in
      if Formula.is_true v then Some true
      else if Formula.is_false v then Some false
      else None
    in
    let rows = List.init (1 lsl n) ~f:Fn.id in
    match
      List.fold_until rows ~init:[]
        ~f:(fun acc r ->
          match row r with
          | Some true -> Continue_or_stop.Continue (r :: acc)
          | Some false -> Continue_or_stop.Continue acc
          | None -> Continue_or_stop.Stop None)
        ~finish:(fun acc -> Some (List.rev acc))
    with
    | exception exn_ when not (Common.Timer.is_async exn_) -> Error "eval"
    | None -> Error "eval"
    | Some [] -> Ok (Formula.mk_false ())
    | Some ons when List.length ons = 1 lsl n -> Ok (Formula.mk_true ())
    | Some ons ->
        let full = (1 lsl n) - 1 in
        (* a cube is (care, value): the rows r with r land care = value *)
        let combine cubes =
          let cubes = List.dedup_and_sort cubes ~compare:Poly.compare in
          let merged = Hash_set.Poly.create () in
          let next =
            List.concat_map cubes ~f:(fun (c1, v1) ->
                List.filter_map cubes ~f:(fun (c2, v2) ->
                    let d = v1 lxor v2 in
                    if
                      c1 = c2 && v1 < v2 && d land (d - 1) = 0
                      && d land c1 = d
                    then (
                      Hash_set.add merged (c1, v1);
                      Hash_set.add merged (c2, v2);
                      Some (c1 land lnot d, v1 land lnot d))
                    else None))
          in
          ( List.filter cubes ~f:(Fn.non (Hash_set.mem merged)),
            List.dedup_and_sort next ~compare:Poly.compare )
        in
        let rec primes acc cubes =
          if List.is_empty cubes then acc
          else
            let kept, next = combine cubes in
            primes (kept @ acc) next
        in
        let primes =
          List.dedup_and_sort ~compare:Poly.compare
          @@ primes [] (List.map ons ~f:(fun r -> (full, r)))
        in
        let covers (c, v) r = r land c = v in
        let lits (c, _) =
          let rec pop x = if x = 0 then 0 else 1 + pop (x land (x - 1)) in
          pop c
        in
        let essential =
          List.filter primes ~f:(fun p ->
              List.exists ons ~f:(fun r ->
                  covers p r
                  && List.count primes ~f:(fun q -> covers q r) = 1))
        in
        let rec cover chosen uncovered =
          if List.is_empty uncovered then chosen
          else
            let gain p = List.count uncovered ~f:(covers p) in
            let best =
              List.fold primes ~init:None ~f:(fun best p ->
                  if gain p = 0 then best
                  else
                    match best with
                    | None -> Some p
                    | Some b ->
                        if
                          gain p > gain b
                          || (gain p = gain b && lits p < lits b)
                        then Some p
                        else best)
            in
            match best with
            | None -> chosen (* unreachable: the primes cover [ons] *)
            | Some p ->
                cover (p :: chosen)
                  (List.filter uncovered ~f:(Fn.non (covers p)))
        in
        let chosen =
          cover essential
            (List.filter ons ~f:(fun r ->
                 not (List.exists essential ~f:(fun p -> covers p r))))
        in
        let chosen = List.dedup_and_sort chosen ~compare:Poly.compare in
        Ok
          (Normalizer.normalize @@ Formula.or_of
          @@ List.map chosen ~f:(fun (c, v) ->
              Formula.and_of
              @@ List.filter_mapi vars ~f:(fun i x ->
                  if (c lsr i) land 1 = 0 then None
                  else if (v lsr i) land 1 = 1 then
                    Some (Formula.of_bool_var x)
                  else Some (Formula.of_neg_bool_var x))))
