(* Does the search behind [drop_candidate_literals] keep its contract?

   [Synthesis.SolutionTemplate.DropSearch.run ~max_passes ~blocks ~holds keys]
   zeroes a candidate's keys, keeping each zero the oracle accepts: with
   [~blocks:true] the first pass asks about the whole list and splits a
   rejected block into halves down to single keys, with [~blocks:false] it asks
   about each key alone.  Held here, both ways, against oracles over sets of
   small integers, [holds zeroed ks] being a fixed predicate [sat] of [zeroed]
   (so the keys argument is a hint only):
     (a) the result is a partition of the input: [zeroed] and [kept] are
         disjoint, their union is [keys], and [kept] is in input order;
     (b) the result satisfies the oracle: [zeroed] is empty or [sat zeroed];
     (c) when [irredundant] is reported, no kept key can be dropped alone:
         [sat (zeroed + k)] is false for every kept [k];
     (d) the first pass asks at most [2n - 1] questions with blocks and exactly
         [n] without, and each further pass at most one per key still kept;
     (e) with a monotone [sat] one extra pass is always enough: [irredundant]
         holds with [max_passes = 2];
     (f) [holds] is only asked about sets that grow the accepted one by the
         nonempty set of keys it is given, disjoint from it;
     (i) with a monotone [sat] and [m] keys kept, the block search's first
         pass asks at most [1 + 2 m ceil(log2 n)] questions, and its result is
         the one asking about each key alone gives;
     (g) [KeyEval] reads random Z3 formulas over three integer constants and
         evaluates them as Z3's simplifier does once the constants are
         numerals;
     (h) its incremental form ([compile], [update], [commit], [rollback])
         agrees with a full evaluation after a set of constants changes,
         rolls back to the values it had, keeps a committed change, and keeps
         the compiled value of a constant that is not live.
   The oracles are every monotone [sat] given by a family of "conflict" sets
   (a set fails iff it contains one) and every [sat] given by an arbitrary
   truth table over the subsets of four keys, and random monotone ones over
   40 keys.  Only (g) runs Z3, and only its simplifier.
     dune build test/drop_literals.exe && ./_build/default/test/drop_literals.exe *)
open Core
open Common.Ext

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    print_endline ("VIOLATION " ^ name))

let subsets keys =
  List.fold keys ~init:[ [] ] ~f:(fun acc k ->
      acc @ List.map acc ~f:(fun s -> k :: s))

let ceil_log2 n =
  let rec go k p = if p >= n then k else go (k + 1) (2 * p) in
  go 0 1

let run_case ~tag ~max_passes ~blocks ~sat keys =
  let calls = ref 0 in
  let asked_ok = ref true in
  let accepted = ref Set.Poly.empty in
  let holds zeroed ks =
    incr calls;
    (* (f): the question grows the accepted set by exactly [ks] *)
    if
      not
        ((not (List.is_empty ks))
        && Set.equal zeroed (Set.union !accepted (Set.Poly.of_list ks))
        && List.for_all ks ~f:(fun k -> not (Set.mem !accepted k)))
    then asked_ok := false;
    let r = sat zeroed in
    if r then accepted := zeroed;
    r
  in
  let zeroed, kept, irredundant, reported_calls, passes =
    Synthesis.SolutionTemplate.DropSearch.run ~max_passes ~blocks ~holds keys
  in
  let tag = sprintf "%s blocks=%b" tag blocks in
  let n = List.length keys in
  check ("(a) disjoint " ^ tag)
    (List.for_all kept ~f:(fun k -> not (Set.mem zeroed k)));
  check ("(a) union " ^ tag)
    (Set.equal
       (Set.union zeroed (Set.Poly.of_list kept))
       (Set.Poly.of_list keys)
    && List.length kept + Set.length zeroed = n);
  check ("(a) order " ^ tag)
    (List.equal ( = ) kept
       (List.filter keys ~f:(fun k -> List.mem kept k ~equal:( = ))));
  check ("(b) satisfies " ^ tag) (Set.is_empty zeroed || sat zeroed);
  if irredundant then
    check ("(c) irredundant " ^ tag)
      (List.for_all kept ~f:(fun k -> not (sat (Set.add zeroed k))));
  check ("(d) reported calls " ^ tag) (reported_calls = !calls);
  let first_bound = if blocks then max 0 ((2 * n) - 1) else n in
  check ("(d) bound " ^ tag)
    (!calls <= first_bound + (n * (passes - 1))
    && passes <= max_passes && passes >= 1);
  check ("(f) questions " ^ tag) !asked_ok;
  (zeroed, kept, irredundant, !calls)

(* the first pass alone, for (d) exact and (i) *)
let first_pass ~blocks ~sat keys =
  let calls = ref 0 in
  let holds z _ =
    incr calls;
    sat z
  in
  let zeroed, kept, _, _, _ =
    Synthesis.SolutionTemplate.DropSearch.run ~max_passes:1 ~blocks ~holds keys
  in
  (zeroed, kept, !calls)

let monotone_checks ~tag ~sat keys =
  let n = List.length keys in
  let zb, kb, cb = first_pass ~blocks:true ~sat keys in
  let zs, ks, cs = first_pass ~blocks:false ~sat keys in
  let m = List.length kb in
  check ("(d) exact " ^ tag) (cs = n);
  check ("(i) bound " ^ tag) (cb <= 1 + (2 * m * ceil_log2 n));
  check ("(i) same result " ^ tag)
    (Set.equal zb zs && List.equal ( = ) kb ks)

let () =
  let keys4 = [ 0; 1; 2; 3 ] in
  let subs = subsets keys4 in
  let nsubs = List.length subs in
  (* monotone oracles: a set fails iff it contains a conflict set; every
     family of up to two conflict sets over four keys *)
  let conflicts =
    List.filter subs ~f:(fun s -> not (List.is_empty s))
  in
  let families =
    [ [] ]
    @ List.map conflicts ~f:(fun c -> [ c ])
    @ List.concat_map conflicts ~f:(fun c1 ->
          List.map conflicts ~f:(fun c2 -> [ c1; c2 ]))
  in
  List.iter families ~f:(fun fam ->
      let sat z =
        not
          (List.exists fam ~f:(fun c ->
               List.for_all c ~f:(fun k -> Set.mem z k)))
      in
      List.iter [ keys4; [ 3; 1; 0; 2 ]; [ 2; 0 ] ] ~f:(fun keys ->
          List.iter [ 1; 2; 3 ] ~f:(fun max_passes ->
              let tag =
                sprintf "monotone fam=%s keys=%s passes=%d"
                  (String.concat_map_list ~sep:"|" fam ~f:(fun c ->
                       String.concat_map_list ~sep:"," c ~f:Int.to_string))
                  (String.concat_map_list ~sep:"," keys ~f:Int.to_string)
                  max_passes
              in
              List.iter [ true; false ] ~f:(fun blocks ->
                  let _, _, irredundant, _ =
                    run_case ~tag ~max_passes ~blocks ~sat keys
                  in
                  if max_passes >= 2 then
                    check (sprintf "(e) %s blocks=%b" tag blocks) irredundant);
              if max_passes = 1 then monotone_checks ~tag ~sat keys)));
  (* random monotone oracles over 40 keys: up to eight conflict sets of one
     to three keys each *)
  let rnd0 = Random.State.make [| 11 |] in
  for trial = 1 to 2000 do
    let n = 1 + Random.State.int rnd0 40 in
    let keys = List.permute ~random_state:rnd0 (List.init n ~f:Fn.id) in
    let fam =
      List.init (Random.State.int rnd0 9) ~f:(fun _ ->
          List.init (1 + Random.State.int rnd0 3) ~f:(fun _ ->
              Random.State.int rnd0 n))
    in
    let sat z =
      not (List.exists fam ~f:(fun c -> List.for_all c ~f:(Set.mem z)))
    in
    let tag = sprintf "random trial=%d n=%d" trial n in
    List.iter [ true; false ] ~f:(fun blocks ->
        let _, _, irredundant, _ = run_case ~tag ~max_passes:2 ~blocks ~sat keys in
        check (sprintf "(e) %s blocks=%b" tag blocks) irredundant);
    monotone_checks ~tag ~sat keys
  done;
  (* arbitrary oracles: every truth table over the 16 subsets of four keys
     that accepts the empty set *)
  let index s =
    List.fold s ~init:0 ~f:(fun acc k -> acc lor (1 lsl k))
  in
  for table = 0 to (1 lsl nsubs) - 1 do
    if table land 1 = 1 then
      let sat z = table land (1 lsl index (Set.to_list z)) <> 0 in
      List.iter [ 1; 3; 5 ] ~f:(fun max_passes ->
          let tag = sprintf "table=%d passes=%d" table max_passes in
          List.iter [ true; false ] ~f:(fun blocks ->
              ignore (run_case ~tag ~max_passes ~blocks ~sat keys4)))
  done;
  (* the empty key list *)
  List.iter [ true; false ] ~f:(fun blocks ->
      let _, kept, irredundant, calls =
        run_case ~tag:"empty" ~max_passes:3 ~blocks ~sat:(fun _ -> true) []
      in
      check "empty" (List.is_empty kept && irredundant && calls = 0));
  (* (g) [KeyEval] reads a random Z3 formula over three integer constants
     and evaluates it as Z3's own simplifier does once the constants are
     replaced by numerals; (h) its incremental form, compiled under one
     assignment with every constant live, agrees with a full evaluation after
     changing one constant, both before and after the change is committed,
     and with a constant folded away when it is not live *)
  let ctx = Z3.mk_context [] in
  let isort = Z3.Arithmetic.Integer.mk_sort ctx in
  let consts =
    Array.init 3 ~f:(fun i -> Z3.Expr.mk_const_s ctx (sprintf "k%d" i) isort)
  in
  let num n = Z3.Arithmetic.Integer.mk_numeral_i ctx n in
  let rnd = Random.State.make [| 7 |] in
  let pick n = Random.State.int rnd n in
  let rec term d =
    if d = 0 || pick 3 = 0 then
      if pick 2 = 0 then consts.(pick 3) else num (pick 7 - 3)
    else
      match pick 5 with
      | 0 -> Z3.Arithmetic.mk_add ctx [ term (d - 1); term (d - 1) ]
      | 1 -> Z3.Arithmetic.mk_sub ctx [ term (d - 1); term (d - 1) ]
      | 2 -> Z3.Arithmetic.mk_mul ctx [ term (d - 1); num (pick 5 - 2) ]
      | 3 -> Z3.Arithmetic.mk_unary_minus ctx (term (d - 1))
      | _ -> Z3.Boolean.mk_ite ctx (fml (d - 1)) (term (d - 1)) (term (d - 1))
  and fml d =
    if d = 0 || pick 4 = 0 then
      match pick 5 with
      | 0 -> Z3.Arithmetic.mk_le ctx (term 1) (term 1)
      | 1 -> Z3.Arithmetic.mk_lt ctx (term 1) (term 1)
      | 2 -> Z3.Boolean.mk_eq ctx (term 1) (term 1)
      | 3 -> Z3.Arithmetic.mk_ge ctx (term 1) (term 1)
      | _ -> Z3.Boolean.mk_true ctx
    else
      match pick 6 with
      | 0 -> Z3.Boolean.mk_and ctx [ fml (d - 1); fml (d - 1); fml (d - 1) ]
      | 1 -> Z3.Boolean.mk_or ctx [ fml (d - 1); fml (d - 1) ]
      | 2 -> Z3.Boolean.mk_not ctx (fml (d - 1))
      | 3 -> Z3.Boolean.mk_implies ctx (fml (d - 1)) (fml (d - 1))
      | 4 -> Z3.Boolean.mk_distinct ctx [ term 1; term 1; term 1 ]
      | _ -> Z3.Boolean.mk_ite ctx (fml (d - 1)) (fml (d - 1)) (fml (d - 1))
  in
  let module K = Synthesis.SolutionTemplate.KeyEval in
  let key c =
    Array.findi consts ~f:(fun _ c' -> Z3.Expr.equal c c') |> Option.map ~f:fst
  in
  let z3_value e vs =
    let e =
      Z3.Expr.simplify
        (Z3.Expr.substitute e (Array.to_list consts)
           (List.map (Array.to_list vs) ~f:num))
        None
    in
    if Z3.Boolean.is_true e then Some true
    else if Z3.Boolean.is_false e then Some false
    else None
  in
  let values vs = Array.map vs ~f:(fun n -> Some (K.VN (Q.of_int n))) in
  for trial = 1 to 3000 do
    let e = fml 4 in
    let vs = Array.init 3 ~f:(fun _ -> pick 7 - 3) in
    let tag = sprintf "trial=%d %s" trial (Z3.Expr.to_string e) in
    match K.of_expr ~key e with
    | None -> check ("(g) readable " ^ tag) false
    | Some t ->
        check ("(g) agrees with Z3 " ^ tag)
          (Option.equal Bool.equal (K.holds (values vs) t) (z3_value e vs));
        (* all live: change a random nonempty set of constants *)
        let forest = K.forest () in
        let cur = values vs in
        let c = K.compile ~forest ~live:(fun _ -> true) cur t in
        let changes () =
          List.filter_map [ 0; 1; 2 ] ~f:(fun i ->
              if pick 2 = 0 then Some (i, Some (K.VN (Q.of_int (pick 7 - 3))))
              else None)
        in
        let apply_to vs ch =
          let vs = Array.copy vs in
          List.iter ch ~f:(fun (i, v) -> vs.(i) <- v);
          vs
        in
        let root_value () =
          match c.K.cur with Some (K.VB b) -> Some b | _ -> None
        in
        let ch = changes () in
        let target = apply_to cur ch in
        ignore (K.update forest cur ch);
        check ("(h) incremental " ^ tag)
          (Option.equal Bool.equal (root_value ()) (K.holds target t)
          && Array.equal (Option.equal Stdlib.( = )) cur target);
        K.rollback forest cur;
        check ("(h) rolled back " ^ tag)
          (Option.equal Bool.equal (root_value ()) (K.holds (values vs) t)
          && Array.equal (Option.equal Stdlib.( = )) cur (values vs));
        let ch = changes () in
        ignore (K.update forest cur ch);
        K.commit forest;
        let committed = Array.copy cur in
        let ch2 = changes () in
        ignore (K.update forest cur ch2);
        check ("(h) after commit " ^ tag)
          (Option.equal Bool.equal (root_value ())
             (K.holds (apply_to committed ch2) t));
        K.rollback forest cur;
        check ("(h) commit kept " ^ tag)
          (Option.equal Bool.equal (root_value ()) (K.holds committed t));
        ignore ch;
        (* a constant that is not live keeps its value *)
        let forest0 = K.forest () in
        let cur0 = values vs in
        let c0 = K.compile ~forest:forest0 ~live:(fun k -> k <> 0) cur0 t in
        let v1 = pick 7 - 3 and v0 = pick 7 - 3 in
        ignore
          (K.update forest0 cur0
             [ (1, Some (K.VN (Q.of_int v1))); (0, Some (K.VN (Q.of_int v0))) ]);
        let fixed0 = Array.copy vs in
        fixed0.(1) <- v1;
        check ("(h) folded " ^ tag)
          (Option.equal Bool.equal
             (match c0.K.cur with Some (K.VB b) -> Some b | _ -> None)
             (K.holds (values fixed0) t))
  done;
  printf "drop_literals: %d passed, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
