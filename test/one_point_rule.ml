(* Check of the shared one-point recogniser ([Ast.OnePointRule]).

   [recognise policy q (x, sort) lit = Some t] is claimed to mean: [x] is
   not free in [t], and [lit] is equivalent in every model to [x = t]
   (under [`Exists]) or to [x <> t] (under [`Forall]).  [find_fixed] with
   [pairs] claims the same of a pair of strict orders read as one
   disequation, and [eliminate] claims the block [q X. parts] equivalent to
   its result.  Checked here:
   - on 2,000 generated literals (an equation, a disequation or a negated
     equation between two random linear terms over [x], [y], [z] with
     coefficients in -2..2, at the integers and at the reals), under both
     quantifiers and every rule that applies to the sort ([Literal],
     [Isolated], at the integers [Collected]): each [Some t] against the
     contract, by Z3 over linear integer or real arithmetic (decision
     procedures, so the comparison is exact);
   - completeness on hand cases each rule must read ([0 = y - x] fixes [y]
     by [Isolated], [2x - x = e] by [Collected], the literal [x = e] by all
     three) and non-cases none may ([2x = y], [x] on both sides, the wrong
     polarity, a rule switched off);
   - [find_fixed] with [pairs] on generated strict-order pairs, each claim
     by Z3 likewise;
   - [eliminate] on 300 generated blocks, the block against its result by
     Z3 (quantified linear arithmetic, decided);
   - a control: a wrong claim is told apart.
   Usage: one_point_rule.exe; one line per failure and per hand case, a
   tally, exit 1 on a failure. *)
open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let failed = ref 0

let check ?(quiet = false) name b =
  if b then incr ok else incr failed;
  if (not quiet) || not b then
    printf "%s %s\n%!" (if b then "ok" else "FAIL") name

let valid phi =
  match
    Z3Smt.Z3interface.check_valid ~timeout:(Some 20000) ~id:None
      (LogicOld.get_fenv ()) phi
  with
  | `Valid -> true
  | _ -> false

let tv n = Ident.Tvar n

(* a variable of the sort *)
let var ~real n = Term.mk_var (tv n) (if real then T_real.SReal else T_int.SInt)

let const ~real k =
  if real then T_real.mk_real (Q.of_int k) else T_int.from_int k

let add ~real a b = if real then T_real.mk_radd a b else T_int.mk_add a b
let sub ~real a b = if real then T_real.mk_rsub a b else T_int.mk_sub a b

let scale ~real k t =
  if k = 1 then t
  else if k = -1 then if real then T_real.mk_rneg t else T_int.mk_neg t
  else if real then T_real.mk_rmul (const ~real k) t
  else T_int.mk_mul (const ~real k) t

(* a random linear term over [x], [y], [z]: each variable present with a
   coefficient in -2..2 (0: absent), a constant, in a random spelling *)
let term rnd ~real =
  let parts =
    List.filter_map [ "x"; "y"; "z" ] ~f:(fun n ->
        match Random.State.int rnd 5 - 2 with
        | 0 -> None
        | k -> Some (scale ~real k (var ~real n)))
  in
  let parts =
    if Random.State.bool rnd then
      parts @ [ const ~real (Random.State.int rnd 5 - 2) ]
    else parts
  in
  match parts with
  | [] -> const ~real 0
  | p :: ps ->
      List.fold ps ~init:p ~f:(fun acc q ->
          if Random.State.bool rnd then add ~real acc q else sub ~real acc q)

let literal rnd ~real =
  let l = term rnd ~real and r = term rnd ~real in
  match Random.State.int rnd 3 with
  | 0 -> Formula.eq l r
  | 1 -> Formula.neq l r
  | _ -> Formula.mk_neg (Formula.eq l r)

let rules ~real =
  OnePointRule.(
    if real then [ Literal; Isolated ] else [ Literal; Isolated; Collected ])

let policy_of rule =
  OnePointRule.
    { int_rule = rule; real_rule = rule; other_rule = Off; pairs = true }

let claim q x t =
  match q with `Exists -> Formula.eq x t | `Forall -> Formula.neq x t

(* the contract of one [Some t] *)
let contract q ~real lit t =
  let x = var ~real "x" in
  (not (Set.mem (Term.tvs_of t) (tv "x")))
  && valid (Formula.mk_iff lit (claim q x t))

let str_q = function `Exists -> "exists" | `Forall -> "forall"

let generated_literals () =
  let rnd = Random.State.make [| 20261114 |] in
  let claims = ref 0 in
  for i = 1 to 2000 do
    let real = i % 2 = 0 in
    let lit = literal rnd ~real in
    let sort = if real then T_real.SReal else T_int.SInt in
    List.iter [ `Exists; `Forall ] ~f:(fun q ->
        List.iter (rules ~real) ~f:(fun rule ->
            match
              OnePointRule.recognise (policy_of rule) q (tv "x", sort) lit
            with
            | None -> ()
            | Some t ->
                incr claims;
                check ~quiet:true
                  (sprintf "generated %d (%s): %s fixes x at %s" i (str_q q)
                     (Formula.str_of lit) (Term.str_of t))
                  (contract q ~real lit t)))
  done;
  printf "generated literals: %d claims checked\n%!" !claims

(* (name, real, quantifier, rule, literal, must be read) *)
let hand_cases () =
  let x r = var ~real:r "x" and y r = var ~real:r "y" in
  let c r k = const ~real:r k in
  OnePointRule.
    [
      ( "literal x = y at int",
        false,
        `Exists,
        Literal,
        Formula.eq (x false) (y false),
        true );
      ( "literal y + 1 = x at real",
        true,
        `Exists,
        Literal,
        Formula.eq (add ~real:true (y true) (c true 1)) (x true),
        true );
      ( "literal x <> y under forall",
        true,
        `Forall,
        Literal,
        Formula.neq (x true) (y true),
        true );
      ( "literal not (x = y) under forall",
        false,
        `Forall,
        Literal,
        Formula.mk_neg (Formula.eq (x false) (y false)),
        true );
      ( "literal: 0 = x - y is not literal",
        true,
        `Exists,
        Literal,
        Formula.eq (c true 0) (sub ~real:true (x true) (y true)),
        false );
      ( "isolated: 0 = x - y at real",
        true,
        `Exists,
        Isolated,
        Formula.eq (c true 0) (sub ~real:true (x true) (y true)),
        true );
      ( "isolated: 0 = y - x at real (coefficient -1)",
        true,
        `Exists,
        Isolated,
        Formula.eq (c true 0) (sub ~real:true (y true) (x true)),
        true );
      ( "isolated: 0 <> y - x at int under forall",
        false,
        `Forall,
        Isolated,
        Formula.neq (c false 0) (sub ~real:false (y false) (x false)),
        true );
      ( "isolated non-case: 2x = y",
        true,
        `Exists,
        Isolated,
        Formula.eq (scale ~real:true 2 (x true)) (y true),
        false );
      ( "isolated non-case: x on both sides",
        true,
        `Exists,
        Isolated,
        Formula.eq (x true) (add ~real:true (x true) (y true)),
        false );
      ( "collected: 2x - x = y at int",
        false,
        `Exists,
        Collected,
        Formula.eq
          (sub ~real:false (scale ~real:false 2 (x false)) (x false))
          (y false),
        true );
      ( "isolated non-case: 2x - x = y",
        false,
        `Exists,
        Isolated,
        Formula.eq
          (sub ~real:false (scale ~real:false 2 (x false)) (x false))
          (y false),
        false );
      ( "collected non-case: 2x = y at int",
        false,
        `Exists,
        Collected,
        Formula.eq (scale ~real:false 2 (x false)) (y false),
        false );
      ( "polarity non-case: x = y under forall",
        false,
        `Forall,
        Literal,
        Formula.eq (x false) (y false),
        false );
      ( "polarity non-case: x <> y under exists",
        false,
        `Exists,
        Literal,
        Formula.neq (x false) (y false),
        false );
      ( "rule off: x = y",
        false,
        `Exists,
        Off,
        Formula.eq (x false) (y false),
        false );
    ]

let hand_checks () =
  List.iter (hand_cases ()) ~f:(fun (name, real, q, rule, lit, must) ->
      let sort = if real then T_real.SReal else T_int.SInt in
      match OnePointRule.recognise (policy_of rule) q (tv "x", sort) lit with
      | None -> check (name ^ ": not read") (not must)
      | Some t ->
          check
            (name ^ ": read, and the contract holds")
            (must && contract q ~real lit t))

(* a strict order [a < b] in one of two spellings *)
let lt rnd ~real a b =
  match (real, Random.State.bool rnd) with
  | false, true -> Formula.mk_atom (T_int.mk_lt a b)
  | false, false -> Formula.mk_atom (T_int.mk_gt b a)
  | true, true -> Formula.mk_atom (T_real.mk_rlt a b)
  | true, false -> Formula.mk_atom (T_real.mk_rgt b a)

let generated_pairs () =
  let rnd = Random.State.make [| 20261115 |] in
  let claims = ref 0 in
  for i = 1 to 300 do
    let real = i % 2 = 0 in
    let a = term rnd ~real and b = term rnd ~real in
    let parts =
      if Random.State.bool rnd then [ lt rnd ~real a b; lt rnd ~real b a ]
      else [ lt rnd ~real b a; lt rnd ~real a b ]
    in
    let sort = if real then T_real.SReal else T_int.SInt in
    List.iter (rules ~real) ~f:(fun rule ->
        match
          OnePointRule.find_fixed (policy_of rule) `Forall
            [ (tv "x", sort) ]
            parts
        with
        | None -> ()
        | Some (_, is, t) ->
            incr claims;
            let used =
              Formula.or_of
                (List.filteri parts ~f:(fun j _ ->
                     List.mem is j ~equal:Int.equal))
            in
            check ~quiet:true
              (sprintf "pair %d: %s fixes x at %s" i (Formula.str_of used)
                 (Term.str_of t))
              (contract `Forall ~real used t))
  done;
  printf "generated pairs: %d claims checked\n%!" !claims

let generated_blocks () =
  let rnd = Random.State.make [| 20261116 |] in
  let removed = ref 0 in
  for i = 1 to 300 do
    let real = i % 2 = 0 in
    let sort = if real then T_real.SReal else T_int.SInt in
    let q = if Random.State.bool rnd then `Exists else `Forall in
    let bounds = [ (tv "x", sort); (tv "y", sort) ] in
    let parts =
      List.init
        (1 + Random.State.int rnd 3)
        ~f:(fun _ ->
          if Random.State.int rnd 3 = 0 then
            Formula.geq (term rnd ~real) (term rnd ~real)
          else literal rnd ~real)
    in
    let rule =
      List.nth_exn (rules ~real)
        (Random.State.int rnd (List.length (rules ~real)))
    in
    let bounds', parts' =
      OnePointRule.eliminate (policy_of rule) q bounds parts
    in
    removed := !removed + List.length bounds - List.length bounds';
    let block bs ps =
      match q with
      | `Exists -> Formula.exists bs (Formula.and_of ps)
      | `Forall -> Formula.forall bs (Formula.or_of ps)
    in
    check ~quiet:true
      (sprintf "block %d (%s): %s" i (str_q q)
         (Formula.str_of (block bounds parts)))
      (valid (Formula.mk_iff (block bounds parts) (block bounds' parts')))
  done;
  printf "generated blocks: %d variables removed\n%!" !removed

let () =
  hand_checks ();
  generated_literals ();
  generated_pairs ();
  generated_blocks ();
  check "control: a wrong claim is told apart"
    (not
       (contract `Exists ~real:false
          (Formula.eq (var ~real:false "x") (var ~real:false "y"))
          (add ~real:false (var ~real:false "y") (const ~real:false 1))));
  printf "%d ok, %d failed\nDONE\n" !ok !failed;
  if !failed > 0 then exit 1
