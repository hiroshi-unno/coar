(* Check of the one-point step's game-shape extension ([one_point_split],
   [MuCLP.OnePoint.formula_split]).

   [formula_split] adds to the one-point rule (now also over the reals, for a
   literal equation [x = e]) three rewrites, each claimed an equivalence at
   every interpretation of the predicate variables:
   (S1) disjuncts [a < b] and [b < a] of a universal's body read as [a <> b];
   (S2) [forall X. F \/ R \/ (C1 /\ .. /\ Ck)] distributed into
        [F \/ /\i (forall X. R \/ Ci)], [X] not free in [F], when every [Ci]
        fixes one of [X];
   (S3) dually [exists X. F /\ R /\ (D1 \/ .. \/ Dk)];
   (S3') either guard read through nested operands: a [Ci] ([Di]) whose
        part is itself a conjunction (disjunction) of accepted operands.
   Checked here:
   - on generated instances of the shape a game generator writes (an
     opponent's choice among k moves, each coordinate's disequation spelled
     by two strict orders in one of four ways, some coordinates guarded by an
     inequality instead, a part free of the bound variables, and a player's
     move as an existential over a disjunction of equation groups), each
     body against its rewrite by Z3 (linear real arithmetic, a decision
     procedure, so the comparison is exact), with every predicate atom
     [P(t1..tn)] read as [1*t1 + .. + n*tn >= k] for k in -2..2 and as its
     negation (10 readings);
   - the bound variables left: none where every coordinate of every move is
     a disequation (equation), otherwise no more along any path from the
     root than before (the copies of (S2)/(S3) may raise the total), and
     the counts the rule must keep in the
     non-cases (a one-sided pair, two different terms, an operand that fixes
     nothing, so no distribution, and a non-literal real equation);
   - capture: a substituted term's variable rebound inside;
   - the integer reading of (S1) through the linear solver;
   - a control: a wrong rewrite is told apart;
   - (S3'): the GenSys move-beside-stay shape (nested and single binder
     blocks) and its universal dual lose every bound variable through one
     nested distribution, and the non-cases (a nested operand that fixes
     nothing, an operand with no nested part) are kept, no nested
     distribution counted;
   - with FILE arguments (muCLP problems), [problem_split]: every body of
     each file against its rewrite with the added continuation predicates
     (S4) substituted back, each continuation free of itself, and the bound
     variables before and after; a body Z3 does not decide within 300 s
     (four-heap Nim) is reported "unchecked", apart from a counterexample,
     which fails;
   - the field loads from JSON and its default is [true];
   - [~linear_real] (the optimizer's [one_point_linear_real]): a real
     equation in which the bound variable has coefficient 1 or -1, in the
     normalised form the SMT-LIB reader writes ([0 = z - y]), removes it, a
     coefficient other than +-1 does not, the reading is off without the
     flag, and 200 generated instances with the moves written in that form
     are equivalent and lose every bound variable; the field's default is
     [false];
   - [~linear_real ~linear_real_atomic] (the optimizer's default): without the
     split a real equation is read only when its solution is one variable or
     a constant; on the split path also when it is a translation [y + c]
     (a GenSys move [z = x + 1], under either quantifier), and on neither a
     solution with two variables, a coefficient -1 (a sum constraint) or a
     scaled variable, each case equivalent to its rewrite.

   Usage: one_point_split.exe [FILE ...]; one line per check (generated
   instances: per failure only), a tally of ok, failed and unchecked, exit 1
   on a failure. *)
open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let failed = ref 0
let unchecked = ref 0

let check ?(quiet = false) name b =
  if b then incr ok else incr failed;
  if (not quiet) || not b then
    printf "%s %s\n%!" (if b then "ok" else "FAIL") name

let rec bound_count phi =
  match phi with
  | Formula.Atom _ -> 0
  | Formula.UnaryOp (_, p, _) -> bound_count p
  | Formula.BinaryOp (_, p, q, _) -> bound_count p + bound_count q
  | Formula.Bind (_, bs, p, _) -> List.length bs + bound_count p
  | Formula.LetFormula (_, _, _, p, _) -> bound_count p
  | Formula.LetRec _ -> 0

(* the most variables bound along one path from the root: (S2)/(S3) copy a
   block's remaining variables into each copy, so the total count can grow,
   but no path may get more binders than it had *)
let rec path_bound phi =
  match phi with
  | Formula.Atom _ -> 0
  | Formula.UnaryOp (_, p, _) -> path_bound p
  | Formula.BinaryOp (_, p, q, _) -> max (path_bound p) (path_bound q)
  | Formula.Bind (_, bs, p, _) -> List.length bs + path_bound p
  | Formula.LetFormula (_, _, _, p, _) -> path_bound p
  | Formula.LetRec _ -> 0

let interpret ~neg k phi =
  Formula.map_atom phi ~f:(function
    | Atom.App (Predicate.Var _, args, _) ->
        let is_real =
          List.exists args ~f:(fun t -> Term.is_real_sort (Term.sort_of t))
        in
        let a =
          if is_real then
            let sum =
              List.foldi args ~init:(T_real.rzero ()) ~f:(fun i acc t ->
                  T_real.mk_radd acc
                    (T_real.mk_rmul (T_real.mk_real (Q.of_int (i + 1))) t))
            in
            Formula.mk_atom (T_real.mk_rgeq sum (T_real.mk_real (Q.of_int k)))
          else
            let sum =
              List.foldi args ~init:(T_int.zero ()) ~f:(fun i acc t ->
                  T_int.mk_add acc (T_int.mk_mul (T_int.from_int (i + 1)) t))
            in
            Formula.geq sum (T_int.from_int k)
        in
        if neg then Formula.mk_neg a else a
    | atm -> Formula.mk_atom atm)

(* [None] when equivalent at every reading; otherwise the first reading
   that is not, and what Z3 said there ([Invalid] is a counterexample,
   anything else is undecided within the budget) *)
let equivalence ?(timeout = 20000) phi psi =
  List.find_map [ false; true ] ~f:(fun neg ->
      List.find_map (List.range (-2) 3) ~f:(fun k ->
          match
            Z3Smt.Z3interface.check_valid ~timeout:(Some timeout) ~id:None
              (LogicOld.get_fenv ())
              (Formula.mk_iff (interpret ~neg k phi) (interpret ~neg k psi))
          with
          | `Valid -> None
          | `Invalid _ -> Some (sprintf "neg=%b k=%d: counterexample" neg k)
          | _ -> Some (sprintf "neg=%b k=%d: undecided in %d ms" neg k timeout)))

let equivalent phi psi = Option.is_none (equivalence phi psi)

let parse text =
  Or_error.ok_exn (MuCLP.Util.from_string ~print:(fun _ -> ()) text)

(* the body of [Q] in a problem over [n] free reals [x1..xn] and a predicate
   [P] of [n] reals *)
let body_of_text ?(sort = "real") ?(pargs = None) n body =
  let params =
    String.concat ~sep:" "
      (List.init n ~f:(fun j -> sprintf "(x%d: %s)" (j + 1) sort))
  in
  let pparams =
    match pargs with
    | Some p -> p
    | None ->
        String.concat ~sep:" "
          (List.init n ~f:(fun j -> sprintf "(p%d: %s)" (j + 1) sort))
  in
  let qargs =
    String.concat ~sep:" " (List.init n ~f:(fun j -> sprintf "x%d" (j + 1)))
  in
  let zero = if String.equal sort "real" then "0.0" else "0" in
  let text =
    sprintf
      "forall %s. Q %s\ns.t.\nQ %s: bool =mu %s;\nP %s: bool =mu p1 >= %s;\n"
      params qargs params body pparams zero
  in
  let m = parse text in
  (List.find_exn m.MuCLP.Problem.preds ~f:(fun p ->
       String.equal (Ident.name_of_pvar p.MuCLP.Pred.name) "Q"))
    .body

let vars pre n = List.init n ~f:(fun j -> sprintf "%s%d" pre (j + 1))

let binder pre n =
  String.concat ~sep:" " (List.map (vars pre n) ~f:(sprintf "(%s: real)"))

let papp pre n = "P " ^ String.concat ~sep:" " (vars pre n)

(* a disequation [y <> e] spelled in one of the four ways (S1) reads *)
let spell_neq rnd y e =
  match Random.State.int rnd 4 with
  | 0 -> sprintf "((%s < %s) \\/ (%s < %s))" y e e y
  | 1 -> sprintf "((%s < %s) \\/ (%s < %s))" e y y e
  | 2 -> sprintf "((%s > %s) \\/ (%s > %s))" y e e y
  | _ -> sprintf "((%s < %s) \\/ (%s > %s))" y e y e

let term rnd j =
  match Random.State.int rnd 4 with
  | 0 -> "0.0"
  | 1 -> sprintf "x%d" j
  | 2 -> sprintf "(x%d + 1.0)" j
  | _ -> sprintf "(x1 - %d.0)" (Random.State.int rnd 3)

(* one generated instance: (text of the body, number of bound variables the
   rewrite must leave, or [None] when the generator does not know) *)
let gen ?(linear = false) rnd =
  let n = 1 + Random.State.int rnd 3 in
  let k = 1 + Random.State.int rnd 3 in
  let guards = Random.State.bool rnd in
  let full = ref true in
  let move () =
    String.concat ~sep:" \\/ "
      (List.init n ~f:(fun j0 ->
           let j = j0 + 1 in
           let y = sprintf "y%d" j in
           if guards && Random.State.int rnd 3 = 0 then (
             full := false;
             sprintf "((%s < 0.0) \\/ (x%d < (%s + 1.0)))" y j y)
           else spell_neq rnd y (term rnd j)))
  in
  let free_part = if Random.State.bool rnd then "(x1 > 2.0) \\/ " else "" in
  let with_exists = Random.State.bool rnd in
  let exists_full = ref true in
  let psi =
    if with_exists then
      let group () =
        String.concat ~sep:" /\\ "
          (List.init n ~f:(fun j0 ->
               let j = j0 + 1 in
               match Random.State.int rnd 4 with
               | 0 when linear -> sprintf "(0.0 = z%d - y%d)" j j
               | 1 when linear -> sprintf "((y%d - z%d) = 1.0)" j j
               | 2 when linear -> sprintf "((x1 + z%d) = (y%d + 1.0))" j j
               | 0 -> sprintf "(z%d = y%d)" j j
               | 1 -> sprintf "(y%d = z%d)" j j
               | 2 -> sprintf "(z%d = (y%d + 1.0))" j j
               | _ ->
                   exists_full := false;
                   sprintf "(y%d <= z%d)" j j))
      in
      let d = 1 + Random.State.int rnd 3 in
      sprintf "(exists %s. (%s) /\\ %s)" (binder "z" n)
        (String.concat ~sep:" \\/ "
           (List.init d ~f:(fun _ -> "(" ^ group () ^ ")")))
        (papp "z" n)
    else papp "y" n
  in
  let moves =
    String.concat ~sep:" /\\ " (List.init k ~f:(fun _ -> "(" ^ move () ^ ")"))
  in
  let body =
    sprintf "forall %s. %s(%s) \\/ %s" (binder "y" n) free_part moves psi
  in
  let expected =
    if !full && ((not with_exists) || !exists_full) then Some 0 else None
  in
  (n, body, expected)

let field_checks () =
  check "field loads from JSON, default true"
    (match MuCLP.Optimizer.Config.of_yojson (Yojson.Safe.from_string "{}") with
    | Ok { one_point_split = true; _ } -> true
    | _ -> false);
  check "field loads from JSON, false"
    (match
       MuCLP.Optimizer.Config.of_yojson
         (Yojson.Safe.from_string "{\"one_point_split\": false}")
     with
    | Ok { one_point_split = false; _ } -> true
    | _ -> false);
  check "linear_real fields load from JSON, default true"
    (match MuCLP.Optimizer.Config.of_yojson (Yojson.Safe.from_string "{}") with
    | Ok
        {
          one_point_linear_real = true;
          one_point_linear_real_atomic = true;
          _;
        } ->
        true
    | _ -> false);
  check "linear_real field loads from JSON, false"
    (match
       MuCLP.Optimizer.Config.of_yojson
         (Yojson.Safe.from_string "{\"one_point_linear_real\": false}")
     with
    | Ok { one_point_linear_real = false; _ } -> true
    | _ -> false)

(* (name, number of free reals, body, bound variables left with
   [~linear_real], bound variables left without it) *)
let linear_cases =
  [
    ( "linear real: 0 = z - x, the reader's normal form",
      1,
      "exists (z1: real). (0.0 = z1 - x1) /\\ P z1",
      0,
      1 );
    ( "linear real: x - z = 1, coefficient -1",
      1,
      "exists (z1: real). (x1 - z1 = 1.0) /\\ P z1",
      0,
      1 );
    ( "linear real: a sum fixes one of two",
      2,
      "exists (z1: real) (z2: real). (z1 + z2 = x1 + 1.0) /\\ P z1 z2",
      1,
      2 );
    ( "linear real: under a universal, a negated equation",
      1,
      "forall (y1: real). not (0.0 = y1 - x1) \\/ P y1",
      0,
      1 );
    ( "linear real: under a universal, a disequation",
      1,
      "forall (y1: real). (0.0 != x1 - y1 + 2.0) \\/ P y1",
      0,
      1 );
    ( "linear real: a move group of the U-CHC games",
      2,
      "exists (z1: real) (z2: real). ((0.0 = z1 - x1) /\\ (z2 = 0.0) \\/ (0.0 \
       = z2 - x2) /\\ (z1 = 0.0)) /\\ P z1 z2",
      0,
      2 );
    ( "linear real non-case: coefficient 2 kept",
      1,
      "exists (z1: real). (2.0 * z1 = x1) /\\ P z1",
      1,
      1 );
    ( "linear real non-case: z on both sides kept",
      1,
      "exists (z1: real). (z1 + x1 = z1 + z1) /\\ P z1",
      1,
      1 );
  ]

(* (name, number of free reals, body, bound variables left with
   [~linear_real ~linear_real_atomic] on the split path ([formula_split]),
   bound variables left on the rewrite without the split): without the
   split only a solution that is one variable or a constant is substituted;
   the split path also substitutes a translation [y + c], and neither
   substitutes a solution with two variables, a coefficient -1 (a sum
   constraint) or a scaled variable; without the split a block whose
   equations sit under a disjunction keeps its binders (nothing is
   distributed) *)
let atomic_cases =
  [
    ( "atomic: 0 = z - x, solution a variable",
      1,
      "exists (z1: real). (0.0 = z1 - x1) /\\ P z1",
      0,
      0 );
    ( "translation: x - z = 1, solution x - 1, read on the split path only",
      1,
      "exists (z1: real). (x1 - z1 = 1.0) /\\ P z1",
      0,
      1 );
    ( "translation: z = x + 1 (a move), read on the split path only",
      1,
      "exists (z1: real). (z1 = x1 + 1.0) /\\ P z1",
      0,
      1 );
    ( "atomic: z + 1 = 3, solution a constant",
      1,
      "exists (z1: real). (z1 + 1.0 = 3.0) /\\ P z1",
      0,
      0 );
    ( "atomic: a sum constraint kept",
      2,
      "exists (z1: real) (z2: real). (z1 + z2 = 1.0) /\\ P z1 z2",
      2,
      2 );
    ( "translation non-case: z + x = 1, solution 1 - x (coefficient -1), kept",
      1,
      "exists (z1: real). (z1 + x1 = 1.0) /\\ P z1",
      1,
      1 );
    ( "translation non-case: z = x1 + x2 + 1, two variables, kept",
      2,
      "exists (z1: real). (z1 = x1 + x2 + 1.0) /\\ P z1 x2",
      1,
      1 );
    ( "translation non-case: z - 2x = 1, scaled solution, kept",
      1,
      "exists (z1: real). (z1 - 2.0 * x1 = 1.0) /\\ P z1",
      1,
      1 );
    ( "atomic: under a universal, a negated equation",
      1,
      "forall (y1: real). not (0.0 = y1 - x1) \\/ P y1",
      0,
      0 );
    ( "translation: under a universal, y = x + 2 read on the split path only",
      1,
      "forall (y1: real). (0.0 != x1 - y1 + 2.0) \\/ P y1",
      0,
      1 );
    ( "translation non-case: under a universal, a sum disequation kept",
      1,
      "forall (y1: real). (0.0 != x1 + y1 + 2.0) \\/ P y1",
      1,
      1 );
    ( "atomic: a move group of the U-CHC games",
      2,
      "exists (z1: real) (z2: real). ((0.0 = z1 - x1) /\\ (z2 = 0.0) \\/ (0.0 \
       = z2 - x2) /\\ (z1 = 0.0)) /\\ P z1 z2",
      0,
      2 );
    ( "translation: a GenSys move beside a stay, every coordinate removed",
      2,
      "exists (z1: real) (z2: real). (((z1 = x1 + 1.0) /\\ (z2 = x2) \\/ \
       (z1 = x1) /\\ (z2 = x2 - 1.0)) /\\ P z1 z2) \\/ ((z1 = x1) /\\ (z2 \
       = x2) /\\ P z2 z1)",
      0,
      2 );
  ]

let atomic_checks () =
  List.iter atomic_cases ~f:(fun (name, n, body, expected, unsplit) ->
      let phi = body_of_text n body in
      let after =
        MuCLP.OnePoint.formula_split ~linear_real:true ~linear_real_atomic:true
          phi
      in
      check (name ^ ": equivalent") (equivalent phi after);
      check
        (sprintf "%s: %d bound variable(s) left (got %d)" name expected
           (bound_count after))
        (bound_count after = expected);
      let plain =
        MuCLP.OnePoint.formula_gen ~linear_real:true ~linear_real_atomic:true
          ~real:true phi
      in
      check (name ^ ", without the split: equivalent") (equivalent phi plain);
      check
        (sprintf "%s, without the split: %d left (got %d)" name unsplit
           (bound_count plain))
        (bound_count plain = unsplit))

let linear_checks () =
  List.iter linear_cases ~f:(fun (name, n, body, with_, without) ->
      let phi = body_of_text n body in
      let after = MuCLP.OnePoint.formula_split ~linear_real:true phi in
      check (name ^ ": equivalent") (equivalent phi after);
      check
        (sprintf "%s: %d bound variable(s) left (got %d)" name with_
           (bound_count after))
        (bound_count after = with_);
      let plain = MuCLP.OnePoint.formula_split phi in
      check
        (sprintf "%s, without the flag: %d left (got %d)" name without
           (bound_count plain))
        (bound_count plain = without));
  let rnd = Random.State.make [| 20261114 |] in
  let gen_ok = ref 0 and gen_full = ref 0 in
  for i = 1 to 200 do
    let n, body, expected = gen ~linear:true rnd in
    let phi = body_of_text n body in
    let after = MuCLP.OnePoint.formula_split ~linear_real:true phi in
    let eq = equivalent phi after in
    let cnt =
      match expected with
      | Some e ->
          incr gen_full;
          bound_count after = e
      | None -> path_bound after <= path_bound phi
    in
    if eq && cnt then incr gen_ok;
    check ~quiet:true (sprintf "linear generated %d: equivalent [%s]" i body) eq;
    check ~quiet:true
      (sprintf
         "linear generated %d: bound variables %d -> %d (expected %s) [%s]" i
         (bound_count phi) (bound_count after)
         (Option.value_map expected ~default:"no more per path" ~f:Int.to_string)
         body)
      cnt
  done;
  printf "linear generated: %d of 200 pass (%d with every coordinate fixed)\n%!"
    !gen_ok !gen_full

(* (S5), [~factor:true] (the optimizer's [one_point_split_factor]): the parts
   every operand of a conjunct (disjunct) shares are taken out when one of
   them fixes a bound variable, instead of distributing; (S6), with the same
   flag, the operands are grouped by the parts that fix a variable in them
   before a distribution; (S7) neither runs when every copy the distribution
   would make is left with no bound variable.  (name, number of
   free reals, body, bound variables left with [~factor], distributions
   expected with it, distributions expected without it) *)
let factor_cases =
  [
    ( "S5: an update shared by every clause, nothing else fixed",
      2,
      "forall (y1: real) (y2: real). (((y1 < x1) \\/ (x1 < y1) \\/ (y2 < \
       0.0)) /\\ ((y1 < x1) \\/ (x1 < y1) \\/ (2.0 < y2))) \\/ P y1 y2",
      1,
      0,
      1 );
    ( "S5 then S2: a shared update, then distinct moves",
      2,
      "forall (y1: real) (y2: real). (((y1 < x1) \\/ (x1 < y1) \\/ (y2 < \
       0.0) \\/ (0.0 < y2)) /\\ ((y1 < x1) \\/ (x1 < y1) \\/ (y2 < x2) \\/ \
       (x2 < y2))) \\/ P y1 y2",
      0,
      1,
      1 );
    ( "S5 under an existential: a shared equation",
      2,
      "exists (z1: real) (z2: real). ((z1 = x1) /\\ (z2 = 0.0) \\/ (z1 = x1) \
       /\\ (1.0 <= z2)) /\\ P z1 z2",
      1,
      0,
      1 );
    ( "S5: an operand that is only the shared parts",
      2,
      "forall (y1: real) (y2: real). (((y1 < x1) \\/ (x1 < y1)) /\\ ((y1 < x1) \
       \\/ (x1 < y1) \\/ (y2 < 0.0))) \\/ P y1 y2",
      1,
      0,
      1 );
    ( "S5 non-case: the shared part fixes nothing, distributed as before",
      2,
      "forall (y1: real). (((y1 < x1) \\/ (x1 < y1) \\/ (x2 > 0.0)) /\\ ((y1 < \
       0.0) \\/ (0.0 < y1) \\/ (x2 > 0.0))) \\/ P y1 x2",
      0,
      1,
      1 );
    ( "S7: every copy closed, distributed as without the flag",
      2,
      "forall (y1: real). (((y1 < x1) \\/ (x1 < y1) \\/ (x2 < 0.0)) /\\ ((y1 \
       < x1) \\/ (x1 < y1) \\/ (2.0 < x2))) \\/ P y1 x2",
      0,
      1,
      1 );
  ]

let factor_checks () =
  List.iter factor_cases
    ~f:(fun (name, n, body, expected, splits_with, splits_without) ->
      let phi = body_of_text n body in
      let s0 = Atomic.get MuCLP.OnePoint.split_count in
      let after = MuCLP.OnePoint.formula_split ~factor:true phi in
      let s1 = Atomic.get MuCLP.OnePoint.split_count in
      let plain = MuCLP.OnePoint.formula_split phi in
      let s2 = Atomic.get MuCLP.OnePoint.split_count in
      check (name ^ ": equivalent") (equivalent phi after);
      check (name ^ ": equivalent without the flag") (equivalent phi plain);
      check
        (sprintf "%s: %d bound variable(s) left (got %d)" name expected
           (bound_count after))
        (bound_count after = expected);
      check
        (sprintf "%s: %d distribution(s) with the flag (got %d), %d without \
                  (got %d)"
           name splits_with (s1 - s0) splits_without (s2 - s1))
        (s1 - s0 = splits_with && s2 - s1 = splits_without));
  (* (S6): three clauses, two of which share the update of [y1]: one copy
     per group (two), against one per clause (three) without the flag *)
  (let phi =
     body_of_text 2
       "forall (y1: real) (y2: real). (((y1 < x1) \\/ (x1 < y1) \\/ (y2 < \
        0.0)) /\\ ((y1 < x1) \\/ (x1 < y1) \\/ (2.0 < y2)) /\\ ((y1 < \
        0.0) \\/ (0.0 < y1) \\/ (y2 < x2))) \\/ P y1 y2"
   in
   let g0 = Atomic.get MuCLP.OnePoint.group_count in
   let after = MuCLP.OnePoint.formula_split ~factor:true phi in
   let g1 = Atomic.get MuCLP.OnePoint.group_count in
   let plain = MuCLP.OnePoint.formula_split phi in
   check "S6: grouped by the shared update: equivalent" (equivalent phi after);
   check
     (sprintf "S6: one regrouping (got %d), 2 bound variables left (got %d), \
               3 without the flag (got %d)"
        (g1 - g0) (bound_count after) (bound_count plain))
     (g1 - g0 = 1 && bound_count after = 2 && bound_count plain = 3));
  let rnd = Random.State.make [| 20261123 |] in
  let gen_ok = ref 0 in
  for i = 1 to 200 do
    let n, body, expected = gen rnd in
    let phi = body_of_text n body in
    let after = MuCLP.OnePoint.formula_split ~factor:true phi in
    let eq = equivalent phi after in
    let cnt =
      match expected with
      | Some e -> bound_count after = e
      | None -> path_bound after <= path_bound phi
    in
    if eq && cnt then incr gen_ok;
    check ~quiet:true (sprintf "factor generated %d: equivalent [%s]" i body) eq;
    check ~quiet:true
      (sprintf "factor generated %d: bound variables %d -> %d (expected %s) [%s]"
         i (bound_count phi) (bound_count after)
         (Option.value_map expected ~default:"no more per path" ~f:Int.to_string)
         body)
      cnt
  done;
  printf "factor generated: %d of 200 pass\n%!" !gen_ok

(* (S3'), the guard read through nested operands: (name, number of free
   reals, body, bound variables left, distributions only the nested reading
   accepted).  The first is the shape of the GenSys games as issy encodes
   them: a move beside a "stay" alternative, one existential per
   coordinate, the moves one disjunction below the existential's body *)
let nested_cases =
  [
    ( "S3': moves one disjunction deeper, beside a stay alternative",
      2,
      "exists (z1: real). exists (z2: real). (((z1 = 0.0) /\\ (z2 = x2) \\/ \
       (z1 = x1) /\\ (z2 = 0.0)) /\\ P z1 z2) \\/ ((x1 = z1) /\\ (x2 = z2) \
       /\\ P z2 z1)",
      0,
      1 );
    ( "S3': the same under one block of two variables",
      2,
      "exists (z1: real) (z2: real). (((z1 = 0.0) /\\ (z2 = x2) \\/ (z1 = \
       x1) /\\ (z2 = 0.0)) /\\ P z1 z2) \\/ ((x1 = z1) /\\ (x2 = z2) /\\ P \
       z2 z1)",
      0,
      1 );
    ( "S3' under a universal: opponent moves one conjunction deeper",
      1,
      "forall (y1: real). ((((y1 < x1) \\/ (x1 < y1)) /\\ ((y1 < 0.0) \\/ \
       (0.0 < y1))) \\/ P y1) /\\ ((y1 < x1 + 1.0) \\/ (x1 + 1.0 < y1) \\/ P \
       (y1 + 1.0))",
      0,
      1 );
    ( "S3' non-case: a nested move that fixes nothing, kept",
      1,
      "exists (z1: real). (((z1 = 0.0) \\/ ((0.0 <= z1) /\\ (z1 <= x1))) /\\ \
       P z1) \\/ ((z1 = x1) /\\ P z1)",
      1,
      0 );
    ( "S3' non-case: an operand with no nested disjunction fixes nothing, kept",
      1,
      "exists (z1: real). ((x1 <= z1) /\\ P z1) \\/ ((z1 = x1) /\\ P z1)",
      1,
      0 );
  ]

let nested_checks () =
  List.iter nested_cases ~f:(fun (name, n, body, expected, nested) ->
      let phi = body_of_text n body in
      let n0 = Atomic.get MuCLP.OnePoint.nested_count in
      let after = MuCLP.OnePoint.formula_split ~factor:true phi in
      let n1 = Atomic.get MuCLP.OnePoint.nested_count in
      check (name ^ ": equivalent") (equivalent phi after);
      check
        (sprintf "%s: %d bound variable(s) left (got %d), %d nested \
                  distribution(s) (got %d)"
           name expected (bound_count after) nested (n1 - n0))
        (bound_count after = expected && n1 - n0 = nested))

(* (name, number of free reals, body, bound variables left, or [None]) *)
let cases =
  [
    ( "S1: a pair, both orders",
      1,
      "forall (y1: real). (y1 < x1) \\/ (x1 < y1) \\/ P y1",
      Some 0 );
    ( "S1: a pair written with >",
      1,
      "forall (y1: real). (y1 > x1 + 1.0) \\/ (x1 + 1.0 > y1) \\/ P y1",
      Some 0 );
    ( "S1 non-case: one-sided (< and <=) kept",
      1,
      "forall (y1: real). (y1 < x1) \\/ (x1 <= y1) \\/ P y1",
      Some 1 );
    ( "S1 non-case: two different terms kept",
      2,
      "forall (y1: real). (y1 < x1) \\/ (x2 < y1) \\/ P y1 x2",
      Some 1 );
    ( "S2: two moves",
      2,
      "forall (y1: real) (y2: real). (x1 > 2.0) \\/ (((y1 < 0.0) \\/ (0.0 < \
       y1) \\/ (y2 < x2) \\/ (x2 < y2)) /\\ ((y1 < x1) \\/ (x1 < y1) \\/ (y2 < \
       0.0) \\/ (0.0 < y2))) \\/ P y1 y2",
      Some 0 );
    ( "S2 non-case: an operand that fixes nothing, no distribution",
      1,
      "forall (y1: real). ((y1 < x1) \\/ (x1 < y1)) /\\ ((y1 < 0.0) \\/ (x1 < \
       y1 + 1.0)) \\/ P y1",
      Some 1 );
    ( "S3: two moves",
      2,
      "exists (z1: real) (z2: real). ((z1 = x1) /\\ (z2 = 0.0) \\/ (x2 = z2) \
       /\\ (z1 = 1.0)) /\\ P z1 z2",
      Some 0 );
    ( "S3 non-case: a disjunct without an equation",
      1,
      "exists (z1: real). ((z1 = x1) \\/ (x1 <= z1)) /\\ P z1",
      Some 1 );
    ( "real non-case: a non-literal equation kept",
      1,
      "exists (z1: real). (2.0 * z1 = x1) /\\ P z1",
      Some 1 );
    ( "S2 and S3 together, a guarded coordinate kept",
      2,
      "forall (y1: real) (y2: real). (((y1 < 0.0) \\/ (x1 < (y1 + 1.0)) \\/ \
       (y2 < x2) \\/ (x2 < y2)) /\\ ((y1 < x1) \\/ (x1 < y1) \\/ (y2 < 0.0) \
       \\/ (x2 < (y2 + 1.0)))) \\/ (exists (z1: real) (z2: real). (((0.0 <= \
       z1) /\\ ((z1 + 1.0) <= y1) /\\ (z2 = y2)) \\/ ((z1 = y1) /\\ (0.0 <= \
       z2) /\\ ((z2 + 1.0) <= y2))) /\\ P z1 z2)",
      (* one universal per move keeps its guarded coordinate, and one
         existential per (universal copy, move) keeps one coordinate *)
      Some 6 );
  ]

(* [problem_split] adds continuation predicates ((S4)): each is defined
   without recursion through itself, so substituting the definitions back
   (until none is left) must give bodies equivalent to the original ones *)
let file_checks file =
  let m = Or_error.ok_exn (MuCLP.Util.from_file ~print:(fun _ -> ()) file) in
  let m' = MuCLP.OnePoint.problem_split m in
  let old_names =
    List.map m.MuCLP.Problem.preds ~f:(fun p -> p.MuCLP.Pred.name)
  in
  let is_old n = List.mem old_names n ~equal:Ident.pvar_equal in
  let added =
    List.filter m'.MuCLP.Problem.preds ~f:(fun p ->
        not (is_old p.MuCLP.Pred.name))
  in
  let psub =
    Map.Poly.of_alist_exn
      (List.map added ~f:(fun p -> (p.MuCLP.Pred.name, (p.args, p.body))))
  in
  let rec unfold phi n =
    let phi' = Formula.subst_preds psub phi in
    if n = 0 || Set.for_all (Formula.pvs_of phi') ~f:is_old then phi'
    else unfold phi' (n - 1)
  in
  let kept =
    List.filter m'.MuCLP.Problem.preds ~f:(fun p -> is_old p.MuCLP.Pred.name)
  in
  let added_ok =
    List.for_all added ~f:(fun p ->
        (not (Set.mem (Formula.pvs_of p.body) p.name))
        && List.exists kept ~f:(fun q ->
            Stdlib.( = ) q.MuCLP.Pred.kind p.MuCLP.Pred.kind))
  in
  let count m =
    List.sum
      (module Int)
      m.MuCLP.Problem.preds
      ~f:(fun p -> bound_count p.MuCLP.Pred.body)
    + bound_count m.query
  in
  let path m =
    List.fold m.MuCLP.Problem.preds ~init:(path_bound m.query) ~f:(fun acc p ->
        max acc (path_bound p.MuCLP.Pred.body))
  in
  (* the bodies of a file are larger than the generated ones: a reading Z3
     leaves undecided is retried with a longer budget, and a failure says
     whether it is a counterexample or undecided *)
  let why =
    if List.length kept <> List.length m.preds then Some "predicates lost"
    else
      List.find_map
        ((m.query, m'.query)
        :: List.map2_exn m.preds kept ~f:(fun p p' ->
            (p.body, unfold p'.body 10)))
        ~f:(fun (a, b) ->
          match equivalence a b with
          | None -> None
          | Some _ -> equivalence ~timeout:300000 a b)
  in
  Option.iter why ~f:(printf "  %s: %s\n" (Filename.basename file));
  let name = Filename.basename file in
  let shape_ok = added_ok && path m' <= path m in
  let summary =
    sprintf
      "%s: %d continuation(s) not self-recursive, no path with more binders \
       (bound variables %d -> %d, per path %d -> %d)"
      name (List.length added) (count m) (count m') (path m) (path m')
  in
  match why with
  | Some w when String.is_substring w ~substring:"undecided" ->
      (* a reading Z3 does not decide in 300 s is neither a pass nor a
         counterexample: reported, not counted *)
      check summary shape_ok;
      incr unchecked;
      printf "unchecked %s: equivalence undecided by Z3 (%s)\n" name w
  | _ ->
      check
        (sprintf
           "%s; every body (continuations substituted back) and the query \
            equivalent"
           summary)
        (Option.is_none why && shape_ok)

let () =
  let files = List.tl_exn (Array.to_list (Sys.get_argv ())) in
  List.iter cases ~f:(fun (name, n, body, expected) ->
      let phi = body_of_text n body in
      let after = MuCLP.OnePoint.formula_split phi in
      check (name ^ ": equivalent") (equivalent phi after);
      match expected with
      | Some e ->
          check
            (sprintf "%s: %d bound variable(s) left (got %d)" name e
               (bound_count after))
            (bound_count after = e)
      | None -> ());
  (* capture: [x2] substituted for [y1] under a binder of [x2] *)
  (let phi =
     body_of_text 2
       "forall (y1: real). (y1 < x2) \\/ (x2 < y1) \\/ (forall (x2: real). P \
        y1 x2)"
   in
   let after = MuCLP.OnePoint.formula_split phi in
   check "capture: equivalent" (equivalent phi after);
   check "capture: the inner binder kept, the outer removed"
     (bound_count after = 1));
  (* (S1) at the integers, through the linear solver *)
  (let phi =
     body_of_text ~sort:"int" 1
       "forall (n: int). (n < x1 + 1) \\/ (x1 + 1 < n) \\/ P n"
   in
   let after = MuCLP.OnePoint.formula_split phi in
   check "int S1: equivalent" (equivalent phi after);
   check "int S1: removed" (bound_count after = 0));
  (* without [~split] the integer-only rule reads none of the game shapes *)
  (let phi =
     body_of_text 1 "forall (y1: real). (y1 < x1) \\/ (x1 < y1) \\/ P y1"
   in
   check "without split: real pair not read"
     (bound_count (MuCLP.OnePoint.formula phi) = 1));
  (* control: a wrong rewrite is told apart *)
  check "control: a wrong rewrite is told apart"
    (not
       (equivalent
          (body_of_text 1 "forall (y1: real). (y1 < x1) \\/ (x1 < y1) \\/ P y1")
          (body_of_text 1 "P (x1 + 1.0)")));
  (* generated instances *)
  let rnd = Random.State.make [| 20261113 |] in
  let gen_ok = ref 0 and gen_full = ref 0 in
  for i = 1 to 200 do
    let n, body, expected = gen rnd in
    let phi = body_of_text n body in
    let after = MuCLP.OnePoint.formula_split phi in
    let eq = equivalent phi after in
    let cnt =
      match expected with
      | Some e ->
          incr gen_full;
          bound_count after = e
      | None -> path_bound after <= path_bound phi
    in
    if eq && cnt then incr gen_ok;
    check ~quiet:true (sprintf "generated %d: equivalent [%s]" i body) eq;
    check ~quiet:true
      (sprintf
         "generated %d: bound variables %d -> %d, per path %d -> %d (expected \
          %s) [%s]"
         i (bound_count phi) (bound_count after) (path_bound phi)
         (path_bound after)
         (Option.value_map expected ~default:"no more per path" ~f:Int.to_string)
         body)
      cnt
  done;
  printf "generated: %d of 200 pass (%d with every coordinate fixed)\n%!"
    !gen_ok !gen_full;
  field_checks ();
  linear_checks ();
  atomic_checks ();
  factor_checks ();
  nested_checks ();
  List.iter files ~f:file_checks;
  printf "%d ok, %d failed, %d unchecked\n" !ok !failed !unchecked;
  if !failed > 0 then exit 1
