(* Check of the muCLP optimizer's one-point step ([one_point_quantifiers],
   [MuCLP.OnePoint]).

   [OnePoint.formula] removes a quantified integer variable that a disjunct of a
   universal's body ([x <> e]) or a conjunct of an existential's ([x = e])
   fixes, [x] at coefficient 1 or -1, by substituting [e].  The rewrite is
   claimed an equivalence at every interpretation of the predicate variables.
   Checked here, on each predicate body of the problems below:
   - the equivalence, with every predicate atom [P(t1..tn)] read as
     [1*t1 + .. + n*tn >= k] for k in -3..3 (and as its negation), by Z3;
   - the number of bound variables left, against what the rule should leave:
     a coefficient-2 equation, an equation whose variable cancels, a disjunct
     that is not a disequation, and a variable bound under another binder of
     the same name (capture) are the negative cases;
   - on [benchmarks/muCLP/simple/one_point_update_loop_valid.hes] (the shape
     the transition-system translation gives a deterministic update), every
     quantifier is removed;
   - a control: a wrong substitution ([a + 1] for [a]) is told apart;
   - the field loads from JSON and its default is [false].

   Usage: one_point_quantifiers.exe LOOP.hes; one line per check, a tally,
   exit 1 on a failure. *)
open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let failed = ref 0

let check name b =
  if b then incr ok else incr failed;
  printf "%s %s\n%!" (if b then "ok" else "FAIL") name

let rec bound_count phi =
  match phi with
  | Formula.Atom _ -> 0
  | Formula.UnaryOp (_, p, _) -> bound_count p
  | Formula.BinaryOp (_, p, q, _) -> bound_count p + bound_count q
  | Formula.Bind (_, bs, p, _) -> List.length bs + bound_count p
  | Formula.LetFormula (_, _, _, p, _) -> bound_count p
  | Formula.LetRec _ -> 0

let interpret ~neg k phi =
  Formula.map_atom phi ~f:(function
    | Atom.App (Predicate.Var _, args, _) ->
        let sum =
          List.foldi args ~init:(T_int.zero ()) ~f:(fun i acc t ->
              T_int.mk_add acc (T_int.mk_mul (T_int.from_int (i + 1)) t))
        in
        let a = Formula.geq sum (T_int.from_int k) in
        if neg then Formula.mk_neg a else a
    | atm -> Formula.mk_atom atm)

let equivalent phi psi =
  List.for_all [ false; true ] ~f:(fun neg ->
      List.for_all (List.range (-3) 4) ~f:(fun k ->
          match
            Z3Smt.Z3interface.check_valid ~timeout:(Some 5000) ~id:None
              (LogicOld.get_fenv ())
              (Formula.mk_iff (interpret ~neg k phi) (interpret ~neg k psi))
          with
          | `Valid -> true
          | _ -> false))

let parse text =
  Or_error.ok_exn (MuCLP.Util.from_string ~print:(fun _ -> ()) text)

(* (name, body over [a b : int] using [P : int -> int -> bool], expected bound
   variables left) *)
let cases =
  [
    ("forall, one disequation", "forall (n: int). n != a + 1 \\/ P n b", 0);
    ( "forall, the translation's form",
      "forall (n: int) (m: int). 0 != 1 - n + a \\/ 0 != -100 + m + b \\/ P n m",
      0 );
    ("forall, negative coefficient", "forall (n: int). a - n != 3 \\/ P n n", 0);
    ("forall, coefficient 2 kept", "forall (n: int). 2 * n != a \\/ P n b", 1);
    ( "forall, cancelling variable kept",
      "forall (n: int). n != n + a \\/ P n b",
      1 );
    ("forall, inequality kept", "forall (n: int). n > a \\/ P n b", 1);
    ( "forall, equation (not a disequation) kept",
      "forall (n: int). n = a \\/ P n b",
      1 );
    ( "forall, chained",
      "forall (n: int) (m: int). n != m + 1 \\/ m != a \\/ P n m",
      0 );
    ("exists, one equation", "exists (n: int). n = a - 3 /\\ P n b", 0);
    ("exists, disequation kept", "exists (n: int). n != a /\\ P n b", 1);
    ( "nested, exists under forall",
      "forall (n: int). n != a \\/ (exists (k: int). k = n + 1 /\\ P k n)",
      0 );
    ( "capture: the substituted term's variable rebound inside",
      "forall (n: int). n != a + b \\/ (forall (b: int). P n b)",
      1 );
    ( "two candidates for one variable",
      "forall (n: int). n != a \\/ n != b \\/ P n n",
      0 );
  ]

let () =
  let loop = (Sys.get_argv ()).(1) in
  List.iter cases ~f:(fun (name, body, expected) ->
      let text =
        sprintf
          "forall (a: int) (b: int). Q a b\n\
           s.t.\n\
           Q (a: int) (b: int): bool =mu %s;\n\
           P (x: int) (y: int): bool =mu x >= y \\/ P (x + 1) y;\n"
          body
      in
      let m = parse text in
      let q =
        List.find_exn m.MuCLP.Problem.preds ~f:(fun p ->
            String.equal (Ident.name_of_pvar p.MuCLP.Pred.name) "Q")
      in
      let after = MuCLP.OnePoint.formula q.body in
      check (name ^ ": equivalent") (equivalent q.body after);
      check
        (sprintf "%s: %d bound variable(s) left (got %d)" name expected
           (bound_count after))
        (bound_count after = expected));
  (* control: the equivalence check rejects a wrong substitution *)
  (let m =
     parse
       "forall (a: int) (b: int). Q a b\n\
        s.t.\n\
        Q (a: int) (b: int): bool =mu forall (n: int). n != a \\/ P n b;\n\
        R (a: int) (b: int): bool =mu P (a + 1) b;\n\
        P (x: int) (y: int): bool =mu x >= y \\/ P (x + 1) y;\n"
   in
   let body name =
     (List.find_exn m.preds ~f:(fun p ->
          String.equal (Ident.name_of_pvar p.MuCLP.Pred.name) name))
       .body
   in
   check "control: a wrong substitution is told apart"
     (not (equivalent (body "Q") (body "R"))));
  let m = Or_error.ok_exn (MuCLP.Util.from_file ~print:(fun _ -> ()) loop) in
  let m' = MuCLP.OnePoint.problem m in
  let before =
    List.sum (module Int) m.preds ~f:(fun p -> bound_count p.MuCLP.Pred.body)
  in
  let after =
    List.sum (module Int) m'.preds ~f:(fun p -> bound_count p.MuCLP.Pred.body)
  in
  check
    (sprintf "loop file: %d bound variable(s) before, 0 after (got %d)" before
       after)
    (before > 0 && after = 0);
  List.iter2_exn m.preds m'.preds ~f:(fun p p' ->
      check "loop file: body equivalent" (equivalent p.body p'.body));
  check "field loads from JSON, default false"
    (match MuCLP.Optimizer.Config.of_yojson (Yojson.Safe.from_string "{}") with
    | Ok { one_point_quantifiers = false; _ } -> true
    | _ -> false);
  check "field loads from JSON, true"
    (match
       MuCLP.Optimizer.Config.of_yojson
         (Yojson.Safe.from_string "{\"one_point_quantifiers\": true}")
     with
    | Ok { one_point_quantifiers = true; _ } -> true
    | _ -> false);
  printf "%d ok, %d failed\n" !ok !failed;
  if !failed > 0 then exit 1
