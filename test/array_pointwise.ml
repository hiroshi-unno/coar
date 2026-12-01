(* Does [Ast.ArrayPointwise] (the validator's [array_pointwise_elim]) keep its
   contract?

   - Exactness, on random satisfiability questions over an [Array Int Int]
     read at ground indices and at the variable of top-level universals
     (bodies Boolean combinations of [a[t] = e], [a[t] != e] with [e] linear
     in [t], and linear guards on [t]): wherever Z3 decides the original, the
     rewritten cases give the same answer (some case [sat] exactly when the
     original is [sat]), and every [sat] case's model, read back, satisfies
     the original -- the original with the model substituted, a closed
     formula, is asked of Z3 and its negation must be [unsat].  Every [sat]
     read-back is checked, also where Z3 does not decide the original.
   - The shape: no rewrite for a read at [t + 1], for a body comparing the
     cell by an order, for a universal of two variables, for an array
     compared with another array, or with no universal; a disjunction of
     array definitions is split into one case per disjunct.
   - A quantified body that is one Boolean array read [b[k]] (the atom
     [b[k] = true]), under a top-level existential and under an eliminated
     array's universal: never declined by an exception, and the
     existential's question is rewritten with Z3's answer.
   - Two arrays, the first one's universal reading the second at its
     variable (so both are eliminated, the first one's witness depending on
     the second): the read-back model satisfies the question.  Before the
     read-back closed the latest elimination first, the first array was
     closed against a dummy for the second and the model failed.
   - The two validation questions that motivated it (a step clause and a goal
     clause of [chc-lia-lin-arr-0000_goal_variant_sat] with a candidate [forall t. a[t] = t \/
     G(t)]), which Z3 5.1.0 leaves undecided at any budget: rewritten, each is
     answered [sat] within 2 s and the read-back model satisfies the
     original.  The original forms' answers at 2 s are printed, not asserted.
   Prints one line per check and exits 1 on any failure. *)

open Core
open Ast
open Ast.LogicOld
module Zi = Z3Smt.Z3interface

let failures = ref 0

let check name ok detail =
  printf "%-56s %s  %s\n" name (if ok then "ok" else "FAIL") detail;
  Out_channel.flush stdout;
  if not ok then incr failures

let si = T_int.SInt
let sa = T_array.SArray (si, si)
let lit n = T_int.mk_int (Z.of_int n)
let var name s = Term.mk_var (Ident.Tvar name) s
let a = var "a" sa
let select arr i = T_array.mk_select si si arr i
let fenv = Map.Poly.empty

let answer ?(ms = 3000) phis =
  match Zi.check_sat ~id:None ~timeout:(Some ms) fenv phis with
  | `Sat _ -> `Sat
  | `Unsat -> `Unsat
  | _ -> `Undecided

let str = function `Sat -> "sat" | `Unsat -> "unsat" | `Undecided -> "undecided"

(* does the read-back model satisfy [psi]?  the closed instance's negation
   must be unsat *)
let model_satisfies psi model =
  let sub =
    List.filter_map model ~f:(fun ((x, _), v) -> Option.map v ~f:(fun v -> (x, v)))
  in
  let closed = Formula.subst (Map.Poly.of_alist_exn sub) psi in
  Set.is_empty (Formula.tvs_of closed)
  && Poly.equal (answer [ Formula.negate closed ]) `Unsat

(* the rewrite's answer: [`Sat] with every [sat] case's model checked,
   [`Unsat] when every case is [unsat] *)
let rewritten_answer psi (r : ArrayPointwise.t) =
  let models_ok = ref true and any_sat = ref false and undecided = ref false in
  List.iter r.cases ~f:(fun c ->
      match Zi.check_sat ~id:None ~timeout:(Some 3000) fenv [ c.formula ] with
      | `Sat m -> (
          any_sat := true;
          match ArrayPointwise.read_back r c m with
          | Some m' -> if not (model_satisfies psi m') then models_ok := false
          | None -> models_ok := false)
      | `Unsat -> ()
      | _ -> undecided := true);
  ( (if !any_sat then `Sat else if !undecided then `Undecided else `Unsat),
    !models_ok )

let x = var "x" si
let y = var "y" si

let exactness () =
  Random.init 20261011;
  let n = 200 in
  let agree = ref 0 and decided = ref 0 and rewrote = ref 0 and models = ref 0 in
  let bad = ref [] in
  for trial = 1 to n do
    let tv = Ident.Tvar "t" in
    let t = Term.mk_var tv si in
    let small () = lit (Random.int 5 - 2) in
    let lin () =
      match Random.int 4 with
      | 0 -> T_int.mk_add t (small ())
      | 1 -> small ()
      | 2 -> x
      | _ -> T_int.mk_sub y t
    in
    let cell () =
      let e = lin () in
      if Random.int 4 = 0 then Formula.neq (select a t) e
      else Formula.eq (select a t) e
    in
    let guard () =
      match Random.int 4 with
      | 0 -> Formula.lt t x
      | 1 -> Formula.geq t (small ())
      | 2 -> Formula.eq t y
      | _ -> Formula.leq (T_int.mk_add t x) y
    in
    let body () =
      Formula.or_of
        (cell ()
         :: List.init (Random.int 3) ~f:(fun _ ->
                if Random.int 3 = 0 then cell ()
                else Formula.and_of [ guard (); guard () ]))
    in
    let univs =
      List.init (1 + Random.int 2) ~f:(fun _ ->
          Formula.mk_forall [ (tv, si) ] (body ()))
    in
    let ground_idx () =
      match Random.int 3 with 0 -> x | 1 -> y | _ -> small ()
    in
    let grounds =
      List.init (1 + Random.int 3) ~f:(fun _ ->
          let r = select a (ground_idx ()) in
          match Random.int 3 with
          | 0 -> Formula.neq r (ground_idx ())
          | 1 -> Formula.eq r (T_int.mk_add (ground_idx ()) (small ()))
          | _ -> Formula.lt r (small ()))
    in
    let arith = [ Formula.leq x (T_int.mk_add y (small ())) ] in
    let psi = Formula.and_of (arith @ grounds @ univs) in
    match ArrayPointwise.rewrite psi with
    | Error reason -> bad := sprintf "trial %d not rewritten: %s" trial reason :: !bad
    | Ok r ->
        incr rewrote;
        let orig = answer [ psi ] in
        let rw, models_ok = rewritten_answer psi r in
        if models_ok then incr models
        else bad := sprintf "trial %d: a read-back model fails" trial :: !bad;
        (match (orig, rw) with
        | `Undecided, _ -> ()
        | _ ->
            incr decided;
            if Poly.equal orig rw then incr agree
            else
              bad :=
                sprintf "trial %d: original %s, rewritten %s: %s" trial (str orig)
                  (str rw) (Formula.str_of psi)
                :: !bad)
  done;
  check "random questions rewritten" (!rewrote = n) (sprintf "%d/%d" !rewrote n);
  check "same answer wherever Z3 decides the original"
    (!agree = !decided && !decided > 0)
    (sprintf "%d/%d decided agree%s" !agree !decided
       (match List.rev !bad with [] -> "" | b :: _ -> "; first: " ^ b));
  check "every read-back model satisfies the original" (!models = !rewrote)
    (sprintf "%d/%d" !models !rewrote)

let not_rewritten name psi =
  check name
    (match ArrayPointwise.rewrite psi with Error _ -> true | Ok _ -> false)
    (Formula.str_of psi)

let shape () =
  let tv = Ident.Tvar "t" and uv = Ident.Tvar "u" in
  let t = Term.mk_var tv si and u = Term.mk_var uv si in
  let ground = Formula.neq (select a x) x in
  let univ body = Formula.mk_forall [ (tv, si) ] body in
  not_rewritten "no rewrite for a read at t + 1"
    (Formula.and_of
       [ ground; univ (Formula.eq (select a (T_int.mk_add t (lit 1))) t) ]);
  not_rewritten "no rewrite for a cell compared by an order"
    (Formula.and_of
       [ ground; univ (Formula.or_of [ Formula.geq (select a t) t; Formula.lt t x ]) ]);
  not_rewritten "no rewrite for a universal of two variables"
    (Formula.and_of
       [
         ground;
         Formula.mk_forall [ (tv, si); (uv, si) ]
           (Formula.or_of [ Formula.eq (select a t) t; Formula.lt u x ]);
       ]);
  not_rewritten "no rewrite for an array compared with another"
    (Formula.and_of
       [ ground; Formula.neq a (var "b" sa); univ (Formula.eq (select a t) t) ]);
  not_rewritten "no rewrite without a universal" ground;
  let b = var "b" sa in
  let split =
    Formula.and_of
      [
        Formula.or_of
          [
            Formula.and_of
              [ Formula.eq x y; Formula.eq b (T_array.mk_store si si a x (lit 0)) ];
            Formula.and_of
              [ Formula.neq x y; Formula.eq b (T_array.mk_store si si a x x) ];
          ];
        univ (Formula.or_of [ Formula.eq (select a t) t; Formula.lt t x ]);
        Formula.mk_exists [ (tv, si) ] (Formula.neq (select b t) t);
      ]
  in
  match ArrayPointwise.rewrite split with
  | Error r -> check "a disjunction of array definitions is split" false r
  | Ok r ->
      check "a disjunction of array definitions is split"
        (List.length r.cases = 2
        && List.for_all r.cases ~f:(fun c ->
               List.length c.elims = 1 && List.length c.defs = 1))
        (sprintf "%d cases" (List.length r.cases));
      let rw, ok = rewritten_answer split r in
      check "the split question's answer and model" (Poly.equal rw `Sat && ok)
        (str rw)

let motivating () =
  let step =
    {|(declare-fun x3 () Int)
(declare-fun x4 () Int)
(declare-fun x0 () Int)
(declare-fun x1 () (Array Int Int))
(declare-fun x2 () (Array Int Int))
(assert (let ((a!1 (= true
              (ite (= x4 x3) (= x2 (store x1 x3 0)) (= x2 (store x1 x3 x3)))))
      (a!2 (exists ((|#tvar61637| Int))
             (let ((a!1 (not (= 0 (- |#tvar61637| (select x2 |#tvar61637|)))))
                   (a!2 (or (not (= 0 (- 7 x4)))
                            (>= |#tvar61637| (+ 1 x3))
                            (>= |#tvar61637| 0)))
                   (a!3 (or (> 0 (- |#tvar61637| (+ 1 x3))) (< |#tvar61637| 0))))
               (and a!1 a!2 a!3 (or (<= 0 (- 6 x0)) (< |#tvar61637| x4))))))
      (a!3 (forall ((|#tvar61627| Int))
             (or (= 0 (- |#tvar61627| (select x1 |#tvar61627|)))
                 (and (= 0 (- 7 x4)) (< |#tvar61627| 0) (< |#tvar61627| x3))
                 (and (> 0 (- 6 x0)) (>= |#tvar61627| x4))
                 (and (<= 0 (- |#tvar61627| x3)) (>= |#tvar61627| 0))))))
  (and (> 0 (+ (- (- 1) x0) x3)) a!1 a!2 a!3)))
|}
  and goal =
    {|(declare-fun x2 () Int)
(declare-fun x4 () Int)
(declare-fun x0 () Int)
(declare-fun x1 () (Array Int Int))
(declare-fun x3 () Int)
(assert (let ((a!1 (not (= 0 (- (select x1 x3) x3))))
      (a!2 (forall ((|#tvar61647| Int))
             (or (= 0 (- |#tvar61647| (select x1 |#tvar61647|)))
                 (and (= 0 (- 7 x4)) (< |#tvar61647| 0) (< |#tvar61647| x2))
                 (and (> 0 (- 6 x0)) (>= |#tvar61647| x4))
                 (and (<= 0 (- |#tvar61647| x2)) (>= |#tvar61647| 0))))))
  (and a!1
       (> 0 (- (- 1) x3))
       (not (= 0 (- x3 x4)))
       (> 0 (- x0 x2))
       (> 0 (+ (- (- 1) x0) x3))
       a!2)))
|}
  in
  List.iter [ ("step", step); ("goal", goal) ] ~f:(fun (name, text) ->
      let file = Filename_unix.temp_file "array_pointwise" ".smt2" in
      Out_channel.write_all file ~data:text;
      (* the validator's question carries no [let]; the dump spells its
         sharing with them *)
      let psi =
        Formula.elim_let
          (SMT.Smtlib2.from_smt2_file ~print:(fun _ -> ()) ~inline:true file)
      in
      Core_unix.unlink file;
      match ArrayPointwise.rewrite psi with
      | Error r -> check (sprintf "the %s question is rewritten" name) false r
      | Ok r ->
          check (sprintf "the %s question is rewritten" name) true
            (sprintf "%d case(s)" (List.length r.cases));
          let t0 = Time_float.now () in
          let rw, ok = rewritten_answer psi r in
          let dt = Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) t0) in
          check
            (sprintf "the %s question: sat, model checked, < 2 s" name)
            (Poly.equal rw `Sat && ok && Float.(dt < 2.))
            (sprintf "%s in %.3f s" (str rw) dt);
          printf "%-56s info  %s\n"
            (sprintf "the original %s question at 2 s (not asserted)" name)
            (str (answer ~ms:2000 [ psi ])))

(* two arrays, the first one's universal reading the second at the same
   variable: the first array's read-back depends on the second's value, so the
   second must be known when the first is closed *)
let two_arrays () =
  let tv = Ident.Tvar "t" in
  let t = Term.mk_var tv si in
  let b = var "b" sa in
  let psi =
    Formula.and_of
      [
        Formula.neq (select a x) (lit 5);
        Formula.mk_forall [ (tv, si) ]
          (Formula.or_of
             [
               Formula.and_of [ Formula.eq (select a t) (lit 1); Formula.eq (select b t) (lit 0) ];
               Formula.and_of [ Formula.eq (select a t) (lit 2); Formula.neq (select b t) (lit 0) ];
             ]);
        Formula.eq (select b y) (lit 3);
        Formula.neq x y;
      ]
  in
  match ArrayPointwise.rewrite psi with
  | Error r -> check "two arrays: rewritten" false r
  | Ok r ->
      check "two arrays: rewritten" true
        (sprintf "%d case(s), %d elimination(s)" (List.length r.cases)
           (List.length (List.hd_exn r.cases).elims));
      let rw, ok = rewritten_answer psi r in
      check "two arrays: sat and the read-back model satisfies the question"
        (Poly.equal rw `Sat && ok) (str rw)

let scope_checks () =
  let passed = ref 0 in
  let ck name condition =
    if condition then incr passed;
    check name condition "scope"
  in
  let sat phi = Poly.equal (answer [phi]) `Sat in
  let unsat phi = Poly.equal (answer [phi]) `Unsat in
  let scope = "#array_point_scope_" in
  let occupied = Ident.Tvar (scope ^ "0") in
  let v = Term.mk_var occupied si in
  let z = Ident.Tvar "array_point_bound" in
  let zv = Term.mk_var z si in
  let ex = Formula.mk_exists [z, si] (Formula.eq zv (lit 0)) in
  let source = [ex; Formula.eq v (lit 1)] in
  ck "pointwise names: original existential is satisfiable"
    (sat (Formula.and_of source));
  let normal, _, fresh = Ident.with_replayed_fresh_names ~scope
      (fun () -> ArrayPointwise.normalise source) in
  ck "pointwise names: existential avoids input value"
    (sat (Formula.and_of normal) && not (Set.mem fresh occupied));
  ck "pointwise names: old shared-value mutant contradicts"
    (unsat (Formula.and_of [Formula.eq v (lit 0); Formula.eq v (lit 1)]));
  let _, _, clean = Ident.with_replayed_fresh_names ~scope
      (fun () -> ArrayPointwise.normalise [ex]) in
  ck "pointwise names: ordinary first draw remains"
    (Set.mem clean occupied);
  let arr_name = Ident.Tvar "array_point_scope_array" in
  let arr = Term.mk_var arr_name sa in
  let index = Ident.Tvar "array_point_scope_index" in
  let it = Term.mk_var index si in
  let univ value = Formula.mk_forall [index, si]
      (Formula.eq (select arr it) value) in
  let cell_question = Formula.and_of
      [univ (T_int.mk_add v (lit 1)); Formula.eq (select arr (lit 0)) (lit 1);
       Formula.eq v (lit 0)] in
  ck "pointwise cells: original has constant-one witness" (sat cell_question);
  (match Ident.with_replayed_fresh_names ~scope
      (fun () -> ArrayPointwise.rewrite cell_question) with
  | Error _ -> ck "pointwise cells: rewrite admitted" false
  | Ok r ->
      let verdict, models_ok = rewritten_answer cell_question r in
      ck "pointwise cells: case is satisfiable" (Poly.equal verdict `Sat);
      ck "pointwise cells: read-back satisfies original" models_ok;
      ck "pointwise cells: introduced names avoid input"
        (List.for_all r.cases ~f:(fun c -> Set.are_disjoint c.fresh
          (Formula.names_spelled_in cell_question))));
  let constant_question = Formula.mk_and (univ v) (Formula.eq v (lit 0)) in
  (match Ident.with_replayed_fresh_names ~scope
      (fun () -> ArrayPointwise.rewrite constant_question) with
  | Error _ -> ck "pointwise index: rewrite admitted" false
  | Ok r ->
      let verdict, models_ok = rewritten_answer constant_question r in
      ck "pointwise index: case stays satisfiable" (Poly.equal verdict `Sat);
      ck "pointwise index: reconstructed constant array is valid" models_ok);
  let tv = Ident.Tvar "array_point_scope_tv"
  and vv = Ident.Tvar "array_point_scope_vv" in
  let e : ArrayPointwise.elim =
    {arr = arr_name; arr_sort = sa; reads = []; tv; vv;
     phi = Formula.eq (Term.mk_var vv si) v; sols = [v]} in
  let witness = Ident.with_replayed_fresh_names ~scope
      (fun () -> ArrayPointwise.array_term e) in
  ck "pointwise reconstruction: free value retained"
    (Set.mem (Term.fvs_of witness) occupied);
  ck "pointwise reconstruction: selected value preserved"
    (unsat (Formula.neq (select witness (lit 0)) v));
  let old = T_array.mk_lambda (occupied, si) si v in
  ck "pointwise reconstruction: old index captured value"
    (sat (Formula.neq (select old (lit 0)) v));
  let head = Ident.Tvar "array_point_independent_head" in
  let hv = Term.mk_var head si in
  let app h = Term.mk_fvar_app h [si] si [lit 0] in
  let body = Formula.mk_and (Formula.eq hv (lit 0))
      (Formula.eq (app head) (lit 1)) in
  let pins = Formula.eq (app head) (lit 0) in
  let original = Formula.mk_exists [head, si] body in
  ck "pointwise namespace: original false in pinned background"
    (unsat (Formula.mk_and original pins));
  let normal, _, _ = ArrayPointwise.normalise [original] in
  ck "pointwise namespace: Skolem rename keeps independent head"
    (unsat (Formula.and_of (pins :: normal)));
  let wrong = Ident.Tvar "array_point_wrong_head" in
  let old_body = Formula.subst (Map.Poly.singleton head (Term.mk_var wrong si)) body in
  ck "pointwise namespace: old broad rename changes background"
    (sat (Formula.mk_and old_body pins));
  let uq = Formula.mk_and
      (Formula.mk_forall [head, si]
         (Formula.eq (select arr hv) (app head)))
      (Formula.eq (select arr (lit 0)) (lit 0)) in
  let one_pin = Formula.eq (app head) (lit 1) in
  ck "pointwise namespace: universal original contradicts pinned cell"
    (unsat (Formula.mk_and uq one_pin));
  (match ArrayPointwise.rewrite uq with
  | Error _ -> ck "pointwise namespace: universal rewrite admitted" false
  | Ok r -> ck "pointwise namespace: universal rename keeps function"
      (List.for_all r.cases ~f:(fun c -> unsat (Formula.mk_and c.formula one_pin))));
  let ax = Term.mk_var head sa in
  let ay = var "array_point_alias" sa in
  let def_question = Formula.and_of
      [Formula.eq ax ay; Formula.eq (app head) (lit 1); univ (lit 0)] in
  ck "pointwise namespace: unsafe array-definition substitution refused"
    (match ArrayPointwise.rewrite def_question with
    | Error why -> String.is_substring why ~substring:"unsafe scalar substitution"
    | Ok _ -> false);
  printf "array_pointwise_scope: %d ok, %d failures\n" !passed !failures

(* A quantified body that is one Boolean term read as a formula -- the atom
   [t = true] that [Formula.of_bool_term] builds for a read [b[k]] of an
   [Array Int Bool] -- under a top-level existential (renamed by the
   normalisation) and under the universal of an eliminated array (renamed by
   the elimination).  Before the renaming kept such a body a formula, both
   renamings unwrapped the bare term [b[k]] and failed an assertion, and the
   whole question was declined as "not rewritten" and asked again by the
   validator's fallback.  The existential's question is rewritten and its
   answer agrees with Z3's; the universal's is either rewritten or declined
   for its shape, never by an exception. *)
let boolean_atom_bodies () =
  let sb = T_array.SArray (si, T_bool.SBool) in
  let b = var "b" sb in
  let read_b i = Formula.of_bool_term (T_array.mk_select si T_bool.SBool b i) in
  let kv = Ident.Tvar "k" and tv = Ident.Tvar "t" in
  let k = Term.mk_var kv si and t = Term.mk_var tv si in
  check "the body b[k] is the atom (b[k] = true)"
    (match read_b k with
     | Formula.Atom (Atom.App (Predicate.Psym T_bool.Eq, [ _; r ], _), _) ->
         T_bool.is_true r
     | _ -> false)
    (Formula.str_of (read_b k));
  (* the validator's form of a negated cell read, [false != b[k]]: the
     other atom [T_bool.of_formula] returns as the bare term *)
  let neq_false =
    Formula.mk_atom
      (T_bool.mk_neq (T_bool.mk_false ()) (T_array.mk_select si T_bool.SBool b k))
  in
  check "existential (false != b[k]) body: no exception"
    (match
       ArrayPointwise.rewrite
         (Formula.and_of
            [ Formula.mk_exists [ (kv, si) ] neq_false;
              Formula.mk_forall [ (tv, si) ] (Formula.eq (select a t) t) ])
     with
     | Ok _ -> true
     | Error why -> not (String.is_prefix why ~prefix:"not rewritten"))
    (Formula.str_of neq_false);
  let ex = Formula.mk_exists [ (kv, si) ] (read_b k) in
  let ident = Formula.mk_forall [ (tv, si) ] (Formula.eq (select a t) t) in
  List.iter
    [ ("sat", Formula.and_of [ ex; ident; Formula.eq (select a (lit 0)) (lit 0) ]);
      ("unsat", Formula.and_of [ ex; ident; Formula.eq (select a (lit 0)) (lit 1) ]) ]
    ~f:(fun (want, psi) ->
      match ArrayPointwise.rewrite psi with
      | Error why ->
          check ("existential b[k] body (" ^ want ^ "): rewritten") false why
      | Ok r ->
          let verdict, models_ok = rewritten_answer psi r in
          let orig = answer [ psi ] in
          check
            ("existential b[k] body (" ^ want ^ "): rewritten, answer agrees")
            (String.equal (str verdict) want
            && (Poly.equal orig `Undecided || Poly.equal orig verdict)
            && models_ok)
            (sprintf "rewritten %s, original %s" (str verdict) (str orig)));
  let univ = Formula.mk_forall [ (tv, si) ] (read_b (select a t)) in
  let psi = Formula.and_of [ univ; Formula.eq (select a x) (lit 0) ] in
  check "universal b[a[t]] body: no exception"
    (match ArrayPointwise.rewrite psi with
     | Ok _ -> true
     | Error why -> not (String.is_prefix why ~prefix:"not rewritten"))
    (match ArrayPointwise.rewrite psi with
     | Ok _ -> "rewritten"
     | Error why -> why)

let () =
  scope_checks ();
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--scope-only") then
    exit (if !failures = 0 then 0 else 1);
  shape ();
  boolean_atom_bodies ();
  two_arrays ();
  motivating ();
  exactness ();
  printf "failures %d\n" !failures;
  if !failures > 0 then exit 1
