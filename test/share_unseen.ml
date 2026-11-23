(* The argument-sharing pass's unseen-variable rewrite
 * ([argument_reduction.share_determined.unseen_vacuity], [ClauseCone.unseen_var]):
 *
 * 1. The syntactic test on hand cases: a variable absent from the premises,
 *    and an integer-indexed array read only at a bound index whose binder's
 *    body is true at -1, are accepted; a read at a shifted index, a read
 *    under a guard false at -1 or mentioning another variable, a whole-array
 *    occurrence, an occurrence in the other side, a binder rebinding the
 *    variable and a one-valued sort are refused.
 * 2. Its lemma, by Z3: wherever the test accepts [x] against [r] for
 *    premises [P], [P /\ x <> r] is satisfiable exactly when [P] is (both
 *    asked, compared where both are decided), on random premise lists over
 *    integers and arrays of Booleans with planted guarded reads.  The guard
 *    test is mutation-checked: the cases a shifted-index or a wrong-guard
 *    acceptance would admit are shown by Z3 to break the equivalence.
 * 3. Exactness of the pass: on random problems over integers and arrays
 *    whose questions Z3 decides, the pass returns the same problem (up to
 *    fresh names) with the rewrite on and off, with and without
 *    [syntactic_first]; and it asks fewer questions on some.
 *
 * Run from the repository root:
 *   dune build test/share_unseen.exe && ./_build/default/test/share_unseen.exe *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

let parse text =
  let file = Filename_unix.temp_file "share_unseen" ".smt2" in
  Out_channel.write_all file ~data:text;
  let pcsp =
    PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file
  in
  Sys_unix.remove file;
  pcsp

(* ---- 1 and 2: the test and its lemma ---- *)

let arr = T_array.SArray (T_int.SInt, T_bool.SBool)
let tv s = Ident.Tvar s
let var s srt = Term.mk_var (tv s) srt
let ivar s = var s T_int.SInt
let x = var "x" arr
let a = var "a" arr
let sel t i = T_array.mk_select T_int.SInt T_bool.SBool t i

let bt b =
  T_bool.of_formula (if b then Formula.mk_true () else Formula.mk_false ())

let eq = Formula.eq
let lt t u = Formula.mk_atom (T_int.mk_lt t u)
let geq t u = Formula.mk_atom (T_int.mk_geq t u)
let zero = T_int.zero ()
let one = T_int.one ()
let forall j f = Formula.mk_forall [ (tv j, T_int.SInt) ] f
let j = ivar "j"
let n = ivar "n"
let m = ivar "m"

let unseen premises other =
  Preprocessing.ClauseCone.unseen_var ~premises ~other x arr

(* [forall j. j < 0 \/ j >= n \/ x[j] = false]: x read only on [0, n) *)
let guarded_x =
  forall "j" (Formula.or_of [ lt j zero; geq j n; eq (sel x j) (bt false) ])

let hand_cases =
  [
    ("absent", [ lt zero n ], a, true);
    ("absent, other mentions x", [ lt zero n ], x, false);
    ("guarded read", [ guarded_x ], a, true);
    ( "guarded read beside a read of a",
      [
        guarded_x;
        forall "j" (Formula.or_of [ lt j zero; eq (sel a j) (bt true) ]);
      ],
      a,
      true );
    ( "guarded read inside an existential body",
      [
        Formula.mk_exists
          [ (tv "j", T_int.SInt) ]
          (Formula.or_of [ lt j zero; eq (sel x j) (bt true) ]);
      ],
      a,
      true );
    ( "guarded read under a negated existential whose body is a conjunction",
      [
        Formula.mk_neg
          (Formula.mk_exists
             [ (tv "j", T_int.SInt) ]
             (Formula.and_of [ geq j zero; lt j n; eq (bt false) (sel x j) ]));
      ],
      a,
      true );
    ( "a conjunct guard that is true at -1",
      [
        Formula.mk_exists
          [ (tv "j", T_int.SInt) ]
          (Formula.and_of [ lt j zero; eq (bt false) (sel x j) ]);
      ],
      a,
      false );
    ( "shifted index",
      [
        forall "j"
          (Formula.or_of
             [ lt j zero; eq (sel x (T_int.mk_add j one)) (bt false) ]);
      ],
      a,
      false );
    ( "guard false at -1",
      [ forall "j" (Formula.or_of [ geq j zero; eq (sel x j) (bt false) ]) ],
      a,
      false );
    ( "guard mentions another variable",
      [ forall "j" (Formula.or_of [ lt j n; eq (sel x j) (bt false) ]) ],
      a,
      false );
    ("whole-array occurrence", [ eq x a ], a, false);
    ("ground read", [ eq (sel x zero) (bt true) ], a, false);
    (* a bound variable spelled [x] is another variable *)
    ( "a binder of the same name",
      [ Formula.mk_forall [ (tv "x", arr) ] (eq (sel x zero) (bt true)) ],
      a,
      true );
  ]

let () =
  List.iter hand_cases ~f:(fun (name, ps, other, expected) ->
      check ("hand case: " ^ name) (Bool.equal (unseen ps other) expected));
  (* a one-valued sort is refused even where nothing mentions the variable *)
  let unit_sort = T_dt.SUS ("U", []) in
  check "hand case: a sort with one value in some structure is refused"
    (not
       (Preprocessing.ClauseCone.unseen_var ~premises:[]
          ~other:(var "w" unit_sort) (var "v" unit_sort) unit_sort))

(* fields of a record: a field apart from the premises' reads is unseen *)
let () =
  let pcsp =
    parse
      "(set-logic HORN)\n\
       (declare-datatypes ((R 0)) (((mk (fa (Array Int Bool)) (fi Int)))))\n\
       (declare-fun P (R) Bool)\n\
       (assert (forall ((r R)) (P r)))\n\
       (check-sat)"
  in
  let rsort =
    Map.Poly.data (PCSP.Problem.senv_of pcsp)
    |> List.find_map ~f:(fun s ->
        match Logic.Sort.args_of s with
        | [ s ] -> Some (Logic.ExtTerm.to_old_sort s)
        | _ -> None)
    |> Option.value_exn
  in
  match rsort with
  | T_dt.SDT dt ->
      let r = var "r" rsort and r2 = var "r2" rsort in
      let fa t = T_dt.mk_sel dt "fa" t and fi t = T_dt.mk_sel dt "fi" t in
      let guarded_fa =
        forall "j" (Formula.or_of [ lt j zero; eq (sel (fa r) j) (bt false) ])
      in
      let case name ps target srt other expected =
        check ("field case: " ^ name)
          (Bool.equal
             (Preprocessing.ClauseCone.unseen_var ~premises:ps ~other target srt)
             expected)
      in
      case "array field read only at guarded indices"
        [ guarded_fa; lt zero (fi r) ]
        (fa r) arr a true;
      case "an integer field apart from the reads" [ guarded_fa ] (fi r)
        T_int.SInt n true;
      case "an integer field read by a premise"
        [ lt zero (fi r) ]
        (fi r) T_int.SInt n false;
      case "the record whole in a premise" [ eq r r2 ] (fa r) arr a false;
      case "the other side is the record's other field" [] (fi r) T_int.SInt
        (fi r) false;
      case "the other side is another record's field" [ guarded_fa ] (fa r) arr
        (fa r2) true;
      (* a selector of its own constructor is that field *)
      let built = T_dt.mk_cons dt "mk" [ x; n ] in
      case "a field of a constructor application is its argument" [ guarded_x ]
        (fa built) arr a true;
      case "and is seen where the argument is" [ eq x a ] (fa built) arr a false
  | _ -> check "the record sort is read" false

let decide phis =
  match
    Z3Smt.Z3interface.check_sat ~timeout:(Some 5000) ~id:None Map.Poly.empty
      phis
  with
  | `Sat _ -> Some true
  | `Unsat -> Some false
  | _ -> None

(* the caller's question: do these premises about [v] alone admit two values *)
let two_values ps v srt =
  match Preprocessing.ClauseCone.two_value_query ~premises:ps v srt with
  | None -> false
  | Some query -> Option.equal Bool.equal (decide query) (Some true)

let () =
  let v = tv "two_values_scope" in
  let scalar = Term.mk_var v T_bool.SBool in
  let alias = Formula.mk_atom (Atom.mk_pvar_app (Ident.tvar_to_pvar v) [] []) in
  let mixed = Formula.mk_forall [v, T_int.SInt] alias in
  check "two-value query refuses a binder masking an outer Boolean alias"
    (Option.is_none
       (Preprocessing.ClauseCone.two_value_query ~premises:[mixed] v T_bool.SBool));
  check "mixed-sort Boolean alias does not prove independence"
    (not (Preprocessing.ClauseCone.unseen_var ~two_values ~premises:[mixed]
       ~other:(bt true) scalar T_bool.SBool));
  check "Boolean tautology still admits two values"
    (two_values [Formula.mk_or alias (Formula.mk_neg alias)] v T_bool.SBool);
  check "Boolean truth premise admits only one value"
    (not (two_values [alias] v T_bool.SBool));
  (* A mutation control for the old name-only copying. This query does not
     supply evidence to the independence test above. *)
  let legacy_copy () =
    let w = Term.mk_var (Ident.mk_fresh_tvar ()) T_bool.SBool in
    w, Formula.subst (Map.Poly.singleton v w) mixed
  in
  let w1, p1 = legacy_copy () and w2, p2 = legacy_copy () in
  check "unguarded copying leaves the original alias in both copies"
    Stdlib.(p1 = mixed && p2 = mixed);
  (* The raw mixed-sort spelling is refused by the current Z3 encoder.
     Rename its vacuous Int binder for independent semantic checks. *)
  let alpha = Formula.mk_forall [tv "two_values_distinct_int", T_int.SInt] alias in
  check "alpha-equivalent unguarded query admits unrelated fresh values"
    (Option.equal Bool.equal
       (decide [Formula.mk_neg (Formula.eq w1 w2); alpha; alpha]) (Some true));
  check "alpha-equivalent premise permits true"
    (Option.equal Bool.equal (decide [alpha; Formula.eq scalar (bt true)]) (Some true));
  check "alpha-equivalent premise forbids false"
    (Option.equal Bool.equal (decide [alpha; Formula.eq scalar (bt false)]) (Some false))

(* an integer variable bounded by premises about it alone *)
let () =
  let y = ivar "y" in
  let case name ps expected =
    check ("bound case: " ^ name)
      (Bool.equal
         (Preprocessing.ClauseCone.unseen_var ~two_values ~premises:ps ~other:n
            y T_int.SInt)
         expected)
  in
  case "a lower bound" [ geq y zero; lt n m ] true;
  case "two bounds leaving two values"
    [ geq y zero; lt y (T_int.mk_int (Z.of_int 2)) ]
    true;
  case "two bounds leaving one value" [ geq y zero; lt y one ] false;
  case "a bound against another variable" [ geq y n ] false;
  check "bound case: without the caller's question it is seen"
    (not
       (Preprocessing.ClauseCone.unseen_var
          ~premises:[ geq y zero ]
          ~other:n y T_int.SInt));
  (* the lemma on bounds, by Z3 *)
  List.iter
    [ [ geq y zero ]; [ geq y zero; lt y (T_int.mk_int (Z.of_int 2)); lt n m ] ]
    ~f:(fun ps ->
      check "the lemma holds for a bounded variable"
        (Option.equal Bool.equal (decide ps)
           (decide (Formula.mk_neg (Formula.eq y n) :: ps))));
  (* and fails where the bound leaves one value, which is refused *)
  let one_value = [ geq y zero; lt y one; eq n zero ] in
  check "mutation: one admitted value breaks the lemma"
    (Option.equal Bool.equal (decide one_value) (Some true)
    && Option.equal Bool.equal
         (decide (Formula.mk_neg (Formula.eq y n) :: one_value))
         (Some false))

(* [sat (P /\ x <> r)] against [sat P] *)
let lemma_holds ps other =
  match (decide ps, decide (Formula.mk_neg (eq x other) :: ps)) with
  | Some s1, Some s2 -> Some (Bool.equal s1 s2)
  | _ -> None

let () =
  (* the refused shapes the lemma's argument would get wrong: there the
     cell at -1 is fixed by the premises, so it cannot be changed to make
     [x] differ from anything, as [P /\ x[-1] = true] unsatisfiable beside a
     satisfiable [P] shows *)
  let minus_one = T_int.mk_int (Z.of_int (-1)) in
  let cell_fixed ps =
    Option.equal Bool.equal (decide ps) (Some true)
    && Option.equal Bool.equal
         (decide (eq (sel x minus_one) (bt true) :: ps))
         (Some false)
  in
  let wrong_guard =
    [ forall "j" (Formula.or_of [ geq j zero; eq (sel x j) (bt false) ]) ]
  in
  check "mutation: a guard false at -1 fixes the cell, and is refused"
    (cell_fixed wrong_guard && not (unseen wrong_guard a));
  let shifted =
    [
      forall "j"
        (Formula.or_of
           [ lt j zero; eq (sel x (T_int.mk_sub j one)) (bt false) ]);
    ]
  in
  check "mutation: a shifted read fixes the cell, and is refused"
    (cell_fixed shifted && not (unseen shifted a));
  (* and the accepted shape leaves it free *)
  check "the accepted shape leaves the cell at -1 free"
    (Option.equal Bool.equal
       (decide (eq (sel x minus_one) (bt true) :: [ guarded_x ]))
       (Some true));
  (* random premise lists *)
  let st = Random.State.make [| 20261022 |] in
  let ri k = Random.State.int st k in
  let atom () =
    match ri 13 with
    | 0 -> lt n m
    | 1 -> lt m zero
    | 2 -> eq n (T_int.mk_add m one)
    | 3 -> lt n zero
    | 4 -> guarded_x
    | 5 ->
        forall "j"
          (Formula.or_of [ lt j zero; geq j m; eq (sel x j) (sel a j) ])
    | 6 ->
        forall "j" (Formula.or_of [ lt j zero; eq (sel a j) (bt (ri 2 = 0)) ])
    | 7 -> eq (sel a n) (bt true)
    | 8 -> forall "j" (Formula.or_of [ geq j zero; eq (sel x j) (sel a j) ])
    | 9 -> eq (sel x n) (sel a m)
    | 10 -> eq x a
    | 11 ->
        Formula.mk_neg
          (Formula.mk_exists
             [ (tv "j", T_int.SInt) ]
             (Formula.and_of [ geq j zero; lt j m; eq (bt true) (sel x j) ]))
    | _ ->
        forall "j"
          (Formula.or_of
             [ lt j zero; geq j n; Formula.mk_neg (eq (sel x j) (sel a m)) ])
  in
  let accepted = ref 0 and decided = ref 0 and vacuous = ref 0 in
  let refused_broken = ref 0 in
  for _ = 1 to 400 do
    let ps = List.init (1 + ri 4) ~f:(fun _ -> atom ()) in
    if unseen ps a then (
      incr accepted;
      match lemma_holds ps a with
      | Some b ->
          incr decided;
          if Option.equal Bool.equal (decide ps) (Some false) then incr vacuous;
          check "the lemma holds on a random premise list" b
      | None -> ())
    else
      match lemma_holds ps a with Some false -> incr refused_broken | _ -> ()
  done;
  printf "lemma: %d random lists accepted, %d decided, %d of them vacuous\n"
    !accepted !decided !vacuous;
  check "the lemma is checked on many random lists" (!decided > 50);
  check "some random lists are vacuous" (!vacuous > 0);
  (* the check can fail: a test accepting every list would meet these *)
  printf "lemma: %d refused random lists on which it fails\n" !refused_broken;
  check "the lemma fails on some refused random lists" (!refused_broken > 0)

(* ---- 3: the pass with the rewrite on and off ---- *)

let base_config () =
  match
    Preprocessing.Preprocessor.Config.load_ext_file
      (Common.Util.ExtFile.Filename "./config/pcsat/preprocessor/enable.json")
  with
  | Ok (Common.Util.ExtFile.Instance c) -> c
  | Ok _ -> failwith "config not loaded"
  | Error e -> failwith (Error.to_string_hum e)

module Make (C : sig
  val config : Preprocessing.Preprocessor.Config.t
end) =
  Preprocessing.Preprocessor.Make (C)

let normalise_names s =
  let re = Str.regexp "[A-Za-z_#%][A-Za-z_#%]*[0-9]+" in
  let seen = Hashtbl.create (module String) in
  Str.global_substitute re
    (fun s ->
      let w = Str.matched_string s in
      let n =
        Hashtbl.find_or_add seen w ~default:(fun () -> Hashtbl.length seen)
      in
      sprintf "v%d" n)
    s

let questions = ref 0

let share ~unseen_vacuity ~syntactic_first pcsp =
  let module P = Make (struct
    let config = base_config ()
  end) in
  let dir = Filename_unix.temp_dir "share_unseen" "" in
  Core_unix.putenv ~key:"COAR_SHARE_VALID_DUMP" ~data:dir;
  let pcsp', added =
    P.share_determined_pvar_args ~syntactic_first ~unseen_vacuity
      ~bpvs:Set.Poly.empty ~timeout:(Some 2000) pcsp
  in
  Core_unix.unsetenv "COAR_SHARE_VALID_DUMP";
  let index = dir ^ "/index.tsv" in
  let asked =
    if Sys_unix.file_exists_exn index then
      List.length (In_channel.read_lines index)
    else 0
  in
  ignore (Sys_unix.command (sprintf "rm -rf %s" (Filename.quote dir)));
  questions := asked;
  normalise_names
    (sprintf "%s\nADDED %d" (PCSP.Problem.str_of pcsp') (List.length added))

(* an unknown P over two integers and two arrays of Booleans; a fact whose
   array arguments are each a copy, a variable constrained only on [0, n) or
   an unconstrained variable, and whose premises may be contradictory; a step
   passing the arrays on, possibly swapped; a goal *)
let gen_problem st =
  let ri k = Random.State.int st k in
  let arg k =
    match ri 3 with
    | 0 -> ("b0", None)
    | 1 ->
        ( sprintf "c%d" k,
          Some
            (sprintf
               "(forall ((j Int)) (or (< j 0) (>= j y0) (= (select c%d j) \
                false)))"
               k) )
    | _ -> (sprintf "c%d" k, None)
  in
  let a1, p1 = arg 1 and a2, p2 = arg 2 in
  let rec_arg, p3 =
    match ri 4 with
    | 0 -> ("(mk c1 y0)", None)
    | 1 -> ("(mk b0 y1)", None)
    | 2 ->
        ("r", Some "(forall ((j Int)) (or (< j 0) (= (select (fa r) j) false)))")
    | _ -> ("r", Some "(= (fi r) y0)")
  in
  let premises =
    List.filter_opt
      [
        Some
          (match ri 3 with
          | 0 -> "(>= y1 0)"
          | 1 -> "(>= y1 0) (<= y1 0)"
          | _ -> sprintf "(= y1 (+ y0 %d))" (ri 3));
        (if ri 4 = 0 then Some "(< y0 0) (> y0 5)" else None);
        Some "(forall ((j Int)) (or (< j 0) (= (select b0 j) false)))";
        p1;
        p2;
        p3;
      ]
  in
  let decls =
    "(y0 Int) (y1 Int) (b0 (Array Int Bool)) (c1 (Array Int Bool)) (c2 (Array \
     Int Bool)) (r R)"
  in
  let step =
    if ri 2 = 0 then "(P x0 (+ x1 1) a1 a2 q)" else "(P x0 (+ x1 1) a2 a1 q)"
  in
  String.concat ~sep:"\n"
    [
      "(set-logic HORN)";
      "(declare-datatypes ((R 0)) (((mk (fa (Array Int Bool)) (fi Int)))))";
      "(declare-fun P (Int Int (Array Int Bool) (Array Int Bool) R) Bool)";
      sprintf "(assert (forall (%s) (=> (and %s) (P y0 y1 %s %s %s))))" decls
        (String.concat ~sep:" " premises)
        a1 a2 rec_arg;
      sprintf
        "(assert (forall ((x0 Int) (x1 Int) (a1 (Array Int Bool)) (a2 (Array \
         Int Bool)) (q R)) (=> (and (P x0 x1 a1 a2 q) (< x1 10)) %s)))"
        step;
      "(assert (forall ((x0 Int) (x1 Int) (a1 (Array Int Bool)) (a2 (Array Int \
       Bool)) (q R)) (=> (and (P x0 x1 a1 a2 q) (> x1 30)) false)))";
      "(check-sat)";
    ]

let () =
  let st = Random.State.make [| 20261023 |] in
  let fewer = ref 0 and acted = ref 0 and total = ref 0 in
  for k = 1 to 60 do
    let text = gen_problem st in
    match parse text with
    | exception exn -> printf "skip (parse): %s\n" (Exn.to_string exn)
    | pcsp ->
        incr total;
        List.iter [ false; true ] ~f:(fun syntactic_first ->
            let off = share ~unseen_vacuity:false ~syntactic_first pcsp in
            let q_off = !questions in
            let on = share ~unseen_vacuity:true ~syntactic_first pcsp in
            let q_on = !questions in
            if q_on < q_off then incr fewer;
            if not (String.is_suffix off ~suffix:"ADDED 0") then incr acted;
            if not (String.equal off on) then
              printf
                "DIFF on problem %d (syntactic_first %b):\n\
                 %s\n\
                 --- off:\n\
                 %s\n\
                 --- on:\n\
                 %s\n"
                k syntactic_first text off on;
            check "exact on a random problem" (String.equal off on))
  done;
  printf
    "pass: %d problems, an argument dropped in %d runs, fewer questions in %d\n"
    !total !acted !fewer;
  check "the pass acts on some random problems" (!acted > 5);
  check "the rewrite saves questions on some random problems" (!fewer > 10);
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
