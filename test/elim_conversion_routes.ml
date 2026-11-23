(* Are three exact speedups of the predicate elimination exact?
 *
 * (a) [Qelim.elim_free_univ_vars_old] simplifies the result of its
 *     eliminations in the first-order representation and returns it, where
 *     it used to convert the simplified formula to the higher-order one and
 *     back ([Qelim.simplify_on_old_side]).  With [Qelim.route_check] on,
 *     every call runs both routes from the same fresh-name counters and
 *     counts the calls whose environments, formulas, exceptions or counters
 *     afterwards differ.  Checked on random clauses (Boolean and integer
 *     variables, equalities that eliminate, disequalities with constants,
 *     quantifiers, lets) and on every call the default preprocessing makes on
 *     the input files given (default: four small CHC inputs, two of them over
 *     datatypes).  Pass: calls made, and none differing.
 * (b) the totality memo's key comparison with its physical shortcut
 *     ([Z3interface.total_context_key_equal_given_self]) equals the plain
 *     comparison on physically equal, structurally equal and different keys,
 *     and [has_total_defining_context] answers as the uncached certificate,
 *     asked twice in a row (the second time through the shortcut).
 * (d) mutation: the first-order route without its simplification is caught.
 * (f) [Formula.subst_preds] gives the same formula and the same fresh-name
 *     draws with the scope test's free-name memo on and off.
 * (e) [LogicOld.update_dtenv] keeps the environment physically exactly when
 *     everything it is given is already there, and its bindings are always
 *     the merge's.
 * (c) [Z3interface.shared_native_context_is_first_order], remembered for the
 *     last environment by physical identity, answers as the uncached test
 *     over an alternating sequence of environments.
 *
 * Run from the repository root:
 *   ./_build/default/test/elim_conversion_routes.exe [FILE.smt2 ...] *)
open Core
open Common.Ext
open Ast
open Ast.LogicOld
module ZS = Z3Smt.Z3interface

let checks = ref 0
let failures = ref 0

let check name b =
  incr checks;
  if not b then (
    incr failures;
    printf "FAIL %s\n%!" name)

(* (a) random clauses *)
let rnd = Random.State.make [| 20261021 |]
let pick n = Random.State.int rnd n
let ivar i = Ident.Tvar (sprintf "i%d" i)
let bvar i = Ident.Tvar (sprintf "b%d" i)
let it i = Term.mk_var (ivar i) T_int.SInt
let lit_int n = T_int.mk_int (Z.of_int n)

let rec lit depth =
  match pick (if depth > 0 then 12 else 9) with
  | 0 -> Formula.of_bool_var (bvar (pick 3))
  | 1 -> Formula.mk_neg (Formula.of_bool_var (bvar (pick 3)))
  | 2 -> Formula.eq (it (pick 5)) (it (pick 5))
  | 3 -> Formula.neq (it (pick 5)) (it (pick 5))
  | 4 -> Formula.neq (it (pick 5)) (lit_int (pick 4))
  | 5 ->
      Formula.neq (it (pick 5)) (T_int.mk_add (it (pick 5)) (lit_int (pick 3)))
  | 6 ->
      Formula.mk_atom
        (T_int.mk_leq (it (pick 5)) (T_int.mk_add (it (pick 5)) (lit_int 1)))
  | 7 -> Formula.mk_atom (T_int.mk_lt (it (pick 5)) (lit_int (pick 4)))
  | 8 -> Formula.eq (it (pick 5)) (lit_int (pick 3))
  | 9 -> Formula.mk_and (lit (depth - 1)) (lit (depth - 1))
  | 10 ->
      let x = Ident.Tvar (sprintf "q%d" (pick 3)) in
      Formula.mk_forall
        [ (x, T_int.SInt) ]
        (Formula.mk_or
           (Formula.mk_atom (T_int.mk_lt (Term.mk_var x T_int.SInt) (it (pick 5))))
           (lit (depth - 1)))
  | _ ->
      let x = Ident.Tvar (sprintf "l%d" (pick 2)) in
      Formula.mk_let_formula x T_int.SInt
        (T_int.mk_add (it (pick 5)) (lit_int 1))
        (Formula.mk_or
           (Formula.mk_atom
              (T_int.mk_leq (Term.mk_var x T_int.SInt) (it (pick 5))))
           (lit (depth - 1)))

let random_part () =
  Atomic.set Qelim.route_check true;
  let c0 = Atomic.get Qelim.route_checked
  and m0 = Atomic.get Qelim.route_mismatched in
  for _ = 1 to 3000 do
    let phi = Formula.or_of (List.init (1 + pick 6) ~f:(fun _ -> lit 2)) in
    let senv =
      Map.Poly.of_alist_exn
        (Set.to_list (Formula.term_sort_env_of phi)
        |> List.dedup_and_sort ~compare:(fun (a, _) (b, _) ->
               Ident.tvar_compare a b))
    in
    let bounds =
      if pick 3 = 0 then
        Map.Poly.singleton (ivar 0) Logic.IntTerm.SInt
      else Map.Poly.empty
    in
    try
      ignore
        (Qelim.elim_free_univ_vars_old bounds Map.Poly.empty
           (Logic.of_old_sort_env_map senv, phi))
    with e when not (Common.Timer.is_async e) -> ()
  done;
  Atomic.set Qelim.route_check false;
  let c = Atomic.get Qelim.route_checked - c0
  and m = Atomic.get Qelim.route_mismatched - m0 in
  printf "(a) random: %d calls (%d drawing names), %d differing\n%!" c
    (Atomic.get Qelim.route_drew) m;
  check "(a) random calls made" (c > 0);
  check "(a) random routes agree" (m = 0)

let config () =
  match
    Preprocessing.Preprocessor.Config.load_ext_file
      (Common.Util.ExtFile.Filename "./config/pcsat/preprocessor/enable.json")
  with
  | Ok (Common.Util.ExtFile.Instance c) -> c
  | Ok _ -> failwith "config not loaded"
  | Error e -> failwith (Error.to_string_hum e)

(* every 30 s, the counts so far (a long preprocessing killed at its cap
   still leaves its tally) *)
let progress =
  lazy
    (ignore
       (Caml_threads.Thread.create
          (fun () ->
            while true do
              Caml_threads.Thread.delay 30.;
              eprintf "[progress] %d calls (%d drawing names), %d differing\n%!"
                (Atomic.get Qelim.route_checked)
                (Atomic.get Qelim.route_drew)
                (Atomic.get Qelim.route_mismatched)
            done)
          ()))

let file_part file =
  Lazy.force progress;
  (* [ROUTES_NO_CHECK=1]: the preprocessing alone, on the route
     [ROUTES_OLD_SIDE] (0 or 1) selects; for telling the instrument's effects
     from the routes' *)
  let no_check = Option.is_some (Sys.getenv "ROUTES_NO_CHECK") in
  Option.iter (Sys.getenv "ROUTES_OLD_SIDE") ~f:(fun v ->
      Atomic.set Qelim.simplify_on_old_side (String.equal v "1"));
  Atomic.set Qelim.route_check (not no_check);
  let c0 = Atomic.get Qelim.route_checked
  and d0 = Atomic.get Qelim.route_drew
  and m0 = Atomic.get Qelim.route_mismatched in
  let t0 = Core_unix.gettimeofday () in
  (try
     let pcsp =
       PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file
     in
     let (module P) = Preprocessing.Preprocessor.make (config ()) in
     ignore (P.preprocess ~normalize_params:true pcsp)
   with e when not (Common.Timer.is_async e) ->
     printf "  (%s raised %s)\n%s\n" file (Exn.to_string e) (Printexc.get_backtrace ()));
  Atomic.set Qelim.route_check false;
  let c = Atomic.get Qelim.route_checked - c0
  and m = Atomic.get Qelim.route_mismatched - m0 in
  printf "(a) %s: %d calls (%d drawing names), %d differing, %.1f s\n%!" file c
    (Atomic.get Qelim.route_drew - d0) m
    (Core_unix.gettimeofday () -. t0);
  check (sprintf "(a) %s: routes agree" file) (m = 0);
  c

(* (b) and (c) *)
let fenv_of_files () =
  (* a defining environment and datatypes as the reader leaves them *)
  ignore
    (PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
       "benchmarks/CHC/simple/known_function_unfolded_valid_sat.smt2");
  get_fenv ()

let memo_part () =
  let name = Ident.Tvar "routes_f" in
  let entry body = ([], T_bool.SBool, body, true, Formula.mk_true ()) in
  let f1 = Map.Poly.singleton name (entry (T_bool.mk_true ())) in
  let f1' = Map.Poly.singleton name (entry (T_bool.mk_true ())) in
  let call = Term.mk_fvar_app name [] T_bool.SBool [] in
  let f2 =
    Map.Poly.singleton name
      (entry (T_bool.of_formula (Formula.negate (Formula.of_bool_term call))))
  in
  let f3 = fenv_of_files () in
  let dt = get_dtenv () and meas = get_declared_measures () in
  let keys = [ (f1, meas, dt); (f1', meas, dt); (f2, meas, dt); (f3, meas, dt) ] in
  List.iter keys ~f:(fun k' ->
      let self_equal = ZS.total_context_key_equal k' k' in
      List.iter keys ~f:(fun k ->
          check "(b) key comparison"
            (Bool.equal
               (ZS.total_context_key_equal_given_self ~self_equal k k')
               (ZS.total_context_key_equal k k'))));
  List.iter [ f1; f2; f3; f1'; f2; f1; f3 ] ~f:(fun f ->
      let u = ZS.has_total_defining_context_uncached ~id:None f in
      check "(b) memo first" (Bool.equal (ZS.has_total_defining_context ~id:None f) u);
      check "(b) memo repeated"
        (Bool.equal (ZS.has_total_defining_context ~id:None f) u);
      check "(c) first-order memo"
        (Bool.equal
           (ZS.shared_native_context_is_first_order f)
           (ZS.shared_native_context_is_first_order_uncached f)));
  (* a lookup with a structurally equal, physically different key answers as
     the entry and leaves the entry holding the caller's key *)
  Atomic.set ZS.total_context_memo [];
  let a1 = ZS.has_total_defining_context ~id:None f1 in
  let a1' = ZS.has_total_defining_context ~id:None f1' in
  check "(b) equal key, same answer" (Bool.equal a1 a1');
  check "(b) entry refreshed to the caller's key"
    (match Atomic.get ZS.total_context_memo with
     | [ ((_, (f, _, _)), _, _) ] -> phys_equal f f1'
     | _ -> false);
  printf "(b, c) memo checks done\n%!"

(* [ROUTES_KEY_PROBE=FILE]: after reading FILE, whether the totality memo's
   key compares equal to itself, and two uncached certificates' times; a
   diagnostic, then exit *)
let () =
  match Sys.getenv "ROUTES_KEY_PROBE" with
  | None -> ()
  | Some file ->
      ignore (PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file);
      let k = (get_fenv (), get_declared_measures (), get_dtenv ()) in
      let f, m, d = k in
      let eq name a b =
        printf "%s self-equal: %s\n%!" name
          (try Bool.to_string (Poly.equal a b) with e -> "raised " ^ Exn.to_string e)
      in
      eq "fenv" f f; eq "measures" m m; eq "dtenv" d d;
      printf "key self-equal: %b\n%!" (ZS.total_context_key_equal k k);
      printf "fenv %d, dtenv %d\n%!" (Map.Poly.length f) (Map.Poly.length d);
      for _ = 1 to 2 do
        let t0 = Core_unix.gettimeofday () in
        let r = ZS.has_total_defining_context_uncached ~id:None f in
        let k' = (get_fenv (), get_declared_measures (), get_dtenv ()) in
        printf "uncached %b in %.3f s; fenv/measures/dtenv phys-equal now %b/%b/%b, equal %b\n%!" r
          (Core_unix.gettimeofday () -. t0)
          (phys_equal f (get_fenv ())) (phys_equal m (get_declared_measures ()))
          (phys_equal d (get_dtenv ())) (ZS.total_context_key_equal k k')
      done;
      exit 0

(* (e) [update_dtenv] keeps the environment physically when what it brings
   is already there, and otherwise installs the merge: after each update the
   environment's bindings equal [DTEnv.force_merge] of the one before and
   the update's, and it is physically the one before exactly when every
   incoming entry was present *)
let dtenv_part () =
  ignore
    (PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
       "benchmarks/CHC/ADTs/list_x_append_14.smt2");
  let same_bindings a b =
    Map.Poly.equal (fun x y -> Stdlib.compare x y = 0) a b
  in
  let base = get_dtenv () in
  let entries = Map.Poly.to_alist base in
  let sub = Map.Poly.of_alist_exn (List.take entries (List.length entries / 2)) in
  (* structurally equal copies of every datatype *)
  let copy =
    Map.Poly.map base ~f:(fun dt ->
        Marshal.from_string (Marshal.to_string dt [ Marshal.Closures ]) 0)
  in
  let fresh =
    Map.Poly.singleton "routes_unit_copy" (Datatype.mk_unit_dt ())
  in
  List.iter
    [ ("itself", base, true); ("half", sub, true); ("copies", copy, true);
      ("empty", Map.Poly.empty, true); ("new entry", fresh, false) ]
    ~f:(fun (name, upd, kept) ->
      let before = get_dtenv () in
      let expected =
        try Ok (DTEnv.force_merge before upd)
        with e -> Error (Exn.to_string e)
      in
      let got =
        try
          update_dtenv upd;
          Ok (get_dtenv ())
        with e -> Error (Exn.to_string e)
      in
      match (expected, got) with
      | Ok expected, Ok after ->
          check (sprintf "(e) %s: bindings are the merge's" name)
            (same_bindings after expected);
          check (sprintf "(e) %s: kept physically %b" name kept)
            (Bool.equal (phys_equal before after) kept)
      | Error e1, Error e2 ->
          printf "  (e) %s: both raise (%s)\n" name e1;
          check (sprintf "(e) %s: the same exception" name) (String.equal e1 e2)
      | _ -> check (sprintf "(e) %s: one raised, the other not" name) false);
  set_dtenv base;
  printf "(e) update_dtenv checks done\n%!"

(* (f) [Formula.subst_preds] with the scope test's free-name memo on and off,
   from the same fresh-name counters: random formulas under nested binders
   (quantifiers, lets, Boolean binders spelled like a predicate) and
   replacements whose free variables clash with the binders, so that both
   the renaming branch and the plain one run *)
let subst_preds_part () =
  let counters () = Ident.fresh_stamp () in
  let pv i = Ident.Pvar (sprintf "P%d" i) in
  let bnames = [| "i0"; "i1"; "q0"; "q1" |] in
  let rec fml depth =
    match pick (if depth > 0 then 8 else 3) with
    | 0 -> Formula.mk_atom (Atom.mk_pvar_app (pv (pick 3)) [ T_int.SInt ] [ it (pick 3) ])
    | 1 -> Formula.mk_atom (T_int.mk_leq (it (pick 3)) (Term.mk_var (Ident.Tvar bnames.(pick 4)) T_int.SInt))
    | 2 -> Formula.of_bool_var (Ident.Tvar (sprintf "P%d" (pick 3)))
    | 3 -> Formula.mk_and (fml (depth - 1)) (fml (depth - 1))
    | 4 -> Formula.mk_or (fml (depth - 1)) (fml (depth - 1))
    | 5 ->
        Formula.mk_forall
          [ (Ident.Tvar bnames.(pick 4), T_int.SInt) ]
          (fml (depth - 1))
    | 6 ->
        Formula.mk_exists
          [ (Ident.Tvar bnames.(pick 4), T_int.SInt); (Ident.Tvar (sprintf "P%d" (pick 3)), T_bool.SBool) ]
          (fml (depth - 1))
    | _ ->
        Formula.mk_let_formula (Ident.Tvar bnames.(pick 4)) T_int.SInt
          (T_int.mk_add (it (pick 3)) (lit_int 1)) (fml (depth - 1))
  in
  let n = ref 0 in
  for _ = 1 to 2000 do
    let phi = fml 5 in
    let x = Ident.Tvar "x" in
    let psub =
      Map.Poly.of_alist_exn
        (List.init 3 ~f:(fun i ->
             ( pv i,
               ( [ (x, T_int.SInt) ],
                 if pick 2 = 0 then Formula.mk_true ()
                 else
                   Formula.mk_atom
                     (T_int.mk_leq (Term.mk_var x T_int.SInt)
                        (Term.mk_var (Ident.Tvar bnames.(pick 4)) T_int.SInt)) ) )))
    in
    let run on =
      Atomic.set LogicOld.pred_subst_free_memo_on on;
      let c0 = counters () in
      let r = try Ok (Formula.subst_preds psub phi) with e -> Error (Exn.to_string e) in
      (r, counters () - c0)
    in
    let saved = List.map Qelim.fresh_counters ~f:Atomic.get in
    let a, da = run true in
    let after = List.map Qelim.fresh_counters ~f:Atomic.get in
    List.iter2_exn Qelim.fresh_counters saved ~f:Atomic.set;
    let b, db = run false in
    List.iter2_exn Qelim.fresh_counters after ~f:Atomic.set;
    Atomic.set LogicOld.pred_subst_free_memo_on true;
    if da > 0 then incr n;
    check "(f) subst_preds memo on/off"
      (da = db
      &&
      match (a, b) with
      | Ok p, Ok q -> Stdlib.compare p q = 0
      | Error e1, Error e2 -> String.equal e1 e2
      | _ -> false)
  done;
  printf "(f) subst_preds: 2000 formulas, %d renaming\n%!" !n

let () =
  let files =
    match List.tl_exn (Array.to_list (Sys.get_argv ())) with
    | [] ->
        [
          "benchmarks/CHC/ADTs/list_x_append_14.smt2";
          "benchmarks/CHC/ADTs/list_int_exists_1.smt2";
          "benchmarks/CHC/simple/test13.smt2";
          "benchmarks/CHC/simple/pqr.smt2";
        ]
    | l -> l
  in
  let total =
    List.sum (module Int) files ~f:(fun f ->
        if Sys_unix.file_exists_exn f then file_part f
        else (
          printf "  (skip %s: absent)\n" f;
          0))
  in
  check "(a) file calls made" (total > 0);
  random_part ();
  dtenv_part ();
  subst_preds_part ();
  (* (d) mutation: the first-order route without its simplification *)
  Atomic.set Qelim.old_side_mutant true;
  let m0 = Atomic.get Qelim.route_mismatched in
  Atomic.set Qelim.route_check true;
  for _ = 1 to 300 do
    let phi = Formula.or_of (List.init (1 + pick 6) ~f:(fun _ -> lit 2)) in
    let senv =
      Map.Poly.of_alist_exn
        (Set.to_list (Formula.term_sort_env_of phi)
        |> List.dedup_and_sort ~compare:(fun (a, _) (b, _) ->
               Ident.tvar_compare a b))
    in
    try
      ignore
        (Qelim.elim_free_univ_vars_old Map.Poly.empty Map.Poly.empty
           (Logic.of_old_sort_env_map senv, phi))
    with e when not (Common.Timer.is_async e) -> ()
  done;
  Atomic.set Qelim.route_check false;
  Atomic.set Qelim.old_side_mutant false;
  let caught = Atomic.get Qelim.route_mismatched - m0 in
  printf "(d) mutant: %d of 300 calls differing\n%!" caught;
  check "(d) mutant caught" (caught > 0);
  memo_part ();
  printf "%d checks, %d failures\n" !checks !failures;
  if !failures > 0 then exit 1
