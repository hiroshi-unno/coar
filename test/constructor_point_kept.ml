(* Does the constructor-point rule of the existential closing computed keeping
 * each condition's answer ([PCSP.Parser.constructor_point_rule_kept]) give the
 * conditions the rescan gives ([constructor_point_rule_rescan]), printed
 * alike, with the substitution refused in the same cases?  On random
 * condition lists over a pair datatype, a nested one-constructor datatype, a
 * two-constructor datatype and integers -- constructor equations either way
 * round, equations between variables, selector equations, inequalities, and
 * conditions under a binder named like a variable a replacement reads -- with
 * random bound variables; then [close_existential ~constructor_points:true]
 * with the switch [close_existential_kept_cpoints] off and on, from the same
 * fresh-name counter (same result, same counter after).  The run reports how
 * many lists had a point removed and how many hit a refused substitution, so
 * that neither side of the comparison is vacuous.  A mutant that keeps an
 * unchanged condition without its scope check must be told apart.
 *
 * With FILE arguments, each is read as the solver reads it and then as the
 * upper-bound definition probe reads it, once with the switch off and once
 * on, from the same fresh-name counter: the targets' upper bounds, the first
 * candidates, the candidate count and the counter after must agree, and the two readings'
 * times are printed ("CPK <off s> <on s> <same|DIFFERENT> <file>").
 *   dune build test/constructor_point_kept.exe && ./_build/default/test/constructor_point_kept.exe [FILE...] *)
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

let mk_single name cons sels =
  let dt = Datatype.make name [ Datatype.mk_dt name [] ] Datatype.FDt in
  Datatype.add_cons dt
    (Datatype.mk_cons cons
       ~sels:(List.map sels ~f:(fun (s, srt) -> Datatype.mk_sel s srt)))

let pair_dt = mk_single "CPKP" "cpkp" [ ("cpkp.0", T_int.SInt); ("cpkp.1", T_int.SInt) ]
let pair_sort = T_dt.SDT pair_dt
let nest_dt = mk_single "CPKN" "cpkn" [ ("cpkn.0", pair_sort); ("cpkn.1", T_int.SInt) ]
let nest_sort = T_dt.SDT nest_dt

let res_dt =
  let dt = Datatype.make "CPKR" [ Datatype.mk_dt "CPKR" [] ] Datatype.FDt in
  let okc = Datatype.mk_cons "CPKOk" ~sels:[ Datatype.mk_sel "CPKOk.0" pair_sort ] in
  let errc = Datatype.mk_cons "CPKErr" ~sels:[ Datatype.mk_sel "CPKErr.0" T_int.SInt ] in
  Datatype.add_cons (Datatype.add_cons dt okc) errc

let res_sort = T_dt.SDT res_dt

exception Refused

let subst sub phi =
  if Evaluator.scalar_substitution_is_safe sub phi then Formula.subst sub phi
  else raise Refused

let printed = function
  | `Conds l -> String.concat ~sep:" ; " (List.map l ~f:Formula.str_of)
  | `Refused -> "<refused>"

let run f = try `Conds (f ()) with Refused -> `Refused

let random_part () =
  let rng = Random.State.make [| 24; 10 |] in
  let vars sort pre n =
    List.init n ~f:(fun i -> (Ident.Tvar (sprintf "%s%d" pre i), sort))
  in
  let ints = vars T_int.SInt "ci" 5 in
  let pairs = vars pair_sort "cp" 3 in
  let nests = vars nest_sort "cn" 2 in
  let ress = vars res_sort "cr" 2 in
  let pick l = List.nth_exn l (Random.State.int rng (List.length l)) in
  let var (x, s) = Term.mk_var x s in
  let rec it d =
    match Random.State.int rng (if d > 0 then 5 else 3) with
    | 0 -> T_int.mk_int (Z.of_int (Random.State.int rng 3))
    | 1 | 2 -> var (pick ints)
    | 3 -> T_dt.mk_sel pair_dt "cpkp.0" (pt (d - 1))
    | _ -> T_int.mk_add (it (d - 1)) (it (d - 1))
  and pt d =
    match Random.State.int rng (if d > 0 then 4 else 2) with
    | 0 | 1 -> var (pick pairs)
    | 2 -> T_dt.mk_cons pair_dt "cpkp" [ it (d - 1); it (d - 1) ]
    | _ -> T_dt.mk_sel nest_dt "cpkn.0" (nt (d - 1))
  and nt d =
    match Random.State.int rng (if d > 0 then 3 else 1) with
    | 0 -> var (pick nests)
    | _ -> T_dt.mk_cons nest_dt "cpkn" [ pt (d - 1); it (d - 1) ]
  and rt d =
    match Random.State.int rng (if d > 0 then 3 else 1) with
    | 0 -> var (pick ress)
    | 1 -> T_dt.mk_cons res_dt "CPKOk" [ pt (d - 1) ]
    | _ -> T_dt.mk_cons res_dt "CPKErr" [ it (d - 1) ]
  in
  let eq a b = if Random.State.bool rng then Formula.eq a b else Formula.eq b a in
  let atom () =
    match Random.State.int rng 10 with
    | 0 | 1 -> eq (var (pick pairs)) (pt 2)
    | 2 | 3 -> eq (var (pick nests)) (nt 3)
    | 4 -> eq (var (pick ress)) (rt 3)
    | 5 -> eq (var (pick ints)) (it 2)
    | 6 -> Formula.mk_atom (T_int.mk_geq (it 1) (it 1))
    | 7 -> eq (pt 2) (pt 2)
    | 8 ->
        (* a binder named like a variable a replacement may read *)
        let x = pick (pairs @ nests) in
        Formula.mk_exists [ x ] (eq (var x) (if Stdlib.( = ) (snd x) pair_sort then pt 1 else nt 2))
    | _ -> Formula.mk_neg (eq (it 1) (it 1))
  in
  let removed = ref 0 and refused = ref 0 and differ_mutant = ref 0 in
  let n = 3000 in
  for k = 1 to n do
    let conds = List.init (1 + Random.State.int rng 7) ~f:(fun _ -> atom ()) in
    let bound =
      List.filter (ints @ pairs @ nests @ ress) ~f:(fun _ -> Random.State.int rng 3 = 0)
    in
    let old_ = run (fun () -> PCSP.Parser.constructor_point_rule_rescan ~bound ~subst conds) in
    let new_ = run (fun () -> PCSP.Parser.constructor_point_rule_kept ~bound ~subst conds) in
    let mut =
      run (fun () ->
          PCSP.Parser.constructor_point_rule_kept ~unchecked_unchanged:true ~bound ~subst conds)
    in
    check
      (sprintf "random %d: kept = rescan\n  in: %s\n  rescan: %s\n  kept: %s" k
         (printed (`Conds conds)) (printed old_) (printed new_))
      (String.equal (printed old_) (printed new_));
    (match old_ with
    | `Refused -> incr refused
    | `Conds l -> if not (String.equal (printed (`Conds l)) (printed (`Conds conds))) then incr removed);
    if not (String.equal (printed old_) (printed mut)) then incr differ_mutant
  done;
  printf "random: %d lists, %d with a point removed, %d refused, mutant differs on %d\n%!" n
    !removed !refused !differ_mutant;
  check "random: some list has a point removed" (!removed > 0);
  check "random: some list has a refused substitution" (!refused > 0);
  check "random: the unchecked-scope mutant is told apart" (!differ_mutant > 0);
  (* end to end: close_existential with the switch off and on *)
  let rng2 = Random.State.make [| 7 |] in
  ignore rng2;
  for k = 1 to 1000 do
    let conds = List.init (1 + Random.State.int rng 6) ~f:(fun _ -> atom ()) in
    let bound =
      List.filter (ints @ pairs @ nests @ ress) ~f:(fun _ -> Random.State.int rng 3 = 0)
    in
    let close flag =
      let saved = !PCSP.Parser.close_existential_kept_cpoints in
      PCSP.Parser.close_existential_kept_cpoints := flag;
      Atomic.set Ident.tvar_count 1_000_000;
      Exn.protect
        ~finally:(fun () -> PCSP.Parser.close_existential_kept_cpoints := saved)
        ~f:(fun () ->
          let r =
            PCSP.Parser.close_existential ~constructor_points:true ~split_secs:(ref 0.)
              ~elim_secs:(ref 0.) ~simplify_secs:(ref 0.) bound conds
          in
          (Formula.str_of r, Atomic.get Ident.tvar_count))
    in
    let (a, ca) = close false and (b, cb) = close true in
    check (sprintf "close %d: switch off = on\n  off: %s\n  on:  %s" k a b)
      (String.equal a b && ca = cb)
  done

(* Constructor injectivity reduces this example to [not b = b], false
   for each Boolean value. The alias inside [not b()] is a scalar dependency,
   even though ordinary term-variable collection cannot see it. *)
let scope_part () =
  let b = Ident.Tvar "constructor_scope_b" in
  let bv = Term.mk_var b T_bool.SBool in
  let alias = Formula.mk_atom (Atom.mk_pvar_app (Ident.tvar_to_pvar b) [] []) in
  let not_alias = Term.mk_fsym_app (T_bool.Formula (Formula.mk_neg alias)) [] in
  let dt = mk_single "CPKBoolBox" "CPKBoolBoxK" [ ("CPKBoolBoxValue", T_bool.SBool) ] in
  let box value = T_dt.mk_cons dt "CPKBoolBoxK" [ value ] in
  let lhs = box not_alias and rhs = box bv in
  let equation = Formula.eq lhs rhs in
  let bounds = [ (b, T_bool.SBool) ] in
  let original = Formula.mk_exists bounds equation in
  check "Boolean constructor: independent finite oracle is false"
    (List.for_all [ false; true ] ~f:(fun value -> not (Bool.equal (not value) value)));
  List.iter
    [ ("rescan", PCSP.Parser.constructor_point_rule_rescan);
      ("kept", fun ~bound ~subst conds ->
          PCSP.Parser.constructor_point_rule_kept ~bound ~subst conds) ]
    ~f:(fun (name, rule) ->
      check ("Boolean constructor: " ^ name ^ " preserves self-dependent condition")
        (Poly.equal (rule ~bound:bounds ~subst [ equation ]) [ equation ]));
  check "Boolean constructor: problem elimination preserves original"
    (Poly.equal (PCSP.Problem.elim_constructor_points original) original);
  check "Boolean constructor: problem solver rejects dependent lhs"
    (Option.is_none (PCSP.Problem.solve_constructor_point b lhs rhs));
  check "Boolean constructor: evaluator solver rejects dependent lhs"
    (Option.is_none (Evaluator.solve_constructor_point b lhs rhs));
  check "Boolean constructor: literal helper rejects dependent lhs"
    (Option.is_none (Evaluator.cons_point_of_literal Formula.Exists bounds equation));
  check "Boolean constructor: problem base case rejects dependent lhs"
    (Option.is_none (PCSP.Problem.solve_constructor_point b not_alias bv));
  check "Boolean constructor: evaluator base case rejects dependent lhs"
    (Option.is_none (Evaluator.solve_constructor_point b not_alias bv));
  let direct = Formula.eq bv not_alias in
  let valid phi =
    match Z3Smt.Z3interface.check_valid ~timeout:(Some 1000) ~fresh_solver:true
            ~id:None (get_fenv ()) phi with
    | `Valid -> true
    | _ -> false
  in
  let is_false phi = valid (Formula.mk_neg phi) in
  check "Boolean constructor: native original closed formula is false"
    (is_false original);
  check "Boolean constructor: old empty-conditions mutant is true"
    (valid (Formula.mk_exists bounds (Formula.and_of [])));
  List.iter [ false; true ] ~f:(fun kept ->
      let saved = !PCSP.Parser.close_existential_kept_cpoints in
      let closed = Exn.protect
          ~finally:(fun () -> PCSP.Parser.close_existential_kept_cpoints := saved)
          ~f:(fun () ->
            PCSP.Parser.close_existential_kept_cpoints := kept;
            PCSP.Parser.close_existential ~constructor_points:true
              ~split_secs:(ref 0.) ~elim_secs:(ref 0.) ~simplify_secs:(ref 0.)
              bounds [ equation ]) in
      check (sprintf "Boolean constructor: native whole closing preserves false (kept=%b)" kept)
        (is_false closed));
  check "Boolean direct point: original closed formula is false"
    (is_false (Formula.mk_exists bounds direct));
  List.iter [ false; true ] ~f:(fun constructor_points ->
      let closed = PCSP.Parser.close_existential ~constructor_points
          ~split_secs:(ref 0.) ~elim_secs:(ref 0.) ~simplify_secs:(ref 0.)
          bounds [ direct ] in
      check (sprintf "Boolean direct point: whole closing preserves false (constructors=%b)"
               constructor_points) (is_false closed));
  let independent = box (T_bool.mk_true ()) in
  check "Boolean constructor: ordinary problem point remains admitted"
    (Option.is_some (PCSP.Problem.solve_constructor_point b independent rhs));
  check "Boolean constructor: ordinary evaluator point remains admitted"
    (Option.is_some (Evaluator.solve_constructor_point b independent rhs))

let file_part files =
  List.iter files ~f:(fun file ->
      (try
         ignore
           (PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true ~skolem_pred:true file)
       with exn_ when not (Common.Timer.is_async exn_) ->
         printf "FIRST err %s\n%!" (String.prefix (Exn.to_string exn_) 200));
      let read flag =
        let saved = !PCSP.Parser.close_existential_kept_cpoints in
        PCSP.Parser.close_existential_kept_cpoints := flag;
        Atomic.set Ident.tvar_count 50_000_000;
        let count = ref 0 and defined = ref [] and ubs = ref [] in
        let t = Common.Clock.now_s () in
        let outcome =
          Exn.protect
            ~finally:(fun () -> PCSP.Parser.close_existential_kept_cpoints := saved)
            ~f:(fun () ->
              try
                ignore
                  (PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
                     ~skolem_pred:true
                     ~define_upper_bound:(0, fun _ -> false)
                     ~upper_bound_defined:defined ~upper_bound_count:count
                     ~upper_bounds:ubs file);
                "ok"
              with exn_ when not (Common.Timer.is_async exn_) ->
                "err " ^ String.prefix (Exn.to_string exn_) 200)
        in
        let shown l =
          List.map l ~f:(fun (x, (params, body)) ->
              sprintf "%s(%s) := %s" (Ident.name_of_tvar x)
                (String.concat ~sep:","
                   (List.map params ~f:(fun (y, _) -> Ident.name_of_tvar y)))
                (Formula.str_of body))
        in
        ( Common.Clock.now_s () -. t,
          (outcome, shown !ubs, shown !defined, !count, Atomic.get Ident.tvar_count) )
      in
      let t_off, off = read false in
      let t_on, on = read true in
      let (_, bounds, _, count, _) = on in
      let same = Stdlib.( = ) off on in
      check (sprintf "file %s: switch off = on" file) same;
      printf "CPK %.2f %.2f %s %d upper bounds %d candidates %s\n%!" t_off t_on
        (if same then "same" else "DIFFERENT") (List.length bounds) count file)

let () =
  let files = List.tl_exn (Array.to_list (Sys.get_argv ())) in
  if List.equal String.equal files [ "--scope-only" ] then scope_part ()
  else if List.is_empty files then (scope_part (); random_part ())
  else file_part files;
  printf "constructor_point_kept: %d ok, %d failed\n%!" !ok !bad;
  if !bad > 0 then exit 1
