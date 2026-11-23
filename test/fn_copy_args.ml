(* Does the preprocessing reduction [drop_fn_copy_args]
 * ([DimReducer.fn_copy_erasure]) drop exactly the arguments of a functional
 * predicate it may?
 *
 * An argument [i] (never the result, the last) may go when at EVERY
 * occurrence, after the clause's own definitions [x = t], it is the same term
 * as one FIXED earlier argument, or the same closed term.  Checked: copies and
 * constants are dropped, through a chain of definitions too; a copy of
 * different arguments at different occurrences, a constant that differs, the
 * result position and a predicate met in a clause's pure part are kept; cyclic
 * definitions terminate.  And the reduction's proof obligation, asked of Z3 on
 * one clause: with [P(a, r) := r = f(a)] and [P'(rest, r) := r = f'(rest)],
 * [f'] being [f] with each dropped position filled by its copy or constant,
 * every reduced clause is equivalent to its original, and a wrong erasure (an
 * argument that is not a copy) is caught by the same test.
 *
 * Build and run with
 *   dune build test/fn_copy_args.exe && ./_build/default/test/fn_copy_args.exe *)

open Core
open Ast
open Ast.LogicOld
module DR = Preprocessing.DimReducer.Make ((val Common.Debug.Config.disable))

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let vi n = Term.mk_var (Ident.Tvar n) T_int.SInt
let ci n = T_int.mk_int (Z.of_int n)
let pv = Ident.Pvar "FN_P"
let sorts = [ T_int.SInt; T_int.SInt; T_int.SInt; T_int.SInt ]
let app ts = Atom.mk_pvar_app pv sorts ts
let neq a b = Formula.mk_atom (T_bool.mk_neq a b)
let fnpvs = Set.Poly.singleton pv

let logs () =
  Map.Poly.singleton pv
    ( Array.init 4 ~f:(fun _ -> true),
      List.map sorts ~f:Logic.ExtTerm.of_old_sort )

(* a body occurrence: clause [not P(ts) \/ phi] *)
let body ts phi = (Set.Poly.empty, Set.Poly.singleton (app ts), phi)
let head ts phi = (Set.Poly.singleton (app ts), Set.Poly.empty, phi)

let erased cls =
  match Map.Poly.find (DR.fn_copy_erasure (logs ()) fnpvs cls) pv with
  | None -> []
  | Some is ->
      List.sort ~compare:Int.compare @@ List.map (Set.to_list is) ~f:fst

(* Scope controls also run alone, without solver or corpus work. *)
let scope_controls () =
  let x = Ident.Tvar "fn_scope_x" and y = Ident.Tvar "fn_scope_y" in
  let xi = Term.mk_var x T_int.SInt and yi = Term.mk_var y T_int.SInt in
  let fx = Term.mk_fvar_app x [T_int.SInt] T_int.SInt [vi "fn_scope_u"] in
  let fy = Term.mk_fvar_app y [T_int.SInt] T_int.SInt [vi "fn_scope_u"] in
  let c = body [fx; fy; vi "fn_scope_z"; vi "fn_scope_r"] (neq xi yi) in
  check "scalar equality does not erase independent function argument"
    (not (List.mem (erased [c]) 1 ~equal:Int.equal));
  let bp = Ident.Pvar "FN_scope_bool" in
  let ss = [T_bool.SBool; T_int.SInt] in
  let b = Ident.Pvar "fn_scope_alias" in
  let alias = Term.mk_fsym_app
    (T_bool.Formula (Formula.mk_atom (Atom.mk_pvar_app b [] []))) [] in
  let logs = Map.Poly.singleton bp
    (Array.create ~len:2 true, List.map ss ~f:Logic.ExtTerm.of_old_sort) in
  let cls = [Set.Poly.singleton (Atom.mk_pvar_app bp ss [alias; vi "fn_scope_r"]),
    Set.Poly.empty, Formula.mk_false ()] in
  check "Boolean alias argument is not a closed constant"
    (Map.Poly.is_empty (DR.fn_copy_erasure logs (Set.Poly.singleton bp) cls));
  let cls = [Set.Poly.singleton (Atom.mk_pvar_app bp ss
    [T_bool.of_formula (Formula.mk_true ()); vi "fn_scope_r"]),
    Set.Poly.empty, Formula.mk_false ()] in
  check "literal Boolean constant remains erasable"
    (Map.Poly.mem (DR.fn_copy_erasure logs (Set.Poly.singleton bp) cls) bp)

let () =
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--scope-only") then (
    scope_controls ();
    printf "fn_copy_args scope: %d ok, %d violations\n" !ok !bad;
    exit (if !bad = 0 then 0 else 1))

let ints l = String.concat ~sep:"," (List.map ~f:string_of_int l)
let gt0 x = Formula.mk_atom (T_int.mk_gt x (ci 0))

(* clause one: y = x premise, constant 5 *)
let c1 =
  body
    [ vi "x"; vi "y"; ci 5; vi "r" ]
    (Formula.or_of [ neq (vi "y") (vi "x"); gt0 (vi "r") ])

let c2 = body [ vi "u"; vi "u"; ci 5; vi "s" ] (gt0 (vi "s"))

let () =
  scope_controls ();
  check "copy and constant dropped" Stdlib.(erased [ c1; c2 ] = [ 1; 2 ]);
  check "a head occurrence counts the same way"
    Stdlib.(
      erased [ c1; head [ vi "u"; vi "u"; ci 5; vi "s" ] (gt0 (vi "s")) ]
      = [ 1; 2 ]);
  (* arg 2 equals arg 0 at one occurrence and arg 1 at another: no fixed j *)
  let c3 = body [ vi "a"; vi "c"; vi "a"; vi "r" ] (gt0 (vi "r")) in
  let c4 = body [ vi "a"; vi "c"; vi "c"; vi "r" ] (gt0 (vi "r")) in
  check
    (sprintf "a copy of different arguments is kept (dropped: %s)"
       (ints (erased [ c3; c4 ])))
    Stdlib.(erased [ c3; c4 ] = []);
  let c5 = body [ vi "u"; vi "u"; ci 6; vi "s" ] (gt0 (vi "s")) in
  check "a constant that differs is kept" Stdlib.(erased [ c1; c5 ] = [ 1 ]);
  let c6 = body [ vi "x"; vi "x"; vi "x"; vi "x" ] (gt0 (vi "x")) in
  check "the result is never dropped" Stdlib.(erased [ c6 ] = [ 1; 2 ]);
  let c7 =
    ( Set.Poly.empty,
      Set.Poly.empty,
      Formula.mk_atom (app [ vi "x"; vi "x"; ci 5; vi "r" ]) )
  in
  check "a predicate in a pure part is left alone"
    Stdlib.(erased [ c1; c2; c7 ] = []);
  (* y = z, z = x: y is x through the chain *)
  let c8 =
    body
      [ vi "x"; vi "y"; ci 5; vi "r" ]
      (Formula.or_of
         [ neq (vi "y") (vi "z"); neq (vi "z") (vi "x"); gt0 (vi "r") ])
  in
  check "a chain of definitions is followed"
    Stdlib.(erased [ c8; c2 ] = [ 1; 2 ]);
  let c9 =
    body
      [ vi "x"; vi "y"; ci 5; vi "r" ]
      (Formula.or_of
         [ neq (vi "y") (vi "x"); neq (vi "x") (vi "y"); gt0 (vi "r") ])
  in
  check "cyclic definitions terminate" Stdlib.(erased [ c9; c2 ] = [ 1; 2 ]);
  check "nothing to drop gives no entry"
    (Map.Poly.is_empty
       (DR.fn_copy_erasure (logs ()) fnpvs
          [ body [ vi "a"; vi "b"; vi "c"; vi "r" ] (gt0 (vi "r")) ]));
  (* the argument record marks the erased positions *)
  let lg = logs () in
  DR.update_param_logs_with_erasure lg (DR.fn_copy_erasure lg fnpvs [ c1; c2 ]);
  let arr, _ = Map.Poly.find_exn lg pv in
  check "the record marks positions 1 and 2 erased"
    Stdlib.(Array.to_list arr = [ true; false; false; true ]);
  (* the proof obligation on clauses one and two: P(a0,a1,a2,r) := r = a0 +
     2 a1 + 3 a2, P'(a0, r) := r = f(a0, a0, 5) *)
  let f a0 a1 a2 =
    T_int.mk_add a0
      (T_int.mk_add (T_int.mk_mul (ci 2) a1) (T_int.mk_mul (ci 3) a2))
  in
  let inst full (ps, ns, phi) =
    let def = function
      | Atom.App (Predicate.Var (_, _), ts, _) -> (
          match ts with
          | [ a0; a1; a2; r ] -> Formula.eq r (full a0 a1 a2)
          | [ a0; r ] -> Formula.eq r (f a0 a0 (ci 5))
          | _ -> assert false)
      | _ -> assert false
    in
    Formula.or_of
      (phi
      :: (List.map (Set.to_list ps) ~f:def
         @ List.map (Set.to_list ns) ~f:(fun a -> Formula.mk_neg (def a))))
  in
  let reduce e (ps, ns, phi) =
    (DR.erase_atoms e ps, DR.erase_atoms e ns, phi)
  in
  let valid phi = Z3Smt.Z3interface.is_valid ~id:None Map.Poly.empty phi in
  let e = DR.fn_copy_erasure (logs ()) fnpvs [ c1; c2 ] in
  List.iteri [ c1; c2 ] ~f:(fun k c ->
      check
        (sprintf "clause %d: reduced <=> original under f and f'" (k + 1))
        (valid (Formula.mk_iff (inst f c) (inst f (reduce e c)))));
  (* a wrong erasure: position 1 of c3 is not a copy of 0 *)
  let wrong = Map.Poly.singleton pv (Set.Poly.of_list [ (1, 1); (2, 2) ]) in
  let c3' = body [ vi "a"; vi "b"; ci 5; vi "r" ] (gt0 (vi "r")) in
  check "a wrong erasure fails the same test"
    (not (valid (Formula.mk_iff (inst f c3') (inst f (reduce wrong c3')))));
  printf "%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
