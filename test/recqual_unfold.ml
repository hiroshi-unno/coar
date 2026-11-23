(* Does [Evaluator.unfold_rec_apps], and the truth-table switch built on it
 * ([PCSatCommon.TruthTable.eval_recursive_qualifiers_ground]), keep its
 * contract?  What is held:
 *   - at random ground arguments, a comparison applying a recursive function
 *     ([add2], the length and the sum of an integer list) is rewritten into a
 *     formula applying no defined function, and that formula is [true]
 *     exactly when Z3 finds the original valid (on the cases Z3 decides);
 *   - the length of a list whose elements are free variables of an
 *     uninterpreted sort is computed (the guards read only the spine), and Z3
 *     agrees;
 *   - a nested application, a function applied to the result of another, is
 *     unfolded too;
 *   - nothing is returned where the value needs induction or does not exist:
 *     a guard over a free variable ([add2(c, c)], the length of a free list,
 *     of a list with a free tail), a definition that does not terminate on its
 *     argument ([down] below zero, [spin]), and an evaluation larger than the
 *     fuel ([fib 25]; [fib 10] fits);
 *   - a formula applying no defined function gives nothing;
 *   - the truth table's [eval_pred] gives the same cell with the switch off
 *     and on, on a ground cell and on a parametric one the unfolding decides,
 *     and on a parametric one it cannot (where the old path is taken).
 *
 * Build and run from the repository root with
 *   dune build test/recqual_unfold.exe && ./_build/default/test/recqual_unfold.exe *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n%!" name)
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

let fixture =
  {|(set-logic HORN)
(declare-sort X 0)
(declare-datatypes ((IL 0)) (((inil) (icons (ihd Int) (itl IL)))))
(declare-datatypes ((XL 0)) (((xnil) (xcons (xhd X) (xtl XL)))))
(define-fun-rec add2 ((x Int) (k Int)) Int (ite (<= k 0) x (+ (add2 x (- k 1)) 2)))
(define-fun-rec ilen ((l IL)) Int (ite ((_ is inil) l) 0 (+ 1 (ilen (itl l)))))
(define-fun-rec isum ((l IL)) Int (ite ((_ is inil) l) 0 (+ (ihd l) (isum (itl l)))))
(define-fun-rec xlen ((l XL)) Int (ite ((_ is xnil) l) 0 (+ 1 (xlen (xtl l)))))
(define-fun-rec down ((n Int)) Int (ite (= n 0) 0 (+ 1 (down (- n 1)))))
(define-fun-rec spin ((n Int)) Int (+ 1 (spin n)))
(define-fun-rec fib ((n Int)) Int (ite (<= n 1) n (+ (fib (- n 1)) (fib (- n 2)))))
(declare-fun inv (Int) Bool)
(assert (forall ((x Int)) (=> (= x 0) (inv x))))
(assert (forall ((x Int)) (=> (inv x) (inv (+ x 1)))))
(check-sat)
|}

let parse_fixture () =
  let file = Filename_unix.temp_file "recqual_unfold" ".smt2" in
  Out_channel.write_all file ~data:fixture;
  Exn.protect
    ~f:(fun () ->
      ignore
        (PCSP.Parser.from_smt2_file
           ~print:(fun _ -> ())
           ~inline:true ~skolem_pred:true file
          : PCSP.Problem.t))
    ~finally:(fun () -> Sys_unix.remove file)

let tvar s = Ident.Tvar s

let app name args =
  let params, sret, _, _, _ = Map.Poly.find_exn (get_fenv ()) (tvar name) in
  Term.mk_fsym_app (FVar (tvar name, List.map params ~f:snd, sret)) args

let param_dt name =
  let params, _, _, _, _ = Map.Poly.find_exn (get_fenv ()) (tvar name) in
  match params with
  | [ (_, T_dt.SDT dt) ] -> dt
  | _ -> failwith ("no datatype parameter: " ^ name)

let int n = T_int.mk_int (Z.of_int n)

(* the functions a question applies, so that Z3 is never handed [spin],
   whose equation no model satisfies *)
let fenv_of names =
  Map.Poly.filter_keys (get_fenv ()) ~f:(fun x ->
      List.mem names (Ident.name_of_tvar x) ~equal:String.equal)

let z3_valid names phi =
  match
    Z3Smt.Z3interface.check_valid ~timeout:(Some 10000) ~id:None
      (fenv_of names) phi
  with
  | `Valid -> Some true
  | `Invalid _ -> Some false
  | _ -> None

(* [Some b] when the unfolding gives a closed formula of value [b] *)
let unfolded_value phi =
  match Evaluator.unfold_rec_apps phi with
  | None -> `None
  | Some phi' ->
      if Formula.is_true phi' then `Value true
      else if Formula.is_false phi' then `Value false
      else `Open phi'

let agree ~names phi =
  match (unfolded_value phi, z3_valid names phi) with
  | `Value b, Some b' -> if Bool.equal b b' then `Agree else `Disagree
  | `Value _, None -> `Z3_undecided
  | (`None | `Open _), _ -> `Not_unfolded

let random_ground_tests () =
  let rng = Random.State.make [| 20261007 |] in
  let ri lo hi = lo + Random.State.int rng (hi - lo + 1) in
  let il_dt = param_dt "ilen" in
  let rec ilist = function
    | [] -> T_dt.mk_cons il_dt "inil" []
    | v :: vs -> T_dt.mk_cons il_dt "icons" [ int v; ilist vs ]
  in
  let tally = Hashtbl.Poly.create () in
  let bump k = Hashtbl.update tally k ~f:(fun o -> 1 + Option.value o ~default:0) in
  for _ = 1 to 40 do
    let x = ri (-5) 20 and k = ri (-3) 12 and c = ri (-10) 40 in
    let phi = Formula.mk_atom (T_int.mk_gt (app "add2" [ int x; int k ]) (int c)) in
    bump ("add2", agree ~names:[ "add2" ] phi);
    let vs = List.init (ri 0 7) ~f:(fun _ -> ri (-9) 9) in
    let l = ilist vs in
    let phi = Formula.eq (app "ilen" [ l ]) (int (ri 0 8)) in
    bump ("ilen", agree ~names:[ "ilen" ] phi);
    let phi = Formula.mk_atom (T_int.mk_leq (app "isum" [ l ]) (int (ri (-20) 20))) in
    bump ("isum", agree ~names:[ "isum" ] phi);
    (* nested: the length of a list compared with add2 of its sum *)
    let phi =
      Formula.mk_atom
        (T_int.mk_geq (app "add2" [ app "isum" [ l ]; app "ilen" [ l ] ]) (int (ri (-10) 30)))
    in
    bump ("nested", agree ~names:[ "add2"; "isum"; "ilen" ] phi)
  done;
  List.iter [ "add2"; "ilen"; "isum"; "nested" ] ~f:(fun f ->
      let n k = Option.value (Hashtbl.find tally (f, k)) ~default:0 in
      let a = n `Agree and d = n `Disagree and u = n `Z3_undecided and nu = n `Not_unfolded in
      check
        (sprintf "%s: 40 random ground cases, %d agree with Z3, %d Z3 undecided, %d disagree, %d not unfolded"
           f a u d nu)
        (d = 0 && nu = 0 && a > 0))

let opaque_leaf_tests () =
  let xl_dt = param_dt "xlen" in
  let xsort = Sort.SVar (Ident.Svar "X") in
  let xsort =
    (* the element sort is the uninterpreted [X], read off the constructor *)
    match Datatype.sorts_of_cons_name xl_dt "xcons" with
    | s :: _ -> s
    | [] -> xsort
  in
  let e i = Term.mk_var (tvar (sprintf "e%d" i)) xsort in
  let rec xlist n =
    if n = 0 then T_dt.mk_cons xl_dt "xnil" []
    else T_dt.mk_cons xl_dt "xcons" [ e n; xlist (n - 1) ]
  in
  List.iter [ 0; 1; 3; 6 ] ~f:(fun n ->
      let phi = Formula.eq (app "xlen" [ xlist n ]) (int n) in
      check
        (sprintf "xlen of %d opaque elements unfolds to true, and Z3 agrees" n)
        (match (unfolded_value phi, z3_valid [ "xlen" ] phi) with
        | `Value true, Some true -> true
        | `Value true, None -> true
        | _ -> false));
  let tail = Term.mk_var (tvar "tl0") (T_dt.SDT xl_dt) in
  let phi =
    Formula.eq (app "xlen" [ T_dt.mk_cons xl_dt "xcons" [ e 1; tail ] ]) (int 1)
  in
  check "xlen of a list with a free tail is not unfolded"
    (match unfolded_value phi with `None -> true | _ -> false)

let fallback_tests () =
  let c = Term.mk_var (tvar "c") T_int.SInt in
  let none name phi =
    check name (match unfolded_value phi with `None -> true | _ -> false)
  in
  none "add2(c, c) > 0 with c free: needs induction, not unfolded"
    (Formula.mk_atom (T_int.mk_gt (app "add2" [ c; c ]) (int 0)));
  none "ilen of a free list: not unfolded"
    (Formula.mk_atom
       (T_int.mk_geq
          (app "ilen" [ Term.mk_var (tvar "l") (T_dt.SDT (param_dt "ilen")) ])
          (int 0)));
  none "down(-1): no value, the fuel runs out"
    (Formula.eq (app "down" [ int (-1) ]) (int 0));
  none "spin(0): no guard, the fuel runs out"
    (Formula.eq (app "spin" [ int 0 ]) (int 0));
  none "fib(25): larger than the fuel, not unfolded"
    (Formula.eq (app "fib" [ int 25 ]) (int 75025));
  check "fib(10) = 55 fits the fuel and unfolds to true"
    (match unfolded_value (Formula.eq (app "fib" [ int 10 ]) (int 55)) with
    | `Value true -> true
    | _ -> false);
  check "down(7) = 7 unfolds to true"
    (match unfolded_value (Formula.eq (app "down" [ int 7 ]) (int 7)) with
    | `Value true -> true
    | _ -> false);
  check "a guard over a free variable beside a ground application: the ground one is unfolded"
    (match
       unfolded_value
         (Formula.mk_and
            (Formula.eq (app "add2" [ int 1; int 3 ]) (int 7))
            (Formula.mk_atom (T_int.mk_gt c (int 0))))
     with
    | `Open _ -> true
    | _ -> false);
  none "a formula applying no defined function gives nothing"
    (Formula.mk_atom (T_int.mk_gt c (int 0)))

let truth_table_tests () =
  let x = tvar "x" in
  let params = [ (x, T_int.SInt) ] in
  let xv = Term.mk_var x T_int.SInt in
  let pvar = Ident.Pvar "inv" in
  let fenv = fenv_of [ "add2"; "ilen" ] in
  let cell qual atom =
    PCSatCommon.TruthTable.eval_pred ~print:(fun _ -> ()) ~id:None fenv
      Map.Poly.empty (params, qual) atom
  in
  let both name qual atom =
    Atomic.set PCSatCommon.TruthTable.eval_recursive_qualifiers_ground false;
    let off = cell qual atom in
    Atomic.set PCSatCommon.TruthTable.eval_recursive_qualifiers_ground true;
    let on = cell qual atom in
    Atomic.set PCSatCommon.TruthTable.eval_recursive_qualifiers_ground false;
    let s = function Some true -> "true" | Some false -> "false" | None -> "undecided" in
    check (sprintf "%s: off %s, on %s" name (s off) (s on))
      (Option.equal Bool.equal off on && Option.is_some on)
  in
  let ground v = ExAtom.PApp ((pvar, [ T_int.SInt ]), [ int v ]) in
  both "ground cell add2(x, x) > 5 at x = 3"
    (Formula.mk_atom (T_int.mk_gt (app "add2" [ xv; xv ]) (int 5)))
    (ground 3);
  both "ground cell add2(x, x) > 5 at x = 1"
    (Formula.mk_atom (T_int.mk_gt (app "add2" [ xv; xv ]) (int 5)))
    (ground 1);
  let il_dt = param_dt "ilen" in
  let p = tvar "p" in
  let pv = Term.mk_var p T_int.SInt in
  let parametric arg cond =
    ExAtom.PPApp
      ( (Map.Poly.singleton p T_int.SInt, cond),
        ((pvar, [ T_int.SInt ]), [ arg ]) )
  in
  (* the qualifier reads its argument only as a list element: the guard of
     [ilen] reads the spine, which the example fixes *)
  both "parametric cell ilen(icons(x, inil)) = 1 at x = p"
    (Formula.eq (app "ilen" [ T_dt.mk_cons il_dt "icons" [ xv; T_dt.mk_cons il_dt "inil" [] ] ]) (int 1))
    (parametric pv (Formula.mk_atom (T_int.mk_geq pv (int 0))));
  both "parametric cell add2(x, 2) = x + 4 at x = p (guard decided, x left open)"
    (Formula.eq (app "add2" [ xv; int 2 ]) (T_int.mk_add xv (int 4)))
    (parametric pv (Formula.mk_true ()))

let () =
  parse_fixture ();
  random_ground_tests ();
  opaque_leaf_tests ();
  fallback_tests ();
  truth_table_tests ();
  printf "recqual_unfold: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
