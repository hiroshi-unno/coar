(* Does the region a validation counterexample is generalised into keep its
   contract?  [PCSatCommon.WfRegion.example] turns a model of the negated,
   candidate-substituted clause into the example
   [forall p. cell(p) => atoms(p)].

   On random clauses [not I(x) \/ not g(x, y) \/ W(x, y)] (and the same
   without [I]) over two integer state positions, with random linear
   candidates for [I] and random one- and two-component ranking orders for
   [W], for every region built:
   - (refutes) every point of the region violates the candidate it refuted:
     Z3 proves [cell => not I_c(args_I) ... /\ not W_c(args_W)] -- the atoms of
     the example evaluated under the candidate, read off the example itself;
   - (implied) every point of the region falsifies the clause's pure part, so
     the example is a consequence of the clause: Z3 proves [cell => g(args)];
   - (contains the point) the model's own point satisfies the cell.
   Mutants that must be caught:
   - a region whose guard has lost a conjunct (the test's own checks must
     fail on some);
   - a cell rewritten before the internal check (dropping a conjunct): the
     internal validity question must refuse some;
   - the same with the internal check off: the test's refutes check must fail
     on some of what comes back.
   Then a fixed case, the loop of [benchmarks/pfwnCSP/simple/term_01.clp]
   ([x > y], [x <> y], [x' = x - 2], [y' = y - 1]) with the candidate
   [W := x + 5] the linear-programming candidate slides through on points: the
   region of one counterexample is built, and the linear-programming
   candidate built from that region alone contains it and is not a constant
   shift of [x]. *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld
module R = PCSatCommon.RankingCheck
module WR = PCSatCommon.WfRegion

let wf_region_state = WR.create ()

let fails = ref 0
let oks = ref 0

let check name b =
  if b then incr oks
  else (
    incr fails;
    printf "FAIL %s\n%!" name)

let ivar n = (Ident.Tvar n, T_int.SInt)
let var (v, s) = Term.mk_var v s
let i k = T_int.mk_int (Z.of_int k)
let x1 = ivar "x1"
let x2 = ivar "x2"
let y1 = ivar "y1"
let y2 = ivar "y2"
let wv = Ident.Tvar "W"
let iv = Ident.Tvar "I"
let wpvar = Ident.tvar_to_pvar wv
let ipvar = Ident.tvar_to_pvar iv
let lint = Logic.ExtTerm.of_old_sort T_int.SInt
let lbool = Logic.ExtTerm.of_old_sort T_bool.SBool

let exi_senv =
  Map.Poly.of_alist_exn
    [
      (wv, Logic.Sort.mk_fun [ lint; lint; lint; lint; lbool ]);
      (iv, Logic.Sort.mk_fun [ lint; lint; lbool ]);
    ]

let wfpvs = Set.Poly.singleton wv
let int4 = List.init 4 ~f:(fun _ -> T_int.SInt)
let int2 = List.init 2 ~f:(fun _ -> T_int.SInt)

let w_atom args = Formula.mk_atom (Atom.mk_pvar_app wpvar int4 args)
let i_atom args = Formula.mk_atom (Atom.mk_pvar_app ipvar int2 args)

let valid phi =
  match Z3Smt.Z3interface.check_valid ~id:None (get_fenv ()) phi with
  | `Valid -> true
  | _ -> false

let rnd lo hi = lo + Random.int (hi - lo + 1)

let lin cs c ts =
  T_int.mk_sum (i c) (List.map2_exn cs ts ~f:(fun k t -> T_int.mk_mul (i k) t))

(* the candidates as functions of argument terms *)
let i_cand (bs, e) args =
  match bs with
  | None -> Formula.mk_true ()
  | Some bs -> Formula.mk_atom (T_int.mk_geq (lin bs e args) (i 0))

let w_cand fs args =
  let xs, ys = List.split_n args 2 in
  R.template_order xs ys fs

let random_guard () =
  let xs = [ var x1; var x2 ] in
  let step v = T_int.mk_add (var v) (i (rnd (-2) 1)) in
  let trans =
    [
      Formula.eq (var y1) (if Random.bool () then step x1 else step x2);
      Formula.eq (var y2) (if Random.bool () then step x2 else step x1);
    ]
  in
  let extra =
    List.init (rnd 0 2) ~f:(fun _ ->
        Formula.mk_atom
          (T_int.mk_geq (lin [ rnd (-2) 2; rnd (-2) 2 ] (rnd (-3) 3) xs) (i 0)))
  in
  let diseq =
    if Random.bool () then [ Formula.neq (var x1) (var x2) ] else []
  in
  Formula.and_of (trans @ extra @ diseq)

let random_fs () =
  List.init (rnd 1 2) ~f:(fun _ ->
      ([ Z.of_int (rnd (-2) 2); Z.of_int (rnd (-2) 2) ], Z.of_int (rnd (-3) 3)))

let state_vars = [ x1; x2; y1; y2 ]
let state_terms = List.map state_vars ~f:var

(* the W atom of an example, its guard and arguments *)
let w_of (ex : ExClause.t) =
  Set.to_list ex.positive
  |> List.find_map ~f:(function
       | ExAtom.PPApp ((_, cond), ((p, _), args)) when Ident.pvar_equal p wpvar
         ->
           Some (cond, args)
       | _ -> None)

(* [refutes ex ~i_c ~fs]: the guard implies every atom of [ex] is false under
   the candidate (positive atoms false, negative atoms true) *)
let refutes (ex : ExClause.t) cond ~ic ~fs =
  let value pos atom =
    match atom with
    | ExAtom.PPApp (_, ((p, _), args)) | ExAtom.PApp ((p, _), args) ->
        let phi =
          if Ident.pvar_equal p wpvar then w_cand fs args
          else if Ident.pvar_equal p ipvar then i_cand ic args
          else Formula.mk_false ()
        in
        Some (if pos then Formula.mk_neg phi else phi)
    | ExAtom.FCon _ -> None
  in
  match
    Option.all
      (List.map (Set.to_list ex.positive) ~f:(value true)
      @ List.map (Set.to_list ex.negative) ~f:(value false))
  with
  | None -> false
  | Some phis -> valid (Formula.mk_imply cond (Formula.and_of phis))

let implied cond args g =
  let sub =
    Map.Poly.of_alist_exn
      (List.map2_exn state_vars args ~f:(fun (v, _) t -> (v, t)))
  in
  valid (Formula.mk_imply cond (Formula.subst sub g))

let contains_point cond args model =
  try
    let sub =
      Map.Poly.of_alist_exn
        (List.filter_map (List.zip_exn args state_vars) ~f:(fun (a, (v, _)) ->
             match a with
             | Term.Var (p, _, _) ->
                 let value =
                   List.find_map model ~f:(fun ((y, _), t) ->
                       if Stdlib.(y = v) then t else None)
                 in
                 Some (p, Option.value value ~default:(T_int.zero ()))
             | _ -> None))
    in
    Evaluator.eval (Formula.subst sub cond)
  with exn when not (Common.Timer.is_async exn) -> false

let drop_last phi =
  match Formula.conjuncts_list_of phi with
  | [] | [ _ ] -> Formula.mk_true ()
  | l -> Formula.and_of (List.drop_last_exn l)

let () =
  let point = ExClause.mk_unit_pos (ExAtom.mk_true ()) in
  let points = Set.Poly.singleton point in
  let first = WR.create () and fresh = WR.create () in
  WR.note_generalised_point first point;
  check "noted point is hidden in its solve"
    (Set.is_empty (WR.without_generalised_points first points));
  check "fresh solve retains another solve's point"
    (Set.equal points (WR.without_generalised_points fresh points));
  Random.init 20261016;
  let built = ref 0 and refused = ref 0 and cases = ref 0 in
  let weakened_caught = ref 0 in
  let mut_refused = ref 0 and mut_unchecked_caught = ref 0 in
  for _ = 1 to 300 do
    let g = random_guard () in
    let with_i = Random.bool () in
    let ic =
      if Random.bool () then (None, 0)
      else (Some [ rnd (-2) 2; rnd (-2) 2 ], rnd (-3) 3)
    in
    let fs = random_fs () in
    let xs = [ var x1; var x2 ] in
    let clause =
      Formula.or_of
        ((if with_i then [ Formula.mk_neg (i_atom xs) ] else [])
        @ [ Formula.mk_neg g; w_atom state_terms ])
    in
    let refuted =
      Evaluator.simplify
      @@ Formula.or_of
           ((if with_i then [ Formula.mk_neg (i_cand ic xs) ] else [])
           @ [ Formula.mk_neg g; w_cand fs state_terms ])
    in
    match
      Z3Smt.Z3interface.check_sat ~id:None (get_fenv ())
        [ Formula.mk_neg refuted ]
    with
    | `Sat model -> (
        incr cases;
        let ic' = if with_i then ic else (None, 0) in
        let go ?mutate ?verify () =
          PCSatCommon.WfRegion.example ?mutate ?verify ~fenv:(get_fenv ())
            ~exi_senv ~wfpvs ~clause ~refuted model
        in
        (match go () with
        | Error _ -> incr refused
        | Ok ex -> (
            incr built;
            match w_of ex with
            | None -> check "region has a guarded W atom" false
            | Some (cond, args) ->
                check "refutes" (refutes ex cond ~ic:ic' ~fs);
                check "implied" (implied cond args g);
                check "contains the point" (contains_point cond args model);
                if
                  (not (Formula.is_true cond))
                  && not
                       (refutes ex (drop_last cond) ~ic:ic' ~fs
                       && implied (drop_last cond) args g)
                then incr weakened_caught));
        (match go ~mutate:drop_last () with
        | Error _ -> incr mut_refused
        | Ok _ -> ());
        match go ~mutate:drop_last ~verify:false () with
        | Error _ -> ()
        | Ok ex -> (
            match w_of ex with
            | Some (cond, args) ->
                if not (refutes ex cond ~ic:ic' ~fs && implied cond args g) then
                  incr mut_unchecked_caught
            | None -> ()))
    | _ -> ()
  done;
  printf "cases %d, regions built %d, refused %d\n" !cases !built !refused;
  printf
    "mutants: weakened guard caught %d, internal check refused %d, unchecked \
     mutant caught %d\n"
    !weakened_caught !mut_refused !mut_unchecked_caught;
  check "some regions built" (!built >= 100);
  check "weakened guards caught" (!weakened_caught > 0);
  check "mutated cells refused" (!mut_refused > 0);
  check "unchecked mutants caught" (!mut_unchecked_caught > 0);
  (* term_01's loop, candidate x + 5 *)
  let x = x1 and y = x2 and x' = y1 and y' = y2 in
  let g =
    Formula.and_of
      [
        Formula.neq (var x) (var y);
        Formula.eq (var x') (T_int.mk_sub (var x) (i 2));
        Formula.eq (var y') (T_int.mk_sub (var y) (i 1));
      ]
  in
  let ic = (Some [ 1; -1 ], -1) (* x - y - 1 >= 0, i.e. x > y *) in
  let fs = [ ([ Z.one; Z.zero ], Z.of_int 5) ] in
  let xs = [ var x; var y ] in
  let clause =
    Formula.or_of [ Formula.mk_neg (i_atom xs); Formula.mk_neg g; w_atom state_terms ]
  in
  let refuted =
    Evaluator.simplify
    @@ Formula.or_of
         [ Formula.mk_neg (i_cand ic xs); Formula.mk_neg g; w_cand fs state_terms ]
  in
  (match
     Z3Smt.Z3interface.check_sat ~id:None (get_fenv ()) [ Formula.mk_neg refuted ]
   with
  | `Sat model -> (
      match
        PCSatCommon.WfRegion.example ~fenv:(get_fenv ()) ~exi_senv ~wfpvs
          ~clause ~refuted model
      with
      | Error r -> check ("term_01 region built: " ^ r) false
      | Ok ex -> (
          printf "term_01 region: %s\n" (ExClause.str_of ex);
          match w_of ex with
          | None -> check "term_01 W atom" false
          | Some (cond, args) -> (
              check "term_01 refutes" (refutes ex cond ~ic ~fs);
              check "term_01 implied" (implied cond args g);
              match
                PCSatCommon.WfLp.candidate wf_region_state ~timeout_ms:5000
                  ~depth:3
                  ~unit_first:true ~direct_points:true ~sorts:int4 wpvar
                  (Set.Poly.singleton ex)
              with
              | PCSatCommon.WfLp.Candidate (_, descr, cs) ->
                  printf "term_01 LP candidate from the region: %s\n" descr;
                  check "term_01 LP contains the region"
                    (valid (Formula.mk_imply cond (w_cand cs args)));
                  check "term_01 LP is not a shift of x"
                    (not
                       (List.for_all cs ~f:(fun (c, _) ->
                            List.equal Z.equal c [ Z.one; Z.zero ])))
              | PCSatCommon.WfLp.Not_applicable r ->
                  check ("term_01 LP applies: " ^ r) false
              | PCSatCommon.WfLp.No_ranking -> check "term_01 LP ranks" false)))
  | _ -> check "term_01 counterexample" false);
  (* the region a weak invariant leaves, [y >= x + 1] on the same loop: no
     linear ranking contains it, so the construction must not claim one *)
  let p1 = (Ident.Tvar "p1", T_int.SInt) and p2 = (Ident.Tvar "p2", T_int.SInt) in
  let ps = Map.Poly.of_alist_exn [ p1; p2 ] in
  let cond =
    Formula.mk_atom (T_int.mk_geq (var p2) (T_int.mk_add (var p1) (i 1)))
  in
  let args =
    [ var p1; var p2; T_int.mk_sub (var p1) (i 2); T_int.mk_sub (var p2) (i 1) ]
  in
  let bad =
    ExClause.
      {
        positive = Set.Poly.singleton (ExAtom.mk_ppapp (ps, cond) wpvar int4 args);
        negative =
          Set.Poly.singleton
            (ExAtom.mk_ppapp (ps, cond) ipvar int2 [ var p1; var p2 ]);
      }
  in
  (match
     PCSatCommon.WfLp.candidate wf_region_state ~timeout_ms:5000 ~depth:3
       ~unit_first:true
       ~direct_points:true ~sorts:int4 wpvar (Set.Poly.singleton bad)
   with
  | PCSatCommon.WfLp.Candidate (_, descr, cs) ->
      (* an offer is optional: the candidate need not contain it, and then
         the clause is left to the other unknown *)
      printf "unrankable region: LP answered %s\n" descr;
      check "an LP candidate for the unrankable region does not claim it"
        (String.is_substring descr ~substring:"0 offer(s)"
        || valid (Formula.mk_imply cond (w_cand cs args)))
  | _ -> printf "unrankable region: no candidate\n");
  printf "%d ok, %d violations\n" !oks !fails;
  exit (if !fails = 0 then 0 else 1)
