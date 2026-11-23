(* Does a ranking certificate denote functions of its own side's arguments?
   A left rank [x-y+1] and a constant right rank [1] claim integer [x>y]
   is well-founded.  It is not: [0,-1,-2,...] is an infinite path.  When y
   is named [#arg0], the old family comparison renamed x to y and accepted
   the malformed certificate.  Support is a certificate obligation, separate
   from containment and equality after renaming. *)

open Core
open Ast
open Ast.LogicOld
open PCSatCommon

let ok = ref 0
let bad = ref 0

let check label condition =
  if condition then incr ok
  else (
    incr bad;
    printf "VIOLATION: %s\n" label)

let tv s = Ident.Tvar s
let v x = Term.mk_var x T_int.SInt
let int n = T_int.mk_int (Z.of_int n)
let add a b = T_int.mk_add a b
let sub a b = T_int.mk_sub a b
let param x = (x, T_int.SInt)
let piece rank = [ (Formula.mk_true (), [ rank ]) ]

let ranking ?(shared = []) x y left right : KindCert.ranking =
  {
    params_shared = List.map shared ~f:param;
    params_x = [ param x ];
    params_y = [ param y ];
    levels = [ (left, right) ];
    accepting = false;
  }

let report ?solution_params label kind (rk : KindCert.ranking) phi =
  let pv = tv "P" in
  let params = Option.value solution_params ~default:(KindCert.params_of rk) in
  let sorts = List.map params ~f:(fun (_, s) -> Logic.ExtTerm.of_old_sort s) in
  let senv =
    Map.Poly.singleton pv (Logic.Sort.mk_fun (sorts @ [ Logic.ExtTerm.SBool ]))
  in
  let pcsp =
    PCSP.Problem.of_clauses
      ~params:(PCSP.Params.make ~kind_map:(Map.Poly.singleton pv kind) senv)
      Set.Poly.empty
  in
  let sol =
    Logic.ExtTerm.mk_lambda
      (List.map params ~f:(fun (x, s) -> (x, Logic.ExtTerm.of_old_sort s)))
      (Logic.ExtTerm.of_old_formula phi)
  in
  let r =
    PCSat.WitnessChecker.check_kind_constraints ~id:None
      ~certs:(Map.Poly.singleton pv [ rk ])
      pcsp
      (Map.Poly.singleton pv sol)
      PCSat.WitnessChecker.empty
  in
  printf "%s: %s\n" label (PCSat.WitnessChecker.str_of_report "kind" r);
  r

let rejects ?solution_params ?reason label rk phi =
  let r = report ?solution_params label Kind.WF rk phi in
  check (label ^ ": no purported proof") (r.passed = 0);
  check
    (label ^ ": malformed evidence is unchecked")
    (not (List.is_empty r.unchecked));
  check (label ^ ": no accusation about the solution") (List.is_empty r.failed);
  Option.iter reason ~f:(fun reason ->
      check
        (label ^ ": expected evidence rejection")
        (List.exists r.unchecked ~f:(fun (why, _) ->
             String.is_substring why ~substring:reason)))

let () =
  let x = tv "x" and y = tv "#arg0" in
  let decreasing = Formula.geq (v x) (add (v y) (int 1)) in
  let bad_left = add (sub (v x) (v y)) (int 1) in
  rejects "cross-side rank and colliding canonical name"
    (ranking x y (piece bad_left) (piece (int 1)))
    decreasing;
  let ordinary = Formula.and_of [ Formula.geq (v x) (int 0); decreasing ] in
  let r =
    report "ordinary well-founded control" Kind.WF
      (ranking x y (piece (v x)) (piece (v y)))
      ordinary
  in
  check "ordinary control passes containment and family"
    (r.passed = 2 && List.is_empty r.failed && List.is_empty r.unchecked);
  let cx = tv "certificate_x" and cy = tv "certificate_y" in
  let z = tv "solution_z" and w = tv "solution_w" in
  let hidden_zero =
    T_bool.ifte
      (Formula.forall [ param z ] (Formula.eq (v z) (v cx)))
      (int 1) (int 0)
  in
  let capture_ranking = ranking cx cy (piece hidden_zero) (piece (int 0)) in
  let valid phi =
    match
      Z3Smt.Z3interface.check_valid ~timeout:(Some 1000) ~id:None (get_fenv ())
        phi
    with
    | `Valid -> true
    | _ -> false
  in
  check "quantified integer rank is identically zero"
    (valid (Formula.forall [ param cx ] (Formula.eq hidden_zero (int 0))));
  let dec = KindCert.dec_of_ranking capture_ranking in
  check "original zero ranking admits no edge"
    (valid (Formula.forall [ param cx; param cy ] (Formula.negate dec)));
  (* Retain the unsafe mapping as a mutation oracle: it captures the rank's
     inner binder and admits every edge, including the explicit self-loop. *)
  let captured =
    Formula.rename (Map.Poly.of_alist_exn [ (cx, z); (cy, w) ]) dec
  in
  check "unsafe parameter mapping admits every edge"
    (valid (Formula.forall [ param z; param w ] captured));
  check "unsafe mapping admits the explicit zero self-loop"
    (match
       Z3Smt.Z3interface.check_sat ~timeout:(Some 1000) ~id:None (get_fenv ())
         [ captured; Formula.eq (v z) (int 0); Formula.eq (v w) (int 0) ]
     with
    | `Sat _ -> true
    | _ -> false);
  let r =
    report
      ~solution_params:[ param z; param w ]
      "containment avoids nested ranking binder" Kind.WF capture_ranking
      (Formula.mk_true ())
  in
  check "universal relation rejected by zero ranking containment"
    (r.passed = 1 && List.length r.failed = 1 && List.is_empty r.unchecked);
  let r =
    report
      ~solution_params:[ param z; param w ]
      "fresh common arguments retain a valid ranking" Kind.WF
      (ranking cx cy (piece (v cx)) (piece (v cy)))
      (Formula.and_of
         [ Formula.geq (v z) (int 0); Formula.geq (v z) (add (v w) (int 1)) ])
  in
  check "renamed ordinary ranking passes containment and family"
    (r.passed = 2 && List.is_empty r.failed && List.is_empty r.unchecked);
  let a = tv "state_a" and b = tv "state_b" in
  let c = tv "state_c" and d = tv "state_d" in
  let wrong_partition =
    ranking ~shared:[ a; b ] c d (piece (v c)) (piece (v d))
  in
  let wrong_relation =
    Formula.and_of
      [ Formula.geq (v c) (int 0); Formula.geq (v c) (add (v d) (int 1)) ]
  in
  (* The old checks proved containment and equality of these two rank
     functions, but trusted the certificate's shared prefix. The actual
     relation is from (a,b) to (c,d), so (1,0) has a self-loop. *)
  check "mispartitioned certificate passes old containment obligation"
    (valid
       (Formula.forall
          (KindCert.params_of wrong_partition)
          (Formula.mk_imply wrong_relation
             (KindCert.dec_of_ranking wrong_partition))));
  let canonical = tv "partition_oracle_argument" in
  check "mispartitioned certificate passes old family obligation"
    (valid
       (Formula.forall
          [ param canonical ]
          (Formula.eq
             (Term.rename (Map.Poly.singleton c canonical) (v c))
             (Term.rename (Map.Poly.singleton d canonical) (v d)))));
  check "mispartitioned relation admits a state self-loop"
    (match
       Z3Smt.Z3interface.check_sat ~timeout:(Some 1000) ~id:None (get_fenv ())
         [
           wrong_relation;
           Formula.eq (v a) (int 1);
           Formula.eq (v b) (int 0);
           Formula.eq (v c) (v a);
           Formula.eq (v d) (v b);
         ]
     with
    | `Sat _ -> true
    | _ -> false);
  let state_tag = tv "two_component_state" in
  let state_family =
    {
      Kind.dummy_nwf with
      name = tv "partition_family";
      sorts_map =
        Hashtbl.Poly.of_alist_exn
          [ (state_tag, [ Logic.ExtTerm.SInt; Logic.ExtTerm.SInt ]) ];
      max_pri = 1;
      sigma = Map.Poly.singleton state_tag 1;
    }
  in
  List.iter
    [
      ("WF", Kind.WF);
      ("DWF", Kind.DWF);
      ("NWF", Kind.NWF (state_family, (state_tag, state_tag)));
      ("Parity", Kind.Parity (state_family, (state_tag, state_tag)));
    ]
    ~f:(fun (label, kind) ->
      let r =
        report
          (label ^ " rejects certificate-chosen partition")
          kind wrong_partition wrong_relation
      in
      check
        (label ^ " malformed partition is unchecked")
        (r.passed = 0 && List.is_empty r.failed
        && not (List.is_empty r.unchecked)));
  let r =
    report
      ~solution_params:[ (z, T_real.SReal); (w, T_real.SReal) ]
      "certificate sorts must match declared state sorts" Kind.WF
      (ranking cx cy (piece (v cx)) (piece (v cy)))
      (Formula.mk_true ())
  in
  check "wrong-sorted ranking is unchecked"
    (r.passed = 0 && List.is_empty r.failed && not (List.is_empty r.unchecked));
  let bx = tv "binder_x" and by = tv "binder_y" and z = tv "#arg0" in
  let left_disc =
    Formula.forall
      [ param z ]
      (Formula.mk_imply (Formula.eq (v z) (int 0)) (Formula.eq (v bx) (int 0)))
  in
  let r =
    report "canonical renaming avoids discriminator binders" Kind.WF
      (ranking bx by
         [ (left_disc, [ v bx ]) ]
         [ (Formula.eq (v by) (int 0), [ v by ]) ])
      (Formula.mk_false ())
  in
  check "bound names do not capture canonical arguments"
    (r.passed = 2 && List.is_empty r.failed && List.is_empty r.unchecked);
  rejects "cross-side discriminator"
    (ranking x y [ (Formula.geq (v y) (int 0), [ v x ]) ] (piece (v y)))
    ordinary;
  let duplicate =
    { (ranking x y (piece (v x)) (piece (v y))) with params_y = [ param x ] }
  in
  rejects
    ~solution_params:[ param x; param y ]
    ~reason:"duplicate ranking parameters" "duplicate certificate parameters"
    duplicate ordinary;
  rejects ~reason:"right ranking uses variables outside"
    "right rank reads the left state"
    (ranking x y (piece (v x)) (piece (sub (v x) (v y))))
    ordinary;
  rejects ~reason:"left ranking uses variables outside"
    "rank reads an undeclared variable"
    (ranking x y (piece (add (v x) (v (tv "undeclared")))) (piece (v y)))
    ordinary;
  let s = tv "shared" and tag = tv "tag" in
  let nwf =
    {
      Kind.dummy_nwf with
      name = tv "family";
      sorts_shared = [ Logic.ExtTerm.SInt ];
      sorts_map = Hashtbl.Poly.of_alist_exn [ (tag, [ Logic.ExtTerm.SInt ]) ];
    }
  in
  let phi =
    Formula.and_of [ Formula.geq (add (v s) (v x)) (int 0); decreasing ]
  in
  let r =
    report "shared-prefix NWF control"
      (Kind.NWF (nwf, (tag, tag)))
      (ranking ~shared:[ s ] x y
         (piece (add (v s) (v x)))
         (piece (add (v s) (v y))))
      phi
  in
  check "shared-prefix control passes containment and family"
    (r.passed = 2 && List.is_empty r.failed && List.is_empty r.unchecked);
  let tag_a = tv "prefix_A"
  and tag_b = tv "prefix_B"
  and tag_c = tv "prefix_C" in
  let parity =
    {
      Kind.dummy_nwf with
      name = tv "prefix_family";
      sorts_map =
        Hashtbl.Poly.of_alist_exn
          (List.map [ tag_a; tag_b; tag_c ] ~f:(fun tag ->
               (tag, [ Logic.ExtTerm.SInt ])));
      max_pri = 1;
      sigma = Map.Poly.of_alist_exn [ (tag_a, 0); (tag_b, 1); (tag_c, 1) ];
      acc_set = Set.Poly.singleton 0;
    }
  in
  let empty_rank = { (ranking x y [] []) with levels = []; accepting = true } in
  let mismatched_rank = ranking x y (piece (int 1)) (piece (int 0)) in
  let coherent_rank = ranking x y (piece (v x)) (piece (v y)) in
  let family_report label long_rank long_relation =
    let rows =
      [
        (tv "a0_prefix", tag_a, tag_b, empty_rank, Formula.mk_true ());
        (tv "a1_prefix", tag_a, tag_c, empty_rank, Formula.mk_true ());
        (tv "b_prefix", tag_b, tag_c, long_rank, long_relation);
        (tv "c_prefix", tag_c, tag_b, long_rank, long_relation);
      ]
    in
    let senv =
      Map.Poly.of_alist_exn
        (List.map rows ~f:(fun (pv, _, _, _, _) ->
             ( pv,
               Logic.Sort.mk_fun
                 [ Logic.ExtTerm.SInt; Logic.ExtTerm.SInt; Logic.ExtTerm.SBool ]
             )))
    in
    let kind_map =
      Map.Poly.of_alist_exn
        (List.map rows ~f:(fun (pv, l, r, _, _) ->
             (pv, Kind.Parity (parity, (l, r)))))
    in
    let certs =
      Map.Poly.of_alist_exn
        (List.map rows ~f:(fun (pv, _, _, rk, _) -> (pv, [ rk ])))
    in
    let sol =
      Map.Poly.of_alist_exn
        (List.map rows ~f:(fun (pv, _, _, _, phi) ->
             ( pv,
               Logic.ExtTerm.mk_lambda
                 [ (x, Logic.ExtTerm.SInt); (y, Logic.ExtTerm.SInt) ]
                 (Logic.ExtTerm.of_old_formula phi) )))
    in
    let pcsp =
      PCSP.Problem.of_clauses
        ~params:(PCSP.Params.make ~kind_map senv)
        Set.Poly.empty
    in
    let result =
      PCSat.WitnessChecker.check_kind_constraints ~id:None ~certs pcsp sol
        PCSat.WitnessChecker.empty
    in
    printf "%s: %s\n" label (PCSat.WitnessChecker.str_of_report "kind" result);
    result
  in
  (* The first side of each rejecting tag has no recorded levels. Comparing
     the others only with that side proves an empty conjunction, although
     their rank functions disagree at the rejecting cycle's active level. *)
  check "empty anchor leaves the old family comparison vacuous"
    (valid
       (Formula.and_of
          (List.take
             [ Formula.eq (int 1) (int 0) ]
             (min
                (List.length empty_rank.levels)
                (List.length mismatched_rank.levels)))));
  check "later ranking functions disagree at their common level"
    (valid (Formula.negate (Formula.eq (int 1) (int 0))));
  check "incompatible certificates admit both directions of the rejecting cycle"
    (valid
       (Formula.forall
          [ param x; param y ]
          (KindCert.dec_of_ranking mismatched_rank)));
  check "cycle's least priority is rejecting"
    (not
       (Set.mem parity.Kind.acc_set
          (min
             (Map.Poly.find_exn parity.Kind.sigma tag_b)
             (Map.Poly.find_exn parity.Kind.sigma tag_c))));
  let r =
    family_report "empty prefix cannot hide incompatible longer rankings"
      mismatched_rank (Formula.mk_true ())
  in
  check "rejecting universal cycle fails family validation"
    (List.length r.failed = 2 && List.is_empty r.unchecked);
  let r =
    family_report "coherent longer rankings behind empty prefixes" coherent_rank
      ordinary
  in
  check "coherent parity family retains all containment and family checks"
    (r.passed = 9 && List.is_empty r.failed && List.is_empty r.unchecked);
  let hx = tv "family_head_x" and hy = tv "family_head_y" in
  let formal = tv "family_head_argument" in
  let app head argument =
    Term.mk_fvar_app head [ T_int.SInt ] T_int.SInt [ argument ]
  in
  let head_env left right =
    Map.Poly.of_alist_exn
      [
        (hx, ([ param formal ], T_int.SInt, left, false, Formula.mk_true ()));
        (hy, ([ param formal ], T_int.SInt, right, false, Formula.mk_true ()));
      ]
  in
  let saved_fenv = get_fenv () in
  Exn.protect
    ~finally:(fun () -> set_fenv saved_fenv)
    ~f:(fun () ->
      set_fenv (head_env (int 1) (int 0));
      let left = app hx (int 0) and right = app hy (int 0) in
      let common = tv "family_head_old_common" in
      let old_left = Term.rename (Map.Poly.singleton hx common) left
      and old_right = Term.rename (Map.Poly.singleton hy common) right in
      check "family scalar renaming: old mapper conflates independent heads"
        (Poly.equal old_left old_right);
      check "family scalar renaming: original known ranks differ"
        (valid (Formula.negate (Formula.eq left right)));
      check "family scalar renaming: old equality obligation is valid"
        (valid (Formula.eq old_left old_right));
      let forged = ranking hx hy (piece left) (piece right) in
      check "family scalar renaming: original decrease admits every edge"
        (valid
           (Formula.forall
              [ param hx; param hy ]
              (KindCert.dec_of_ranking forged)));
      check "family scalar renaming: original decrease admits zero self-loop"
        (match
           Z3Smt.Z3interface.check_sat ~timeout:(Some 1000) ~id:None
             (get_fenv ())
             [
               KindCert.dec_of_ranking forged;
               Formula.eq (v hx) (int 0);
               Formula.eq (v hy) (int 0);
             ]
         with
        | `Sat _ -> true
        | _ -> false);
      let r =
        report "independent heads do not become one family" Kind.WF forged
          (Formula.mk_true ())
      in
      check "family scalar renaming: universal relation's forged family fails"
        (r.passed = 1 && List.length r.failed = 1 && List.is_empty r.unchecked);
      let control =
        ranking hx hy
          (piece (add (v hx) left))
          (piece (add (v hy) (add right (int 1))))
      in
      let relation =
        Formula.and_of
          [
            Formula.geq (v hx) (int 0); Formula.geq (v hx) (add (v hy) (int 1));
          ]
      in
      let r =
        report "independent heads retain a valid shifted family" Kind.WF control
          relation
      in
      check "family scalar renaming: valid shifted rank remains certified"
        (r.passed = 2 && List.is_empty r.failed && List.is_empty r.unchecked));
  let always = Formula.mk_true () and never = Formula.mk_false () in
  let malformed_inactive =
    ranking x y
      [ (always, [ v x ]); (never, []) ]
      [ (always, [ v y ]); (never, []) ]
  in
  (* Lower-level construction assumes equal tuple widths, even for a piece
     whose discriminator is false. The checker must refuse it first. *)
  check "malformed tuple widths reach the old indexing precondition"
    (try
       ignore (KindCert.dec_of_ranking malformed_inactive);
       false
     with exn when not (Common.Timer.is_async exn) -> true);
  rejects ~reason:"tuple widths" "inactive piece has inconsistent tuple width"
    malformed_inactive ordinary;
  rejects ~reason:"tuple widths" "left tuple is longer than right tuple"
    (ranking x y [ (always, [ v x ]) ] [ (always, []) ])
    ordinary;
  rejects ~reason:"tuple widths" "right tuple is longer than left tuple"
    (ranking x y [ (always, []) ] [ (always, [ v y ]) ])
    ordinary;
  let r =
    report "empty tuples certify the empty relation" Kind.WF
      (ranking x y [ (always, []) ] [ (always, []) ])
      never
  in
  check "empty tuples retain containment and family checks"
    (r.passed = 2 && List.is_empty r.failed && List.is_empty r.unchecked);
  let r =
    report "empty piece lists certify the empty relation" Kind.WF
      (ranking x y [] []) never
  in
  check "empty piece lists remain supported"
    (r.passed = 2 && List.is_empty r.failed && List.is_empty r.unchecked);
  let two_component =
    ranking x y [ (always, [ v x; int 0 ]) ] [ (always, [ v y; int 0 ]) ]
  in
  let r =
    report "two-component ranking remains valid" Kind.WF two_component ordinary
  in
  check "uniform multidimensional tuples remain supported"
    (r.passed = 2 && List.is_empty r.failed && List.is_empty r.unchecked);
  let width_tag = tv "tuple_width_tag" in
  let width_family =
    {
      Kind.dummy_nwf with
      name = tv "tuple_width_family";
      sorts_map =
        Hashtbl.Poly.of_alist_exn [ (width_tag, [ Logic.ExtTerm.SInt ]) ];
      max_pri = 2;
      sigma = Map.Poly.singleton width_tag 2;
      acc_set = Set.Poly.singleton 2;
    }
  in
  let differing_levels =
    {
      (ranking x y (piece (v x)) (piece (v y))) with
      levels =
        [
          (piece (v x), piece (v y));
          ([ (always, [ v x; int 0 ]) ], [ (always, [ v y; int 0 ]) ]);
        ];
      accepting = true;
    }
  in
  let r =
    report "separate levels may have different tuple widths"
      (Kind.Parity (width_family, (width_tag, width_tag)))
      differing_levels ordinary
  in
  check "tuple width is validated per level, not globally"
    (r.passed = 2 && List.is_empty r.failed && List.is_empty r.unchecked);
  printf "%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
