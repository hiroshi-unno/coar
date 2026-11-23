(* A frozen copy of MuStrat's ranking constructions as they were before they
   moved to PCSat's common library (commit 60d4b642e), kept only as the
   reference [test/wf_lp.exe] compares the moved module against: the move must
   leave every answer MuStrat gets unchanged.  Not to be edited. *)

(* Whether a ranking a strategy check substitutes is transitive.

   A ranking key of the disjunctively well-founded reduction denotes a relation
   [W(a, b)] between a remembered copy [a] of a state and the current state
   [b]: its parameters are the copy followed by the state, with the same sorts
   in the same order.  Every ranking the refinement builds is a finite union of
   pieces, each a bounded decreasing measure and so well-founded, which makes
   [W] disjunctively well-founded.  A transitive disjunctively well-founded
   relation is well-founded: an infinite descending chain would put every pair
   of its elements in [W], and Ramsey's theorem, colouring those pairs by the
   piece that holds them, yields an infinite chain inside one piece
   (Podelski and Rybalchenko, "Transition invariants", LICS 2004).  A won
   check whose rankings are well-founded is a sound answer, while a merely
   disjunctively well-founded ranking can be satisfied by choices that read
   the copy, so this is the test that separates the two. *)

open Core
open Common.Ext
open Common.Combinator
open Ast

(* [Ok ()] when Z3 proves [W(a, b) /\ W(b, c) => W(a, c)] valid for the relation
   the lambda term [t] denotes, within [timeout_ms]; [Error reason] whenever it
   is not proved: invalid, unknown, a timeout, a formula the solver may not
   return on, or a term that is not a lambda over a copy followed by a state of
   the same sorts.  So [Ok] is a proof and [Error] claims nothing beyond its
   reason.  [transitive] is its boolean form.  Pure apart
   from the solver call; [t] is closed except for its lambda parameters. *)
let check ?(timeout_ms = 1000) t =
  try
    let args, body = Logic.Term.let_lam t in
    let n = List.length args in
    if n % 2 <> 0 then Error (sprintf "%d parameters, not a copy and a state" n)
    else
      let xs, ys = List.split_n args (n / 2) in
      if
        not
          (List.equal Stdlib.( = ) (List.map xs ~f:snd) (List.map ys ~f:snd))
      then Error "the copy's sorts differ from the state's"
      else
        let zs = Logic.mk_fresh_sort_env_list (List.map ys ~f:snd) in
        (* simultaneous substitution of the parameters; [zs] is fresh, so no
           replacement is captured *)
        let app a b =
          Logic.ExtTerm.subst
            (Map.Poly.of_alist_exn
               (List.zip_exn (List.map args ~f:fst)
                  (List.map (a @ b) ~f:(fst >> Logic.ExtTerm.mk_var))))
            body
        in
        let phi =
          Logic.BoolTerm.imply_of
            (Logic.BoolTerm.and_of [ app xs ys; app ys zs ])
            (app xs zs)
        in
        (* A synthesised ranking can hold a template's selector term (a
           [case] over the candidate linear pieces with a constant index),
           which the solver interface does not encode; simplification resolves
           it to the selected piece, as it does before the strategy is
           printed or compared. *)
        let phi =
          Evaluator.simplify
          @@ Logic.ExtTerm.to_old_fml Map.Poly.empty
               (Map.Poly.of_alist_exn (args @ zs))
               phi
        in
        if Z3Smt.Z3interface.may_not_return phi then
          Error "the transitivity query may not return"
        else
          match
            Z3Smt.Z3interface.check_valid ~timeout:(Some timeout_ms) ~id:None
              (LogicOld.get_fenv ()) phi
          with
          | `Valid -> Ok ()
          | `Invalid _ -> Error "not transitive (Z3 found a counter-model)"
          | `Unknown r -> Error ("Z3 answered unknown: " ^ r)
          | `Timeout -> Error "Z3 timed out"
          | `Sat _ | `Unsat -> Error "Z3 answered a satisfiability verdict"
  with exn when not (Common.Timer.is_async exn) ->
    Error ("raised " ^ Exn.to_string exn)

let transitive ?timeout_ms t = Result.is_ok (check ?timeout_ms t)

(* [region_rows xs ys region]: the region as rows [(a, b)], each the
   inequality [a . z <= b] over [z = xs @ ys] with integer [a] and [b], read
   over the rationals; [None] when the two state lists differ in length, when
   a state is neither an integer nor a real, when a conjunct of the region is
   not a linear comparison, or when reading raises.
   Post: every point of the region (integer states at integer values, real
   states at real values) satisfies every row; the rows may describe a larger
   set, because a strict comparison that is not integral is weakened to a
   non-strict one (see below). *)
let region_rows xs ys region =
  let open LogicOld in
  try
    let zs = xs @ ys in
    if
      List.length xs <> List.length ys
      || List.exists zs ~f:(fun (_, s) ->
             not (Term.is_int_sort s || Term.is_real_sort s))
    then None
    else
      (* The region as rows [a . z <= b] with integer [a] and [b], read over
         the rationals.  Each conjunct is a linear comparison; the
         coefficients of each side are read by evaluation (the value at 0
         and at each unit vector, a real state taking rational values) and
         the affine reading is confirmed at one more point, so a non-linear
         conjunct gives up.  A row with rational entries is scaled by the
         least common multiple of their denominators, which keeps it. *)
      let eval_at assign t =
        let env =
          Map.Poly.of_alist_exn
            (List.map zs ~f:(fun (v, s) ->
                 let k =
                   Option.value ~default:0
                     (List.Assoc.find assign v ~equal:Stdlib.( = ))
                 in
                 ( v,
                   if Term.is_real_sort s then Value.Real (Q.of_int k)
                   else Value.Int (Z.of_int k) )))
        in
        Value.cast_real_of (Evaluator.eval_term ~env t)
      in
      let affine t =
        let k0 = eval_at [] t in
        let ks = List.map zs ~f:(fun (v, _) -> Q.(eval_at [ (v, 1) ] t - k0)) in
        let at2 = eval_at (List.map zs ~f:(fun (v, _) -> (v, 2))) t in
        if Q.equal at2 Q.(k0 + (of_int 2 * List.fold ks ~init:zero ~f:( + )))
        then Some (ks, k0)
        else None
      in
      (* [d = ks . z + k0] scaled to integers by a positive factor *)
      let scaled (ks, k0) =
        let l =
          List.fold (k0 :: ks) ~init:Z.one ~f:(fun l q -> Z.lcm l (Q.den q))
        in
        let int_of q = Q.num Q.(q * of_bigint l) in
        (List.map ks ~f:int_of, int_of k0)
      in
      (* a strict comparison [d < 0] is [d <= -1] when it reads only integer
         states with integer entries (before scaling); otherwise it is
         weakened to [d <= 0], which only enlarges the region, so a test
         below that finds no ranking may then drop a region that has one --
         a lost region, never a lost answer *)
      let integral (ks, k0) =
        Z.equal (Q.den k0) Z.one
        && List.for_all2_exn ks zs ~f:(fun k (_, s) ->
               Q.equal k Q.zero || (Term.is_int_sort s && Z.equal (Q.den k) Z.one))
      in
      let rows_of phi =
        if Formula.is_true phi then Some []
        else if not (Formula.is_atom phi) then None
        else
          match fst (Formula.let_atom phi) with
          | Atom.App (Predicate.Psym sym, [ t1; t2 ], _) -> (
              match (affine t1, affine t2) with
              | Some (ks1, c1), Some (ks2, c2) ->
                  let d = (List.map2_exn ks1 ks2 ~f:Q.( - ), Q.(c1 - c2)) in
                  let strict_shift = if integral d then Z.one else Z.zero in
                  let ks, k0 = scaled d in
                  let neg = List.map ks ~f:Z.neg in
                  (* d = ks . z + k0 *)
                  let le = (ks, Z.neg k0) and ge = (neg, k0) in
                  if Stdlib.(sym = T_int.Leq || sym = T_real.RLeq) then Some [ le ]
                  else if Stdlib.(sym = T_int.Lt || sym = T_real.RLt) then
                    Some [ (ks, Z.(neg k0 - strict_shift)) ]
                  else if Stdlib.(sym = T_int.Geq || sym = T_real.RGeq) then
                    Some [ ge ]
                  else if Stdlib.(sym = T_int.Gt || sym = T_real.RGt) then
                    Some [ (neg, Z.(k0 - strict_shift)) ]
                  else if Stdlib.( = ) sym T_bool.Eq then Some [ le; ge ]
                  else None
              | _ -> None)
          | _ -> None
      in
      Option.map ~f:List.concat
        (Option.all (List.map (Formula.conjuncts_list_of region) ~f:rows_of))
  with exn when not (Common.Timer.is_async exn) -> None

(* Whether the relation [region] between the integer or real states [xs] and
   [ys] (the upper and the lower visit of a chain pair, same length) has a
   linear ranking: [Some true] when Z3 finds coefficients [c] and a constant
   [c0] with [region(x, y) => c.x - c.y >= 1 /\ c.x + c0 >= 0] for all [x],
   [y] read over the rationals; [Some false] when Z3 proves there are none;
   [None] when it does not decide within [timeout_ms], when a state is of
   neither sort, or when a conjunct of the region is not a linear
   comparison.  The question is asked
   through Farkas' lemma, so it is a linear, quantifier-free query.

   A region is asked of a ranking relation [R] as [R ⊇ region], and [R] must
   be well-founded, so a region that is not well-founded makes the whole
   re-synthesis unsatisfiable and its budget is spent for nothing.  Model-based
   projection of a chain segment can drop the bound that made the play's chain
   finite -- "the state decreases by one" with no floor -- which is exactly
   such a region.  [Some false] therefore marks a region worth dropping: a
   linear ranking is the complete test for well-foundedness of a conjunction
   of linear constraints over the rationals (Podelski and Rybalchenko, "A
   complete method for the synthesis of linear ranking functions", VMCAI
   2004), and over the integers it is sufficient only, so dropping on
   [Some false] can drop a region with a non-linear or lexicographic ranking.
   That costs at most a region, never soundness, since regions only add
   demands to the ranking search and the strategy check certifies every
   answer. *)
let region_has_linear_ranking ?(timeout_ms = 1000) xs ys region =
  let open LogicOld in
  try
    match region_rows xs ys region with
    | None -> None
    | Some rows ->
          let n = List.length xs in
          let int_var () = Term.mk_var (Ident.mk_fresh_tvar ~prefix:(Some "RC_") ()) T_int.SInt in
          let cs = List.init n ~f:(fun _ -> int_var ()) in
          let l1 = List.map rows ~f:(fun _ -> int_var ()) in
          let l2 = List.map rows ~f:(fun _ -> int_var ()) in
          let dot ls col =
            T_int.mk_sum (T_int.zero ())
              (List.map2_exn ls rows ~f:(fun l (ks, _) ->
                   T_int.mk_mul (T_int.mk_int (List.nth_exn ks col)) l))
          in
          let beta ls =
            T_int.mk_sum (T_int.zero ())
              (List.map2_exn ls rows ~f:(fun l (_, b) -> T_int.mk_mul (T_int.mk_int b) l))
          in
          (* Farkas: [region => -c.x + c.y <= -1] and [region => -c.x <= c0]
             hold for a feasible region iff there are multipliers
             [l1, l2 >= 0] with [l1 . A = (-c, c)], [l1 . b <= -1] and
             [l2 . A = (-c, 0)] ([c0] then exists).  Scaling by a positive
             integer keeps every constraint, so integer unknowns are
             equisatisfiable with rational ones and the query is linear. *)
          let nonneg = List.map (l1 @ l2) ~f:(fun l -> Formula.geq l (T_int.zero ())) in
          let cols =
            List.concat
            @@ List.init n ~f:(fun j ->
                   let c = List.nth_exn cs j in
                   [
                     Formula.eq (dot l1 j) (T_int.mk_neg c);
                     Formula.eq (dot l1 (n + j)) c;
                     Formula.eq (dot l2 j) (T_int.mk_neg c);
                     Formula.eq (dot l2 (n + j)) (T_int.zero ());
                   ])
          in
          let phi =
            Formula.and_of
              ((Formula.leq (beta l1) (T_int.mk_int Z.minus_one) :: nonneg) @ cols)
          in
          match
            Z3Smt.Z3interface.check_sat ~timeout:(Some timeout_ms) ~id:None
              (get_fenv ()) [ phi ]
          with
          | `Sat _ -> Some true
          | `Unsat -> Some false
          | _ -> None
  with exn when not (Common.Timer.is_async exn) -> None

(* [region_nested_ranking ~depth xs ys region]: whether the relation [region]
   between the states [xs] (the earlier visit) and [ys] (the later one) has a
   nested ranking function of depth [depth] in the sense of Ben-Amram and
   Genaim, "On Multiphase-Linear Ranking Functions" (CAV 2017): affine
   functions [f_1 .. f_d] of one state with, for every pair [(x, y)] of the
   region read over the rationals,
     [f_d(x) >= 0]  and  [f_i(x) - f_i(y) - 1 + f_(i-1)(x) >= 0]  (i = 1..d),
   where [f_0 = 0].  At depth 1 this is the linear ranking
   [region_has_linear_ranking] asks for.

   Answers [`Ranking fs], each component its integer coefficients over the
   positions of [xs] and an integer constant; [`Infeasible] when Z3 proves no
   such functions of this depth exist (over the rationals, so the region may
   still have an integer-only or deeper ranking); [`Undecided] when the region
   cannot be read as linear rows (see [region_rows]), when [depth < 1], or
   when Z3 does not decide within [timeout_ms].

   Each implication [region => linear inequality] is asked through the affine
   form of Farkas' lemma, which is exact for a non-empty region (a region
   holds at the play's pair, so it is non-empty): one vector of non-negative
   multipliers per implication, linear in the unknown coefficients, so the
   query is one linear program.  Scaling every unknown by a positive integer
   keeps every constraint ([k (c - 1) <= k c - 1]), so integer unknowns are
   equisatisfiable with rational ones.

   What a [`Ranking] is worth: whatever the components are, the relation
   [template_order] builds from them is well-founded, so a wrong model costs
   at most a candidate that fails to cover the region.  The functions are
   only claimed to rank the region if Z3's model is right. *)
let region_nested_ranking ?(timeout_ms = 1000) ~depth xs ys region =
  let open LogicOld in
  try
    if depth < 1 then `Undecided
    else
      match region_rows xs ys region with
      | None -> `Undecided
      | Some rows ->
          let n = List.length xs in
          let fresh () = Ident.mk_fresh_tvar ~prefix:(Some "RN_") () in
          let int_var () = Term.mk_var (fresh ()) T_int.SInt in
          (* components 1..d: coefficient variables and a constant variable *)
          let comps =
            List.init depth ~f:(fun _ ->
                ( List.init n ~f:(fun _ -> (fresh (), T_int.SInt)),
                  (fresh (), T_int.SInt) ))
          in
          let var (v, s) = Term.mk_var v s in
          let zero = T_int.zero () in
          let coef i j =
            (* [c_i] at column [j], with [c_0 = 0] *)
            if i = 0 then zero else var (List.nth_exn (fst (List.nth_exn comps (i - 1))) j)
          in
          let const i =
            if i = 0 then zero else var (snd (List.nth_exn comps (i - 1)))
          in
          (* [region => a . z <= beta] through multipliers [ls >= 0] with
             [ls . A = a] and [ls . b <= beta]; [a] given per column *)
          let farkas a beta =
            let ls = List.map rows ~f:(fun _ -> int_var ()) in
            let dot col =
              T_int.mk_sum zero
                (List.map2_exn ls rows ~f:(fun l (ks, _) ->
                     T_int.mk_mul (T_int.mk_int (List.nth_exn ks col)) l))
            in
            let lb =
              T_int.mk_sum zero
                (List.map2_exn ls rows ~f:(fun l (_, b) ->
                     T_int.mk_mul (T_int.mk_int b) l))
            in
            (Formula.leq lb beta
            :: List.map ls ~f:(fun l -> Formula.geq l zero))
            @ List.init (2 * n) ~f:(fun col -> Formula.eq (dot col) (a col))
          in
          (* [f_d(x) >= 0], i.e. [-c_d . x <= c_(d,0)] *)
          let bounded =
            farkas
              (fun col -> if col < n then T_int.mk_neg (coef depth col) else zero)
              (const depth)
          in
          (* [(-c_i - c_(i-1)) . x + c_i . y <= c_(i-1,0) - 1] *)
          let steps =
            List.concat
            @@ List.init depth ~f:(fun k ->
                   let i = k + 1 in
                   farkas
                     (fun col ->
                       if col < n then
                         T_int.mk_neg (T_int.mk_add (coef i col) (coef (i - 1) col))
                       else coef i (col - n))
                     (T_int.mk_sub (const (i - 1)) (T_int.one ())))
          in
          let phi = Formula.and_of (bounded @ steps) in
          match
            Z3Smt.Z3interface.check_sat ~timeout:(Some timeout_ms) ~id:None
              (get_fenv ()) [ phi ]
          with
          | `Sat model ->
              let model = remove_dontcare model in
              let value (v, _) =
                match
                  List.find_map model ~f:(fun (x, t) ->
                      if Ident.tvar_equal x v then Some t else None)
                with
                | Some t -> (
                    match Evaluator.eval_term t with
                    | Value.Int z -> z
                    | _ -> raise Exit)
                | None -> Z.zero
              in
              `Ranking
                (List.map comps ~f:(fun (cs, c0) ->
                     (List.map cs ~f:value, value c0)))
          | `Unsat -> `Infeasible
          | _ -> `Undecided
  with exn when not (Common.Timer.is_async exn) -> `Undecided

(* [template_order xs ys fs]: the relation, between the states [xs] (the
   earlier, the copy) and [ys] (the later), of the single-piece lexicographic
   ranking over the components [fs] (each its integer coefficients over the
   state positions and an integer constant):
     OR_k [ f_k(x) >= 0 /\ f_k(x) >= f_k(y) + 1
            /\ AND_(l<k) ((f_l(x) <= -1 /\ f_l(y) <= -1) \/ f_l(x) >= f_l(y)) ]
   This is exactly the ranking template's decrease relation with one piece,
   the components as its lexicographic components and a trivially true
   discriminator, built with the same comparisons ([>= +1] for strictness),
   so it is well-founded for any [fs]: [c(t) := max(t, -1)] maps each
   disjunct to a bounded lexicographic decrease of [c . f].  It is also
   transitive (the same map makes it a strict lexicographic order on the
   images), over integer and real states alike.
   Pre: [xs] and [ys] have the length of every component's coefficients, and
   are integer or real terms.  States are read as reals when any of them is
   real (an integer state is cast), as integers otherwise.  Raises on a list
   length mismatch. *)
let template_order xs ys fs =
  let open LogicOld in
  let num_sort =
    if List.for_all (xs @ ys) ~f:(fun t -> Term.is_int_sort (Term.sort_of t))
    then T_int.SInt
    else T_real.SReal
  in
  let affine ts (cs, c0) =
    if Stdlib.( = ) num_sort T_int.SInt then
      T_int.mk_sum (T_int.mk_int c0)
        (List.map2_exn cs ts ~f:(fun c t -> T_int.mk_mul (T_int.mk_int c) t))
    else
      T_real.mk_rsum
        (T_real.mk_real (Q.of_bigint c0))
        (List.map2_exn cs ts ~f:(fun c t ->
             T_real.mk_rmul
               (T_real.mk_real (Q.of_bigint c))
               (T_irb.cast (Term.sort_of t, num_sort) t)))
  in
  let r_x = List.map fs ~f:(affine xs) and r_y = List.map fs ~f:(affine ys) in
  let zero = T_irb.zero_of num_sort in
  Formula.or_of
  @@ List.init (List.length fs) ~f:(fun k ->
         Formula.and_of
         @@ (Formula.mk_atom @@ T_irb.geq_of num_sort (List.nth_exn r_x k) zero)
            :: T_irb.gt_of num_sort (List.nth_exn r_x k) (List.nth_exn r_y k)
            :: List.init k ~f:(fun l ->
                   Formula.or_of
                     [
                       Formula.and_of
                         [
                           T_irb.gt_of num_sort zero (List.nth_exn r_x l);
                           T_irb.gt_of num_sort zero (List.nth_exn r_y l);
                         ];
                       Formula.mk_atom
                       @@ T_irb.geq_of num_sort (List.nth_exn r_x l)
                            (List.nth_exn r_y l);
                     ]))

(* [exceeds_bound b (cs, c0)]: whether the affine function's coefficients'
   absolute values sum to more than [b], or its constant's absolute value is
   above [b] -- the two measures the constraint solver's ranking template
   bounds (a sum over the coefficients, and the constant), so a function
   for which this holds is outside the template's bounds while they are
   [b]. *)
let exceeds_bound b (cs, c0) =
  Z.gt (List.fold cs ~init:Z.zero ~f:(fun acc c -> Z.add acc (Z.abs c))) b
  || Z.gt (Z.abs c0) b

(* [str_of_components fs]: the components of a nested ranking for a trace,
   each as an affine function of the state positions [x1 .. xn]. *)
let str_of_components fs =
  "("
  ^ String.concat_map_list ~sep:", " fs ~f:(fun (cs, c0) ->
        let terms =
          List.filter_mapi cs ~f:(fun j c ->
              if Z.equal c Z.zero then None
              else if Z.equal c Z.one then Some (sprintf "x%d" (j + 1))
              else Some (sprintf "%s*x%d" (Z.to_string c) (j + 1)))
        in
        let terms =
          if Z.equal c0 Z.zero && not (List.is_empty terms) then terms
          else terms @ [ Z.to_string c0 ]
        in
        String.concat ~sep:" + " terms)
  ^ ")"

(* [integer_point ~n rows]: [Some p] when the rows (over [2 n] columns)
   describe exactly the one integer point [p]: every column [col] has rows
   [z_col <= v] and [-z_col <= -v] of its own (unit coefficient, nothing
   else), and every row holds at [p]; [None] otherwise, including when the
   unit rows fix the point but another row excludes it (an empty region).

   Why it matters to [farkas_rows]: for such a region and an integer
   coefficient vector [a], the integer multipliers of Farkas' lemma prove
   [a . z <= beta] exactly when [a . p <= beta] -- one direction is the
   lemma's soundness, and for the other the multipliers [max(a_col, 0)] on
   [z_col <= p_col] and [max(-a_col, 0)] on [-z_col <= -p_col] combine to
   [a . z <= a . p].  So stating [a . p <= beta] directly leaves the
   coefficients' feasible set as it was, while a ground chain pair read as a
   region costs [2 (2 n)] multipliers and [2 n + 1] constraints per
   implication through the lemma, one inequality directly. *)
let integer_point ~n rows =
  let unit_at col sign (ks, _) =
    List.for_alli ks ~f:(fun j k ->
        if j = col then Z.equal k sign else Z.equal k Z.zero)
  in
  if List.exists rows ~f:(fun (ks, _) -> List.length ks <> 2 * n) then None
  else
    let p =
      List.init (2 * n) ~f:(fun col ->
          List.find_map rows ~f:(fun ((_, b) as row) ->
              if
                unit_at col Z.one row
                && List.exists rows ~f:(fun ((_, b') as row') ->
                       unit_at col Z.minus_one row' && Z.equal b' (Z.neg b))
              then Some b
              else None))
    in
    if List.exists p ~f:Option.is_none then None
    else
      let p = List.filter_opt p in
      if
        List.for_all rows ~f:(fun (ks, b) ->
            Z.leq (List.fold2_exn ks p ~init:Z.zero ~f:(fun acc k v -> Z.(acc + (k * v)))) b)
      then Some p
      else None

(* [farkas_rows ~n rows a beta]: linear constraints over fresh non-negative
   integer multipliers, one per row, whose satisfaction implies
   [rows => a . z <= beta] for [z = x @ y] of length [2 n], where [rows] are
   [region_rows]' inequalities [k . z <= b] and [a col] is the coefficient
   term of column [col] (a term over the caller's unknown coefficients).
   This is the affine form of Farkas' lemma: the multipliers combine the rows
   into [a . z <= lambda . b <= beta]. For fixed [a] and [beta], the
   converse on a non-empty rational region needs rational multipliers:
   [2 z <= 2] implies [z <= 1], but its multiplier is [1/2], not an integer.
   A caller's joint synthesis can recover integral witnesses by common scaling
   only when its constraints admit that scaling. Empty regions can also lack
   a certificate for a vacuous implication. Both omissions cost candidates.
   Every constraint is linear in the multipliers and
   the coefficients jointly as long as [a] and [beta] are linear.
   With [direct_points], a region that is one integer point ([integer_point])
   gets the single constraint [a . p <= beta] instead, which has the same
   solutions in the coefficients ([a] integer-valued). *)
let farkas_rows ?(direct_points = false) ~n rows a beta =
  let open LogicOld in
  match if direct_points then integer_point ~n rows else None with
  | Some p ->
      (* the region is the one integer point [p]: the implication holds
         exactly when [a . p <= beta] (see [integer_point]) *)
      [
        Formula.leq
          (T_int.mk_sum (T_int.zero ())
             (List.mapi p ~f:(fun col v -> T_int.mk_mul (T_int.mk_int v) (a col))))
          beta;
      ]
  | None ->
  let zero = T_int.zero () in
  let ls =
    List.map rows ~f:(fun _ ->
        Term.mk_var (Ident.mk_fresh_tvar ~prefix:(Some "RL_") ()) T_int.SInt)
  in
  let dot col =
    T_int.mk_sum zero
      (List.map2_exn ls rows ~f:(fun l (ks, _) ->
           T_int.mk_mul (T_int.mk_int (List.nth_exn ks col)) l))
  in
  let lb =
    T_int.mk_sum zero
      (List.map2_exn ls rows ~f:(fun l (_, b) -> T_int.mk_mul (T_int.mk_int b) l))
  in
  (Formula.leq lb beta :: List.map ls ~f:(fun l -> Formula.geq l zero))
  @ List.init (2 * n) ~f:(fun col -> Formula.eq (dot col) (a col))

(* [int_model ~timeout_ms phis]: a model of the conjunction [phis] read as a
   function from an integer variable to its value ([0] for a variable the
   model leaves out, which Z3 does only for a variable whose value does not
   matter); [None] when Z3 answers anything but [sat] within [timeout_ms] or
   a value is not an integer. *)
let int_model ~timeout_ms phis =
  let open LogicOld in
  match
    Z3Smt.Z3interface.check_sat ~timeout:(Some timeout_ms) ~id:None
      (get_fenv ()) [ Formula.and_of phis ]
  with
  | `Sat model -> (
      let model = remove_dontcare model in
      try
        let tbl =
          List.map model ~f:(fun (x, t) ->
              match Evaluator.eval_term t with
              | Value.Int z -> (x, z)
              | _ -> raise Exit)
        in
        Some
          (fun v ->
            Option.value ~default:Z.zero
              (List.find_map tbl ~f:(fun (x, z) ->
                   if Ident.tvar_equal x v then Some z else None)))
      with Exit -> None)
  | _ -> None

(* [lex_ranking ~depth ~n regions]: affine functions [f_1 .. f_k] of one state
   ([k <= depth]) such that every region of [regions] (each given as
   [region_rows] over a copy and a state of [n] positions) is ranked by one
   component in the lexicographic sense: for some [i], [f_i(x) >= 0] and
   [f_i(x) >= f_i(y) + 1] on the whole region, and [f_l(x) >= f_l(y)] on the
   whole region for every [l < i].  Each component is its integer
   coefficients over the positions and an integer constant.

   Built level by level, as the greedy construction of lexicographic linear
   ranking functions over a set of transition polyhedra does (the scheme of
   Alias, Darte, Feautrier and Gonnord, SAS 2010, and of Ben-Amram and Genaim's
   synthesis of such functions; both *unverified* as sources here): a level
   asks for one affine function that does not increase on any region still
   to be ranked, and that decreases by at least 1 from a value at least 0 on
   as many of them as it can; those leave, and the next level ranks the
   rest.  "As many as it can" is approximated greedily -- first all of them
   in one question, then the regions one at a time in their given order,
   each kept when it can be added to the ones kept so far -- so the set a
   level takes is maximal, not necessarily maximum.  Each question is one
   linear query through [farkas_rows]; integer unknowns are equisatisfiable
   with rational ones, since scaling every unknown by a positive integer
   keeps every constraint.  With [coef_bound = b] every coefficient (not the
   constant) is also held within [-b, b], which makes each question an
   integer program and prefers components over few positions: where the
   regions are slices of a loop whose single linear ranking needs a
   coefficient growing with the slices (x1 + k x3 for growing k), the
   bounded construction finds the lexicographic order (x3, x1) the growth
   tends to.

   [None] when some level ranks no region, when [depth] levels do not
   suffice, when a region's rows do not have [2 n] columns, or when a
   question raises.  An undecided question is read as "no", which can only
   lose a candidate.  At most [depth * (m + 1)] questions are asked for [m]
   regions.

   Two options restrict the construction to or past its first question, the
   one that asks a single component to rank every region at once: with
   [first_ask_only] only that question is asked, and the answer is the one
   component or [None]; with [skip_first_ask] that question is taken as
   answered "no" and not asked, for a caller that has just asked it (with
   the same [coef_bound]), so the rest of the construction is asked exactly
   as it would be after a "no".

   [direct_points] is [farkas_rows]': a region that is one integer point
   (a ground chain pair) is asked by one inequality per implication, with
   the same answers.

   What an answer is worth: whatever the components are, [template_order]
   on them is well-founded, so a wrong model costs at most a candidate that
   fails to contain a region; the caller checks containment independently. *)
let lex_ranking ?(timeout_ms = 1000) ?coef_bound ?(skip_first_ask = false)
    ?(first_ask_only = false) ?(direct_points = false) ~depth ~n regions =
  let farkas_rows = farkas_rows ~direct_points in
  let open LogicOld in
  Common.PhaseTime.with_phase "lex-ranking" @@ fun () ->
  try
    if
      depth < 1
      || List.exists regions
           ~f:(List.exists ~f:(fun (ks, _) -> List.length ks <> 2 * n))
    then None
    else
      let zero = T_int.zero () in
      let rec level k remaining acc =
        if List.is_empty remaining then Some (List.rev acc)
        else if k > depth then None
        else
          let fresh () = Ident.mk_fresh_tvar ~prefix:(Some "RX_") () in
          let cs = List.init n ~f:(fun _ -> fresh ()) and c0 = fresh () in
          let c j = Term.mk_var (List.nth_exn cs j) T_int.SInt in
          (* [-c . x + c . y], the coefficients of [f(y) - f(x)] *)
          let delta col = if col < n then T_int.mk_neg (c col) else c (col - n) in
          let nonincreasing (_, rows) = farkas_rows ~n rows delta zero in
          let strict (_, rows) =
            farkas_rows ~n rows delta (T_int.mk_int Z.minus_one)
            @ farkas_rows ~n rows
                (fun col -> if col < n then T_int.mk_neg (c col) else zero)
                (Term.mk_var c0 T_int.SInt)
          in
          let bounds =
            match coef_bound with
            | None -> []
            | Some b ->
                List.concat_map cs ~f:(fun v ->
                    let t = Term.mk_var v T_int.SInt in
                    [ Formula.leq t (T_int.mk_int b); Formula.geq t (T_int.mk_int (Z.neg b)) ])
          in
          let base =
            Common.PhaseTime.with_phase "lp-build" (fun () ->
                bounds @ List.concat_map remaining ~f:nonincreasing)
          in
          let ask ranked =
            let phis =
              Common.PhaseTime.with_phase "lp-build" (fun () ->
                  base @ List.concat_map ranked ~f:strict)
            in
            Common.PhaseTime.with_phase "lp-ask" (fun () ->
                int_model ~timeout_ms phis)
          in
          let component m = (List.map cs ~f:m, m c0) in
          let first =
            if k = 1 && skip_first_ask then None else ask remaining
          in
          match first with
          | Some m -> Some (List.rev (component m :: acc))
          | None when k = 1 && first_ask_only -> None
          | None -> (
              let ranked, model =
                List.fold remaining ~init:([], None) ~f:(fun (s, m) r ->
                    match ask (r :: s) with
                    | Some m' -> (r :: s, Some m')
                    | None -> (s, m))
              in
              match model with
              | None -> None
              | Some m ->
                  level (k + 1)
                    (List.filter remaining ~f:(fun (i, _) ->
                         not (List.exists ranked ~f:(fun (j, _) -> i = j))))
                    (component m :: acc))
      in
      level 1 (List.mapi regions ~f:(fun i r -> (i, r))) []
  with exn when not (Common.Timer.is_async exn) -> None

(* [fixed_value rows col]: [Some v] when [rows] contain [z_col <= v] and
   [-z_col <= -v] as rows of their own, i.e. the region fixes the position
   [col] to [v] syntactically; [None] otherwise (the region may still fix it
   through a combination of rows). *)
let fixed_value rows col =
  let unit_at sign (ks, _) =
    List.for_alli ks ~f:(fun j k ->
        if j = col then Z.equal k sign else Z.equal k Z.zero)
  in
  List.find_map rows ~f:(fun ((_, b) as row) ->
      if
        unit_at Z.one row
        && List.exists rows ~f:(fun ((_, b') as row') ->
               unit_at Z.minus_one row' && Z.equal b' (Z.neg b))
      then Some b
      else None)

(* [piecewise_ranking ~n ~is_int regions]: a ranking with two pieces split on
   one integer position [p] of the state at a threshold [t] -- the piece
   [z_p <= t] ranked by an affine [f_1], the piece [z_p >= t + 1] by an
   affine [f_2] -- such that for every region (as [region_rows] over a copy
   and a state of [n] positions) and every piece [j] the later state may be
   in, with [i] the piece of the earlier state:
     [f_i(x) >= 0  /\  f_i(x) >= f_j(y) + 1]  on the region within piece [j].
   Only a position every region fixes syntactically at the earlier state
   ([fixed_value]) and that [is_int] accepts is split on, so that the
   earlier piece of each region is known and the two pieces cover every
   integer value; the thresholds tried are the values the regions fix, at
   both states, in increasing order, all but the largest.  One linear query
   per position and threshold, through [farkas_rows] ([direct_points] as
   there).

   Answers [Some (p, t, f_1, f_2)] for the first that is feasible; [None]
   otherwise, when a region's rows do not have [2 n] columns, or when a
   question raises.

   What an answer is worth: [template_order_pieces] on the two pieces is an
   instance of the ranking template with two pieces, one lexicographic
   component each and the discriminators [t - z_p >= 0] and
   [z_p - t - 1 >= 0], so it is well-founded whatever the functions are;
   the caller checks containment independently. *)
let piecewise_ranking ?(timeout_ms = 1000) ?(direct_points = false) ~n ~is_int
    regions =
  let farkas_rows = farkas_rows ~direct_points in
  let open LogicOld in
  try
    if
      List.is_empty regions
      || List.exists regions
           ~f:(List.exists ~f:(fun (ks, _) -> List.length ks <> 2 * n))
    then None
    else
      let zero = T_int.zero () in
      let positions =
        List.filter (List.init n ~f:Fn.id) ~f:(fun p ->
            is_int p
            && List.for_all regions ~f:(fun rows ->
                   Option.is_some (fixed_value rows p)))
      in
      List.find_map positions ~f:(fun p ->
          let values =
            List.concat_map regions ~f:(fun rows ->
                List.filter_opt [ fixed_value rows p; fixed_value rows (n + p) ])
            |> List.dedup_and_sort ~compare:Z.compare
          in
          let thresholds = List.drop_last values |> Option.value ~default:[] in
          List.find_map thresholds ~f:(fun t ->
              let piece v = if Z.leq v t then 0 else 1 in
              let fresh () = Ident.mk_fresh_tvar ~prefix:(Some "RP_") () in
              let comps =
                List.init 2 ~f:(fun _ ->
                    (List.init n ~f:(fun _ -> fresh ()), fresh ()))
              in
              let c i j =
                Term.mk_var (List.nth_exn (fst (List.nth_exn comps i)) j) T_int.SInt
              in
              let k i = Term.mk_var (snd (List.nth_exn comps i)) T_int.SInt in
              (* the later state in piece [j], as a row over [z] *)
              let unit sign =
                List.init (2 * n) ~f:(fun col ->
                    if col = n + p then sign else Z.zero)
              in
              let in_piece j =
                if j = 0 then (unit Z.one, t) else (unit Z.minus_one, Z.(neg (t + one)))
              in
              let constraints =
                List.concat_map regions ~f:(fun rows ->
                    let i = piece (Option.value_exn (fixed_value rows p)) in
                    List.concat_map [ 0; 1 ] ~f:(fun j ->
                        match fixed_value rows (n + p) with
                        | Some v when piece v <> j -> []
                        | _ ->
                            let rows = rows @ [ in_piece j ] in
                            farkas_rows ~n rows
                              (fun col ->
                                if col < n then T_int.mk_neg (c i col) else zero)
                              (k i)
                            @ farkas_rows ~n rows
                                (fun col ->
                                  if col < n then T_int.mk_neg (c i col)
                                  else c j (col - n))
                                (T_int.mk_sub
                                   (T_int.mk_sub (k i) (k j))
                                   (T_int.one ()))))
              in
              match int_model ~timeout_ms constraints with
              | None -> None
              | Some m ->
                  let comp (cs, c0) = (List.map cs ~f:m, m c0) in
                  Some
                    ( p,
                      t,
                      comp (List.nth_exn comps 0),
                      comp (List.nth_exn comps 1) )))
  with exn when not (Common.Timer.is_async exn) -> None

(* [template_order_pieces xs ys pieces]: the ranking template's decrease
   relation over pieces [(disc, fs)], each a discriminator [disc] (a list of
   affine atoms [cs . z + c0 >= 0] over one state, read as their
   conjunction) and lexicographic components [fs] (all pieces with the same
   number), between the earlier state [xs] and the later [ys]:
     (OR_j D_j(y)) /\ OR_i [ D_i(x) /\ AND_j (D_j(y) => ldec(i, j)) ]
     ldec(i, j) = OR_k [ r_ik(x) >= 0 /\ r_ik(x) >= r_jk(y) + 1
                         /\ AND_(l<k) ((r_il(x) <= -1 /\ r_jl(y) <= -1)
                                       \/ r_il(x) >= r_jl(y)) ]
   which is the template's instance with these discriminators, components
   and selections.  It is well-founded for any discriminators and
   components: along a descending chain, map each state to the clamped
   components [max(r, -1)] of a piece it is in; each step then decreases
   that vector in a bounded lexicographic order.  It is also transitive,
   like one piece: [ldec(i, j)] is that order between piece [i]'s vector at
   [x] and piece [j]'s at [y], it is asked of every piece holding at [y],
   and the order is transitive, so a piece of [x] above every piece of [y],
   and a piece of [y] above every piece of [z], put the first above every
   piece of [z].  Same sort conventions and preconditions as
   [template_order]; raises on a length mismatch or pieces of different
   component counts. *)
let template_order_pieces xs ys pieces =
  let open LogicOld in
  let num_sort =
    if List.for_all (xs @ ys) ~f:(fun t -> Term.is_int_sort (Term.sort_of t))
    then T_int.SInt
    else T_real.SReal
  in
  let affine ts (cs, c0) =
    if Stdlib.( = ) num_sort T_int.SInt then
      T_int.mk_sum (T_int.mk_int c0)
        (List.map2_exn cs ts ~f:(fun c t -> T_int.mk_mul (T_int.mk_int c) t))
    else
      T_real.mk_rsum
        (T_real.mk_real (Q.of_bigint c0))
        (List.map2_exn cs ts ~f:(fun c t ->
             T_real.mk_rmul
               (T_real.mk_real (Q.of_bigint c))
               (T_irb.cast (Term.sort_of t, num_sort) t)))
  in
  let zero = T_irb.zero_of num_sort in
  let disc ts d =
    Formula.and_of
      (List.map d ~f:(fun a ->
           Formula.mk_atom @@ T_irb.geq_of num_sort (affine ts a) zero))
  in
  let nl =
    match pieces with
    | [] -> 0
    | (_, fs) :: rest ->
        let nl = List.length fs in
        if List.exists rest ~f:(fun (_, fs') -> List.length fs' <> nl) then
          failwith "template_order_pieces: pieces of different lengths"
        else nl
  in
  let ldec (_, fi) (_, fj) =
    let rx = List.map fi ~f:(affine xs) and ry = List.map fj ~f:(affine ys) in
    Formula.or_of
    @@ List.init nl ~f:(fun k ->
           Formula.and_of
           @@ (Formula.mk_atom @@ T_irb.geq_of num_sort (List.nth_exn rx k) zero)
              :: T_irb.gt_of num_sort (List.nth_exn rx k) (List.nth_exn ry k)
              :: List.init k ~f:(fun l ->
                     Formula.or_of
                       [
                         Formula.and_of
                           [
                             T_irb.gt_of num_sort zero (List.nth_exn rx l);
                             T_irb.gt_of num_sort zero (List.nth_exn ry l);
                           ];
                         Formula.mk_atom
                         @@ T_irb.geq_of num_sort (List.nth_exn rx l)
                              (List.nth_exn ry l);
                       ]))
  in
  Formula.and_of
    [
      Formula.or_of (List.map pieces ~f:(fun (d, _) -> disc ys d));
      Formula.or_of
        (List.map pieces ~f:(fun pi ->
             Formula.and_of
               (disc xs (fst pi)
               :: List.map pieces ~f:(fun pj ->
                      Formula.mk_imply (disc ys (fst pj)) (ldec pi pj)))));
    ]

(* [two_pieces ~n (p, t, f1, f2)]: the pieces of [piecewise_ranking]'s answer
   for [template_order_pieces]: [t - z_p >= 0] ranked by [f1],
   [z_p - t - 1 >= 0] by [f2], over states of [n] positions. *)
let two_pieces ~n (p, t, f1, f2) =
  let unit sign = List.init n ~f:(fun j -> if j = p then sign else Z.zero) in
  [ ([ (unit Z.minus_one, t) ], [ f1 ]); ([ (unit Z.one, Z.(neg (t + one))) ], [ f2 ]) ]

(* [str_of_two_pieces (p, t, f1, f2)]: a piecewise ranking for a trace. *)
let str_of_two_pieces (p, t, f1, f2) =
  sprintf "x%d <= %s ? %s : %s" (p + 1) (Z.to_string t)
    (str_of_components [ f1 ]) (str_of_components [ f2 ])
