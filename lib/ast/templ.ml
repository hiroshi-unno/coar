(* Solution templates: for each kind of unknown, a formula or term over the
   unknown's parameters and fresh template parameters, plus constraints that
   bound those parameters.  A model of the template parameters instantiates
   the template to a candidate solution, so the hypothesis space is the
   template's shape (disjuncts, conjuncts, pieces, degree) times its
   vocabulary (the qualifiers and terms it is offered); both are chosen by
   the caller.

   A qualifier enters a template through a hole: each qualifier [q] gets an
   integer key [k], read as [(k > 0 => q) /\ (k < 0 => not q)] -- [q], its
   negation, or nothing when [k = 0] ([gen_from_qualifiers]).  The families
   here are, in order: functional unknowns ([gen_fun] and its per-sort
   generators, an [ite] tree of affine or selected terms), ordinary
   predicates as a bounded DNF of affine atoms and holes ([gen_dnf]),
   functional and total predicates built from a function template, the
   existence demand of an [NE] predicate, admissible and integrable
   predicates, well-founded relations (and their non-terminating and parity
   variants) as a piecewise lexicographic ranking function whose
   uninstantiated certificate is returned beside the template, and
   quantitative (real-valued) templates for the fixpoint-logic solvers.

   A generator that has no template for an unknown's sort raises
   [No_function_template] rather than returning a weaker one; the template
   modules report it as incompleteness, never as a refutation.  Template
   parameters are drawn from the global fresh-name counter. *)
open Core
open Common.Ext
open Common.Util
open Common.Combinator
open LogicOld

let avoid_ite_const = false
let avoid_ite_coeffs = false

let gen_params_0d sort size =
  Array.init size ~f:(fun i ->
      Term.mk_var
        (Ident.mk_fresh_parameter ())
        (if i = 0 && Term.is_bv_sort sort then sort else T_int.SInt))

let gen_params_1d sort d1 size =
  Array.init d1 ~f:(fun _ -> gen_params_0d sort size)

let gen_params_2d sort d1 d2 size =
  Array.init d1 ~f:(fun _ -> gen_params_1d sort d2 size)

let gen_params_2d_flex sort d1 shp size =
  Array.init d1 ~f:(fun i -> gen_params_1d sort (List.nth_exn shp i) size)

let gen_params_2d_flex_variant sort d1 shp size =
  Array.init (max 1 d1) ~f:(fun i ->
      gen_params_1d sort (if d1 >= 1 then List.nth_exn shp i else 1) size)

let gen_params_3d_flex sort d1 d2 shp size =
  Array.init d1 ~f:(fun _ -> gen_params_2d_flex sort d2 shp size)

let mk_const_bounds t lb ub seeds =
  if T_bv.is_sbv t then
    Evaluator.simplify @@ Formula.or_of
    @@ List.map (Set.to_list seeds) ~f:(fun n ->
        if
          Z.Compare.(n = Z.zero)
          && Option.for_all lb ~f:(fun n -> Z.Compare.(n >= Z.zero))
          && Option.for_all ub ~f:(fun n -> Z.Compare.(n >= Z.zero))
        then
          let size =
            match Term.sort_of t with
            | T_bv.SBV size -> size
            | _ -> assert false
          in
          let signed =
            Some true
            (*ToDo*)
          in
          Formula.of_bool_term
          @@ T_bool.mk_if_then_else
               (T_bool.of_formula @@ Formula.mk_atom
               @@ T_bv.mk_bvgeq ~size ~signed t (T_bv.mk_bvnum ~size Z.zero))
               (T_bool.of_formula @@ Formula.and_of
               @@ Formula.mk_range_bv_opt ~size ~signed t lb ub)
               (T_bool.of_formula @@ Formula.and_of
               @@ Formula.mk_range_bv_opt ~size ~signed (T_bv.mk_bvneg ~size t)
                    lb ub)
        else
          let t = T_irb.cast (Term.sort_of t, T_int.SInt) t in
          let norm = T_int.mk_abs @@ T_int.mk_sub t (T_int.mk_int n) in
          Formula.and_of @@ Formula.mk_range_opt norm lb ub)
  else
    let t = T_irb.cast (Term.sort_of t, T_int.SInt) t in
    Evaluator.simplify @@ Formula.or_of
    @@ List.map (Set.to_list seeds) ~f:(fun n ->
        if
          avoid_ite_const
          && Option.for_all lb ~f:(fun n -> Z.Compare.(n >= Z.zero))
          && Option.for_all ub ~f:(fun n -> Z.Compare.(n >= Z.zero))
        then
          let nt = T_int.mk_int n in
          Formula.mk_or
            (Formula.and_of @@ Formula.mk_range_opt (T_int.mk_sub t nt) lb ub)
            (Formula.and_of @@ Formula.mk_range_opt (T_int.mk_sub nt t) lb ub)
        else
          let norm = T_int.mk_abs @@ T_int.mk_sub t (T_int.mk_int n) in
          Formula.and_of @@ Formula.mk_range_opt norm lb ub)

let mk_const_bounds_real t lb ub seeds =
  let t = T_irb.cast (Term.sort_of t, T_real.SReal) t in
  Evaluator.simplify @@ Formula.or_of
  @@ List.map (Set.to_list seeds) ~f:(fun n ->
      if
        avoid_ite_const
        && Option.for_all lb ~f:(fun n -> Q.(n >= zero))
        && Option.for_all ub ~f:(fun n -> Q.(n >= zero))
      then
        let nt = T_real.mk_real n in
        Formula.mk_or
          (Formula.and_of
          @@ Formula.mk_range_real_opt (T_real.mk_rsub t nt) lb ub)
          (Formula.and_of
          @@ Formula.mk_range_real_opt (T_real.mk_rsub nt t) lb ub)
      else
        let norm = T_real.mk_rabs @@ T_real.mk_rsub t (T_real.mk_real n) in
        Formula.and_of @@ Formula.mk_range_real_opt norm lb ub)

(** The norm of a coefficient vector that the bounds of a template's
    coefficients constrain ([mk_coeffs_bounds]): [L1] the sum of absolute
    values, [L2_squared] the sum of squares.  A configuration states it for
    the well-foundedness templates (their ranking functions' coefficients);
    every other template bounds by [L1]. *)
type norm_type = L1 | L2_squared [@@deriving yojson]

(* [l1_box_of cs ub] is the box [-ub <= c_i <= ub] on each integer
   coefficient of [cs] when there are at least [l1_box_min] of them, and
   nothing otherwise.  [mk_coeffs_bounds ~l1_box:true] conjoins it to the L1
   bound [|c_1| + ... + |c_n| <= ub], which implies it: the conjunction has
   exactly the models of the sum alone.
   Why the box: a function template over a few hundred candidate terms (the
   integer result of a functional unknown whose parameters are many
   sequences and records) bounds that many coefficients in one sum, and Z3
   (5.1.0, also 5.3.2 and the nightly of 2026-11-10) did not decide
   [|c_1| + ... + |c_n| <= 1] alone within 20 s for n from 140 to 266 -- a
   question the all-zero vector answers -- while with the box it answered every
   n from 20 to 266 in under 1.6 s over three random seeds.  Unanswered, that
   query is the template synthesis's first, asked before any example, and a
   run spends its whole budget re-asking it with doubled timeouts.  Below
   [l1_box_min] the sum alone was answered within a second, and the box is
   left out so that small templates ask the question they always asked. *)
let l1_box_min = 64

let l1_box_of cs ub =
  if List.length cs < l1_box_min then []
  else (
    Common.PhaseTime.event "l1-coefficient-box";
    List.concat_map cs ~f:(fun c ->
        [ Formula.leq c (T_int.mk_int ub); Formula.geq c (T_int.mk_int (Z.neg ub)) ]))

(* [l1_split]: state the L1 bound over the signed parts of each coefficient,
   [c_i = p_i - n_i] with [p_i, n_i >= 0] and [p_1 + n_1 + ... <= ub], instead
   of over if-then-else absolute values -- the branch below that
   [avoid_ite_coeffs] selects for every L1 bound, here selected per call and
   only where the rewrite is exact and was measured to matter: an L1 bound with
   an upper bound and no lower bound, over at least [l1_split_min]
   coefficients (by default [l1_box_min]).
   Exact there, whatever the upper bound and however many coefficients: the
   parts' sum bounds [|c_i|] from above, and [p_i = max(c_i, 0)],
   [n_i = max(-c_i, 0)] attain it, so the coefficients satisfying
   the split bound are exactly those satisfying the sum of absolute values (the
   parts are template parameters of their own, returned in the first
   component, and no template term reads them).  Not exact with a LOWER bound
   ([p_i = n_i = 1] makes the parts' sum 2 at [c_i = 0]), which is why a call
   with one keeps the absolute values, and so does a coefficient that is not an
   integer variable.
   Why: with a few hundred coefficients, a synthesis question holding the
   absolute-value sum and example constraints over the same coefficients was
   heavy-tailed in Z3 5.1.0 -- 4 of 18 such questions (six questions of one
   run, three seeds, 20 s) answered -- while the same questions with the
   split bound answered 14 of 18; the question with the bound alone answered
   in under 0.7 s at every seed, where the absolute values did not answer in
   20 s.
   Why a size threshold at all: below [l1_box_min] coefficients the bound alone
   was answered within a second, so by default a small template keeps the
   question it always asked.  That measurement was of the bound alone; with
   example constraints over the same coefficients, smaller sums can be slow
   too: replaying the synthesis questions of two relational Horn problems
   (function templates with sums of 49 and 73 coefficients at a bound of 1;
   Z3 5.1.0, three rounds each), the absolute-value form took up to about 10 s
   a question and the split form of every sum up to about 2 s.  So
   [l1_split_min] lets a configuration split smaller sums; since the split is
   exact at every size, the threshold chooses only how the question is
   stated, never its answer.
   Contract: [l1_split_min] is any integer (values of 1 or less split every
   eligible sum, the empty one included); the returned formula, with the
   returned parameters existentially quantified, has the same models over the
   coefficients [ts] whichever branch is taken.
   Counters: "l1-coefficient-split" for each sum stated over signed parts, and
   "l1-coefficient-split-below-min" for each sum that would have been split but
   for [l1_split_min], so that a run says how many sums the threshold kept. *)
let mk_coeffs_bounds ?(l1_box = false) ?(l1_split = false)
    ?(l1_split_min = l1_box_min) norm_type ts lb ub be =
  let split_eligible =
    l1_split
    && (match (norm_type, lb, ub) with
       | L1, None, Some _ -> true
       | _ -> false)
    && List.for_all ts ~f:(fun t -> Term.is_var t && T_int.is_sint t)
  in
  let split_here = split_eligible && List.length ts >= l1_split_min in
  if split_here then Common.PhaseTime.event "l1-coefficient-split"
  else if split_eligible then
    Common.PhaseTime.event "l1-coefficient-split-below-min";
  if
    (avoid_ite_coeffs || split_here)
    && match norm_type with L1 -> true | L2_squared -> false
  then (* ToDO: support bitvectors *)
    let xps, xns =
      List.unzip
      @@ List.map ts ~f:(fun t ->
          let xp, xn =
            if Term.is_var t then
              let (Ident.Tvar x, _), _ = Term.let_var t in
              ( Ident.Tvar (x ^ "#pos" (*ToDo*)),
                Ident.Tvar (x ^ "#neg" (*ToDo*)) )
            else (Ident.mk_fresh_tvar (), Ident.mk_fresh_tvar ())
          in
          ((xp, T_int.SInt), (xn, T_int.SInt)))
    in
    let tps = Term.of_sort_env xps in
    let tns = Term.of_sort_env xns in
    let ts' = List.map2_exn tps tns ~f:T_int.mk_sub in
    let norm = T_int.mk_sum (T_int.zero ()) (tps @ tns) in
    ( Set.Poly.of_list (xps @ xns),
      Evaluator.simplify @@ Formula.and_of
      @@ List.map (tps @ tns) ~f:(Fn.flip Formula.geq (T_int.zero ()))
      @ List.map2_exn ts ts' ~f:Formula.eq
      @ Formula.mk_range_opt norm lb ub
      @
      match (be, ub) with
      | None, Some ub when l1_box -> l1_box_of ts ub
      | None, _ -> []
      | Some be, _ ->
          List.concat_map ts' ~f:(fun t -> Formula.mk_range t (Z.neg be) be) )
  else
    let ts =
      List.map ts ~f:(fun t -> T_irb.cast (Term.sort_of t, T_int.SInt) t)
    in
    let norm =
      match norm_type with
      | L1 -> T_int.l1_norm ts
      | L2_squared -> T_int.l2_norm_sq ts
    in
    ( Set.Poly.empty,
      Evaluator.simplify @@ Formula.and_of
      @@ Formula.mk_range_opt norm lb ub
      @
      match (be, norm_type, ub) with
      | Some be, _, _ ->
          List.concat_map ts ~f:(fun t -> Formula.mk_range t (Z.neg be) be)
      | None, L1, Some ub when l1_box -> l1_box_of ts ub
      | None, _, _ -> [] )

let mk_coeffs_bounds_of_real norm_type ts lb ub be =
  if avoid_ite_coeffs && (match norm_type with L1 -> true | L2_squared -> false)
  then
    let xps, xns =
      List.unzip
      @@ List.map ts ~f:(fun t ->
          let xp, xn =
            if Term.is_var t then
              let (Ident.Tvar x, _), _ = Term.let_var t in
              ( Ident.Tvar (x ^ "#pos" (*ToDo*)),
                Ident.Tvar (x ^ "#neg" (*ToDo*)) )
            else (Ident.mk_fresh_tvar (), Ident.mk_fresh_tvar ())
          in
          ((xp, T_real.SReal), (xn, T_real.SReal)))
    in
    let tps = Term.of_sort_env xps in
    let tns = Term.of_sort_env xns in
    let ts' = List.map2_exn tps tns ~f:T_real.mk_rsub in
    let norm = T_real.mk_rsum (T_real.rzero ()) (tps @ tns) in
    ( Set.Poly.of_list (xps @ xns),
      Evaluator.simplify @@ Formula.and_of
      @@ List.map (tps @ tns) ~f:(Fn.flip Formula.geq (T_real.rzero ()))
      @ List.map2_exn ts ts' ~f:Formula.eq
      @ Formula.mk_range_real_opt norm lb ub
      @
      match be with
      | None -> []
      | Some be ->
          List.concat_map ts' ~f:(fun t ->
              Formula.mk_range_real t (Q.neg be) be) )
  else
    let ts =
      List.map ts ~f:(fun t -> T_irb.cast (Term.sort_of t, T_real.SReal) t)
    in
    let norm =
      match norm_type with
      | L1 -> T_real.l1_norm ts
      | L2_squared -> T_real.l2_norm_sq ts
    in
    ( Set.Poly.empty,
      Evaluator.simplify @@ Formula.and_of
      @@ Formula.mk_range_real_opt norm lb ub
      @
      match be with
      | None -> []
      | Some be ->
          List.concat_map ts ~f:(fun t -> Formula.mk_range_real t (Q.neg be) be)
    )

let quals_over quals params =
  let vs = Set.Poly.of_list @@ List.map ~f:fst params in
  List.filter quals ~f:(fun q -> Set.is_subset (Formula.tvs_of q) ~of_:vs)

let quals_over_set quals params =
  let vs = Set.Poly.of_list @@ List.map ~f:fst params in
  Set.filter quals ~f:(fun q -> Set.is_subset (Formula.tvs_of q) ~of_:vs)

let terms_over terms params =
  let vs = Set.Poly.of_list @@ List.map ~f:fst params in
  List.filter terms ~f:(fun t -> Set.is_subset (Term.tvs_of t) ~of_:vs)

let terms_over_set terms params =
  let vs = Set.Poly.of_list @@ List.map ~f:fst params in
  Set.filter terms ~f:(fun t -> Set.is_subset (Term.tvs_of t) ~of_:vs)

type hole_qualifiers_map_elem = (Ident.tvar * (sort_env_list * Formula.t)) list
type hole_qualifiers_map = (Ident.tvar * hole_qualifiers_map_elem) list

(* The map above written out in full: every hole, every qualifier, every
   parameter with its sort.  Nothing calls it -- it is here because the shape
   of this structure is otherwise written down nowhere, and a reader holding
   a value of it has no other way to see one. *)
let _dump_hole_qualifiers_map (m : hole_qualifiers_map) =
  List.iter m ~f:(fun (hole, quals) ->
      print_endline (sprintf "hole: %s" (Ident.name_of_tvar hole));
      List.iter quals ~f:(fun (param, (senv_list, phi)) ->
          print_endline
            (sprintf "  %s: %s" (Ident.name_of_tvar param)
               (Formula.str_of phi));
          List.iter senv_list ~f:(fun (tvar, sort) ->
              print_endline
                (sprintf "    %s : %s" (Ident.name_of_tvar tvar)
                   (Term.str_of_sort sort)))))

let mk_pvar_app name params =
  Formula.mk_atom @@ Atom.pvar_app_of_senv (Ident.Pvar name) params

let gen_hole_for_qualifiers ~print ?(qds = None) (params, quals) =
  let hole = Ident.mk_fresh_tvar ~prefix:(Some "hole") () in
  if List.is_empty quals then (Set.Poly.empty, [], hole)
  else
    let qds =
      match qds with
      | Some qds -> qds
      | None -> gen_params_0d T_int.SInt (List.length quals)
    in
    let templ_params, templ_param_qual_map =
      List.unzip
      @@ List.mapi quals ~f:(fun i qual ->
          let (templ_param, sort), _ =
            try Term.let_var qds.(i)
            with exn_ when not (Common.Timer.is_async exn_) -> failwith (sprintf "qds.(%d) not defined" i)
          in
          print
          @@ lazy
               (sprintf "%s |-> %s"
                  (Ident.name_of_tvar templ_param)
                  (Formula.str_of qual));
          ((templ_param, sort), (templ_param, (params, qual))))
    in
    ( Set.Poly.of_list templ_params,
      (templ_param_qual_map : hole_qualifiers_map_elem),
      hole )

let qual_env_of_hole_map (hole_qualifiers_map : hole_qualifiers_map) =
  List.map hole_qualifiers_map ~f:(fun (_, quals) ->
      List.fold quals ~init:Map.Poly.empty ~f:(fun acc (var, (_, phi)) ->
          try Map.Poly.add_exn acc ~key:phi ~data:var
          with exn_ when not (Common.Timer.is_async exn_) ->
            failwith
            @@ sprintf "Duplicate qualifier in qual_env_of_hole_map: %s"
                 (Formula.str_of phi)
            ^ sprintf " (vars: %s and %s)" (Ident.name_of_tvar var)
                (Ident.name_of_tvar (Map.Poly.find_exn acc phi))))

(** Templates for conjunctive boolean combination of qualifiers *)

let gen_from_qualifiers (params, quals) =
  Logic.Term.mk_lambda params
  @@ Logic.ExtTerm.of_old_formula @@ Formula.and_of
  @@ List.concat_map quals ~f:(fun (templ_param, (_, params', qual)) ->
      let qual = Formula.rename (ren_of_sort_env_list params' params) qual in
      let key = Term.mk_var templ_param T_int.SInt in
      let pos = Formula.(mk_imply (gt key (T_int.zero ())) qual) in
      let neg = Formula.(mk_imply (lt key (T_int.zero ())) (mk_neg qual)) in
      [ pos; neg ])

(* [drop_zero_key_quals ~value_of quals] keeps the qualifiers whose
   template parameter is not given the integer literal 0 by [value_of].
   Why: in [gen_from_qualifiers] a qualifier contributes
   [(k > 0 => q) /\ (k < 0 => not q)], which is [true] once [k] is 0, so a
   template instantiated at a model is the same formula with or without those
   conjuncts.  Building them anyway costs a renaming and a conversion of every
   qualifier per hole, and on a predicate with thousands of qualifiers, almost
   all of whose parameters a model sets to 0, that transient allocation is
   what took a process from 0.6 GB to 3.4 GB in one candidate.
   Contract: the result is a sub-list of [quals] in the same order; a
   qualifier whose parameter [value_of] does not map to a literal (no value,
   a non-literal term) is kept. *)
let drop_zero_key_quals ~(value_of : Ident.tvar -> Logic.term option) quals =
  List.filter quals ~f:(fun (templ_param, _) ->
      match value_of templ_param with
      | Some (Logic.Con (Logic.IntTerm.Int z, _)) -> not (Z.equal z Z.zero)
      | _ -> true)

(** Templates for function variables *)

type templ_func = {
  templ_params : Logic.sort_env_map;
  hole_quals_map : hole_qualifiers_map;
  func : Term.t;
  expr_selectors_bounds : Formula.t;
  expr_coeffs_bounds : Formula.t;
  expr_const_bounds : Formula.t;
  cond_coeffs_bounds : Formula.t;
  cond_const_bounds : Formula.t;
}

let ite_templ cond templ1 templ2 =
  {
    templ_params = Map.force_merge templ1.templ_params templ2.templ_params;
    hole_quals_map = templ1.hole_quals_map @ templ2.hole_quals_map;
    func = T_bool.ifte cond templ1.func templ2.func;
    expr_selectors_bounds =
      Formula.mk_and templ1.expr_selectors_bounds templ2.expr_selectors_bounds;
    expr_coeffs_bounds =
      Formula.mk_and templ1.expr_coeffs_bounds templ2.expr_coeffs_bounds;
    expr_const_bounds =
      Formula.mk_and templ1.expr_const_bounds templ2.expr_const_bounds;
    cond_coeffs_bounds =
      Formula.mk_and templ1.cond_coeffs_bounds templ2.cond_coeffs_bounds;
    cond_const_bounds =
      Formula.mk_and templ1.cond_const_bounds templ2.cond_const_bounds;
  }

type fun_tfp = {
  consts : Term.t list;
  terms : Term.t list;
  quals : Formula.t list;
  shp : int list;
  depth : int;
  ext : int;
  ubec : Z.t option;
  ubed : Z.t option;
  es : Z.t Set.Poly.t;
  ubcc : Z.t option;
  ubcd : Z.t option;
  cs : Z.t Set.Poly.t;
}

type fun_tfsp = {
  lbec : Z.t option;
  lbcc : Z.t option;
  beec : Z.t option;
  becc : Z.t option;
  bxec : bool;
      (** box the expression coefficients beside their L1 bound
          ([mk_coeffs_bounds ~l1_box]) *)
  bxcc : bool;  (** the same for the condition coefficients *)
  spec : bool;
      (** state the expression coefficients' L1 bound over their signed parts
          ([mk_coeffs_bounds ~l1_split]) *)
  spcc : bool;  (** the same for the condition coefficients *)
  spmec : int;
      (** the fewest expression coefficients whose L1 bound [spec] states over
          signed parts ([mk_coeffs_bounds ~l1_split_min]) *)
  spmcc : int;  (** the same for the condition coefficients *)
}

(* [extra_terms] are further candidate results, appended after the
   hypothesis-space terms over [params]; unlike those they may mention the
   template's own parameters (coefficients), so they are not filtered by
   [terms_over].  They must have sort [sret]. *)
let gen_cond_and_exps_of_fun ?(extra_terms = []) ~print tf_params tf_sub_params
    params (vret_opt, sret) =
  let nd = List.length tf_params.shp in
  if nd <= 0 then
    {
      templ_params = Map.Poly.empty;
      hole_quals_map = [];
      func = T_int.zero ();
      expr_selectors_bounds = Formula.mk_true ();
      expr_coeffs_bounds = Formula.mk_true ();
      expr_const_bounds = Formula.mk_true ();
      cond_coeffs_bounds = Formula.mk_true ();
      cond_const_bounds = Formula.mk_true ();
    }
  else
    let terms = terms_over tf_params.terms params @ extra_terms in
    let txs =
      List.map ~f:T_irb.to_int_if_rb
      @@ List.filter ~f:T_irb.is_sirb
      @@ List.map ~f:(Tuple2.uncurry Term.mk_var) params
      @ terms
    in
    let ec, dc =
      ( gen_params_0d T_int.SInt nd,
        gen_params_2d_flex T_int.SInt (nd - 1) tf_params.shp
          (List.length txs + 1) )
    in
    let r_x i =
      let default =
        (* the innermost branch is unreachable: [ec.(i)] is constrained below to
           select one of [terms]. For a universally quantified sort there is no
           value to put here -- nothing in the term language builds one -- and a
           fresh free variable of that sort would be worse than unreachable:
           were a later stage to bind it, the synthesized function could return
           it, which means inventing an element of a type it knows nothing
           about. Repeat the last candidate instead. *)
        match (sret, List.last terms) with
        | (Sort.SVar _ | T_seq.SSeq _ | T_fp.SFP _), Some t -> t
        | _ -> Term.mk_dummy sret
      in
      List.fold_right (List.mapi terms ~f:Tuple2.create) ~init:default
        ~f:(fun (j, t) -> T_bool.ifte (Formula.eq ec.(i) (T_int.from_int j)) t)
    in
    let d_x i j =
      T_int.mk_sum
        dc.(i).(j).(0)
        (List.mapi txs ~f:(fun k -> T_int.mk_mul dc.(i).(j).(k + 1)))
    in
    let templ_params_quals, hole_quals_map, func =
      let rest, last = List.rest_last (List.init nd ~f:(fun i -> (i, r_x i))) in
      let params =
        match vret_opt with
        | None -> params
        | Some vret -> params @ [ (vret, sret) ]
      in
      List.fold_right rest
        ~init:(Set.Poly.empty, [], snd last)
        ~f:(fun (i, t1) (templ_params_quals', hole_quals_map, t2) ->
          let templ_params_quals, quals, hole =
            gen_hole_for_qualifiers ~print (params, tf_params.quals)
          in
          ( Set.union templ_params_quals templ_params_quals',
            (hole, quals) :: hole_quals_map,
            let cond =
              Formula.and_of
              @@ mk_pvar_app (Ident.name_of_tvar hole) params
                 :: List.init (List.nth_exn tf_params.shp i) ~f:(fun j ->
                     Formula.geq (d_x i j) (T_int.zero ()))
            in
            T_bool.ifte cond t1 t2 ))
    in
    let expr_selectors_map, expr_selectors_bounds =
      let params, bounds =
        List.unzip
        @@ List.init nd ~f:(fun i ->
            ( fst @@ Term.let_var ec.(i),
              [
                Formula.geq ec.(i) (T_int.zero ());
                Formula.lt ec.(i) (T_int.from_int (List.length terms));
              ] ))
      in
      (Set.Poly.of_list params, Formula.and_of @@ List.concat bounds)
    in
    let cond_pos_neg_map, cond_coeffs_bounds =
      let cond_pos_neg_mapss, phiss =
        List.unzip
        @@ List.init (nd - 1) ~f:(fun i ->
            List.unzip
            @@ List.init (List.nth_exn tf_params.shp i) ~f:(fun j ->
                mk_coeffs_bounds ~l1_box:tf_sub_params.bxcc
                  ~l1_split:tf_sub_params.spcc
                  ~l1_split_min:tf_sub_params.spmcc L1
                  (Array.to_list
                  @@ Array.slice dc.(i).(j) 1 (Array.length dc.(i).(j)))
                  tf_sub_params.lbcc tf_params.ubcc tf_sub_params.becc))
      in
      ( Set.Poly.union_list @@ List.map ~f:Set.Poly.union_list cond_pos_neg_mapss,
        Formula.and_of @@ List.map ~f:Formula.and_of phiss )
    in
    let cond_const_bounds =
      Formula.and_of
      @@ List.init (nd - 1) ~f:(fun i ->
          Formula.and_of
          @@ List.init (List.nth_exn tf_params.shp i) ~f:(fun j ->
              mk_const_bounds dc.(i).(j).(0) None tf_params.ubcd tf_params.cs))
    in
    let templ_params =
      let templ_params_fun =
        Set.Poly.of_list
        @@ List.map ~f:(Term.let_var >> fst)
        @@ List.concat_map ~f:Array.to_list
        @@ List.concat_map ~f:Array.to_list
        @@ Array.to_list dc
      in
      Map.of_set_exn @@ Logic.of_old_sort_env_set
      @@ Set.Poly.union_list
           [
             cond_pos_neg_map;
             templ_params_fun;
             templ_params_quals;
             expr_selectors_map;
           ]
    in
    {
      templ_params;
      hole_quals_map;
      func;
      expr_selectors_bounds;
      expr_coeffs_bounds = Formula.mk_true () (*Dummy*);
      expr_const_bounds = Formula.mk_true () (*Dummy*);
      cond_coeffs_bounds;
      cond_const_bounds;
    }

let gen_bool_fun ~print tf_params tf_sub_params params (vret_opt, sret) :
    templ_func =
  let quals = quals_over tf_params.quals params in
  gen_cond_and_exps_of_fun ~print
    {
      tf_params with
      terms =
        (* ToDo: tf_params.terms is not used *)
        List.map quals ~f:T_bool.of_formula;
      quals;
    }
    tf_sub_params params (vret_opt, sret)

let gen_sel_expr sel_terms sel default =
  T_int.mk_case (List.length sel_terms + 1) sel (default :: sel_terms)

(** [gen_irb_fun] is the template for a function into an integer, real or
    bit-vector sort: an [ite] chain whose branches are [sel_expr], a choice by
    the selector [ec.(i)] between the hypothesis-space terms of the result
    sort and the affine part [r_x i], under guards that are qualifier holes
    and linear conditions.

    With [linear_own_args_only] the affine part ranges over the function's own
    numeric arguments only, and the hypothesis-space terms are reached through
    the selector alone; the guards' linear conditions are unchanged.  What the
    hypothesis space loses is what an affine combination of terms says and no
    single term does: [-t], [t1 + t2], and further sums once the coefficient
    and constant bounds grow; with the initial bounds (coefficients summing to
    at most 1 in absolute value, constant 0) the affine part over a term [t]
    can only denote [0], [t] or [-t], and the selector already offers [t].
    The reason is the size of the synthesis query: one coefficient per term
    and one bound [sum |c_i| <= ub] per expression, and with thousands of
    terms Z3 does not decide those bounds within the synthesis budget.  This
    only restricts which candidates can be proposed, and every candidate is
    still checked against the constraints, so it cannot bear on soundness.

    With [real_const] and [sret = Real], the constant of each affine part is a
    [Real]-sorted template parameter, bounded by [|c - s| <= ubed] for a seed
    [s] as the integer one is, instead of [int_to_real] of an integer
    parameter.  Without it a real-valued function with no arguments -- a real
    constant to be found -- can only denote an integer, and a problem whose
    every solution is a non-integer rational (a probability such as [1/2]) is
    searched forever.  The coefficients of the arguments stay integers. *)
let gen_irb_fun ?(linear_own_args_only = false) ?(real_const = false) ~print
    tf_params tf_sub_params params (vret_opt, sret) : templ_func =
  let real_const = real_const && Term.is_real_sort sret in
  let terms = terms_over tf_params.terms params in
  let quals, sel_terms =
    let quals = quals_over tf_params.quals params in
    print
    @@ lazy
         (sprintf "[%s] quals:\n%s"
            (Option.value_map ~default:"" ~f:Ident.name_of_tvar vret_opt)
            (String.concat_map_list ~sep:"\n" quals ~f:Formula.str_of));
    print
    @@ lazy
         (sprintf "[%s] terms:\n%s"
            (Option.value_map ~default:"" ~f:Ident.name_of_tvar vret_opt)
            (String.concat_map_list ~sep:"\n" terms ~f:Term.str_of));
    let consts =
      List.filter tf_params.consts ~f:(Term.sort_of >> Stdlib.( = ) sret)
    in
    print
    @@ lazy
         (sprintf "[%s] consts:\n%s"
            (Option.value_map ~default:"" ~f:Ident.name_of_tvar vret_opt)
            (String.concat_map_list ~sep:"\n" consts ~f:Term.str_of));
    let sel_terms =
      List.dedup_keep_last
      @@ List.filter terms ~f:(fun t -> Stdlib.(Term.sort_of t = sret))
      @ (if false (*ToDo*) then []
         else
           List.concat_map consts ~f:(fun c ->
               match Term.sort_of c with
               | T_int.SInt when true -> [ c ]
               | T_real.SReal when true -> [ c ]
               | T_bv.SBV _ as s ->
                   [
                     c;
                     Evaluator.simplify_term
                     @@ T_irb.sub_of s c (T_irb.one_of s);
                     (*Evaluator.simplify_term
                     @@ T_irb.add_of s c (T_irb.one_of s);*)
                   ]
               | _ -> []))
      @
      match sret with
      | T_int.SInt when false (*ToDo*) ->
          [
            T_int.mk_int @@ min_num 32 true;
            T_int.mk_int @@ max_num 32 true;
            T_int.mk_int @@ min_num 32 false;
            T_int.mk_int @@ max_num 32 false;
          ]
      | T_bv.SBV size ->
          [
            T_bv.bvmin ~size ~signed:(Some true) ();
            T_bv.bvmax ~size ~signed:(Some true) ();
            T_bv.bvmin ~size ~signed:(Some false) ();
            T_bv.bvmax ~size ~signed:(Some false) ();
          ]
      | _ -> []
    in
    print
    @@ lazy
         (sprintf "[gen_irb_fun] sel_terms: %s"
            (String.concat_map_list ~sep:", " ~f:Term.str_of sel_terms));
    (quals, sel_terms)
  in
  let nd = List.length tf_params.shp in
  let ec = gen_params_0d T_int.SInt (max 1 nd) in
  let expr_selectors_bounds =
    Formula.and_of
    @@ List.init (Array.length ec) ~f:(fun i ->
        Formula.and_of
        @@ Formula.mk_range ec.(i) Z.zero (Z.of_int (List.length sel_terms)))
  in
  if nd <= 0 then
    {
      templ_params =
        Map.Poly.of_alist_exn @@ Logic.of_old_sort_env_list
        @@ List.map ~f:(Term.let_var >> fst)
        @@ Array.to_list ec;
      hole_quals_map = [];
      func = gen_sel_expr sel_terms ec.(0) (Term.mk_dummy sret);
      expr_selectors_bounds;
      expr_coeffs_bounds = Formula.mk_true ();
      expr_const_bounds = Formula.mk_true ();
      cond_coeffs_bounds = Formula.mk_true ();
      cond_const_bounds = Formula.mk_true ();
    }
  else
    let txs =
      List.filter ~f:T_irb.is_sirb
      @@ List.map ~f:(Tuple2.uncurry Term.mk_var) params
      @ terms
    in
    let num_terms = List.map txs ~f:(fun t -> (t, Term.sort_of t)) in
    let num_sort = T_irb.num_sort_of num_terms in
    let expr_terms =
      if linear_own_args_only then
        List.filter_map params ~f:(fun (x, s) ->
            let t = Term.mk_var x s in
            if T_irb.is_sirb t then Some (t, s) else None)
      else num_terms
    in
    let rc, dc =
      ( gen_params_1d sret nd (List.length expr_terms + 1),
        gen_params_2d_flex_variant num_sort (nd - 1) tf_params.shp
          (List.length txs + 1) )
    in
    if real_const then
      Array.iter rc ~f:(fun r ->
          r.(0) <- Term.mk_var (Ident.mk_fresh_parameter ()) T_real.SReal);
    let r_x i = T_irb.affine_exp_of sret rc.(i) expr_terms in
    let d_x i j = T_irb.affine_exp_of num_sort dc.(i).(j) num_terms in
    let templ_params_quals, hole_quals_map, func =
      let rest, last = List.rest_last (List.init nd ~f:(fun i -> (i, r_x i))) in
      let params =
        match vret_opt with
        | None -> params
        | Some vret -> params @ [ (vret, sret) ]
      in
      List.fold_right rest
        ~init:
          (Set.Poly.empty, [], gen_sel_expr sel_terms ec.(fst last) (snd last))
        ~f:(fun (i, t1) (templ_params_quals', hole_quals_map, t2) ->
          let templ_params_quals, quals, hole =
            gen_hole_for_qualifiers ~print (params, quals)
          in
          ( Set.union templ_params_quals templ_params_quals',
            (hole, quals) :: hole_quals_map,
            let cond =
              Formula.and_of
              @@ mk_pvar_app (Ident.name_of_tvar hole) params
                 :: List.init (List.nth_exn tf_params.shp i) ~f:(fun j ->
                     Formula.mk_atom
                     @@ T_irb.geq_of num_sort (d_x i j) (T_irb.zero_of num_sort))
            in
            T_bool.ifte cond (gen_sel_expr sel_terms ec.(i) t1) t2 ))
    in
    let expr_pos_neg_map, expr_coeffs_bounds =
      let expr_pos_neg_maps, phis =
        List.unzip
        @@ List.init nd ~f:(fun i ->
            mk_coeffs_bounds ~l1_box:tf_sub_params.bxec
              ~l1_split:tf_sub_params.spec
              ~l1_split_min:tf_sub_params.spmec L1
              (Array.to_list @@ Array.slice rc.(i) 1 (Array.length rc.(i)))
              tf_sub_params.lbec tf_params.ubec tf_sub_params.beec)
      in
      (Set.Poly.union_list expr_pos_neg_maps, Formula.and_of phis)
    in
    let expr_const_bounds =
      Formula.and_of
      @@ List.init nd ~f:(fun i ->
          if real_const then
            mk_const_bounds_real rc.(i).(0) None
              (Option.map tf_params.ubed ~f:Q.of_bigint)
              (Set.Poly.map tf_params.es ~f:Q.of_bigint)
          else mk_const_bounds rc.(i).(0) None tf_params.ubed tf_params.es)
    in
    let cond_pos_neg_map, cond_coeffs_bounds =
      let cond_pos_neg_mapss, phiss =
        List.unzip
        @@ List.init (nd - 1) ~f:(fun i ->
            List.unzip
            @@ List.init (List.nth_exn tf_params.shp i) ~f:(fun j ->
                mk_coeffs_bounds ~l1_box:tf_sub_params.bxcc
                  ~l1_split:tf_sub_params.spcc
                  ~l1_split_min:tf_sub_params.spmcc L1
                  (Array.to_list
                  @@ Array.slice dc.(i).(j) 1 (Array.length dc.(i).(j)))
                  tf_sub_params.lbcc tf_params.ubcc tf_sub_params.becc))
      in
      ( Set.Poly.union_list @@ List.map ~f:Set.Poly.union_list cond_pos_neg_mapss,
        Formula.and_of @@ List.map ~f:Formula.and_of phiss )
    in
    let cond_const_bounds =
      Formula.and_of
      @@ List.init (nd - 1) ~f:(fun i ->
          Formula.and_of
          @@ List.init (List.nth_exn tf_params.shp i) ~f:(fun j ->
              mk_const_bounds dc.(i).(j).(0) None tf_params.ubcd tf_params.cs))
    in
    let templ_params =
      let templ_params_fun =
        Set.Poly.of_list
        @@ List.map ~f:(Term.let_var >> fst)
        @@ Array.to_list ec
        @ (List.concat_map ~f:Array.to_list @@ Array.to_list rc)
        @ List.concat_map ~f:Array.to_list
        @@ List.concat_map ~f:Array.to_list
        @@ Array.to_list dc
      in
      Map.of_set_exn @@ Logic.of_old_sort_env_set
      @@ Set.Poly.union_list
           [
             expr_pos_neg_map;
             cond_pos_neg_map;
             templ_params_fun;
             templ_params_quals;
           ]
    in
    {
      templ_params;
      hole_quals_map;
      func;
      expr_selectors_bounds;
      expr_coeffs_bounds;
      expr_const_bounds;
      cond_coeffs_bounds;
      cond_const_bounds;
    }

(* The integer leaves of [t : sort] reached through the selectors of
   single-constructor datatypes, at most [depth] selectors deep, in
   constructor-argument order.  Every selector applied is total, since its
   datatype has one constructor; a datatype with several constructors, or a
   leaf of another sort, contributes nothing. *)
let rec int_leaves_through_records depth t sort =
  match sort with
  | T_int.SInt -> [ t ]
  | T_dt.SDT dt when depth > 0 -> (
      match Datatype.conses_of dt with
      | [ cons ] ->
          List.concat_mapi (Datatype.sorts_of_cons dt cons) ~f:(fun i s ->
              int_leaves_through_records (depth - 1)
                (T_dt.mk_sel_by_cons dt cons.name i t)
                s)
      | _ -> [])
  | _ -> []

(* [record_of_int_leaves depth sort mk_leaf]: when [sort] is built only from
   single-constructor datatypes, at most [depth] constructors deep, over
   integer leaves, the constructor tree of that sort whose leaves are
   [mk_leaf ()], called once per leaf in order; [None] for any other sort
   (an integer alone included: it is no record). *)
let record_of_int_leaves depth sort mk_leaf =
  let rec build depth sort =
    match sort with
    | T_int.SInt -> Some (mk_leaf ())
    | T_dt.SDT dt when depth > 0 -> (
        match Datatype.conses_of dt with
        | [ cons ] ->
            Option.map
              (Option.all
                 (List.map (Datatype.sorts_of_cons dt cons)
                    ~f:(build (depth - 1))))
              ~f:(T_dt.mk_cons dt cons.name)
        | _ -> None)
    | _ -> None
  in
  match sort with T_dt.SDT _ -> build depth sort | _ -> None

(* [gen_dt_fun ?record_leaf_depth] is the template of a function into a
   datatype sort: a guarded choice among the arguments of that sort and the
   constructor terms over them.  With [record_leaf_depth = Some d] and a
   result sort that is a record of integers (see [record_of_int_leaves]), one
   more candidate is offered: the record whose every leaf is an affine
   expression, with its own coefficients, over the integer arguments and the
   integer leaves of the arguments reached through at most [d] selectors
   ([int_leaves_through_records]).  A choice among the arguments cannot
   build a record that is a modified copy of one of them -- a mutable
   reference's next state, a counter one step on -- and an existential whose
   witness is such a value otherwise has no candidate at all.  The
   coefficients are bounded as the other affine parts are: the constant's
   absolute value by [ubed] and the sum of the other coefficients' absolute
   values by [ubec], per leaf. *)
let gen_dt_fun ?record_leaf_depth ~print tf_params tf_sub_params params
    (vret_opt, sret) : templ_func =
  let quals = quals_over tf_params.quals params in
  let int_terms =
    List.dedup_and_sort ~compare:Stdlib.compare
    @@ List.filter ~f:T_int.is_sint
    @@ Term.of_sort_env params
    @ terms_over tf_params.terms params
  in
  let dc = gen_params_1d T_int.SInt tf_params.ext (List.length int_terms + 1) in
  let ext_params_map =
    Set.Poly.of_list @@ List.concat
    @@ List.init tf_params.ext ~f:(fun i ->
        List.init
          (List.length int_terms + 1)
          ~f:(fun j -> fst @@ Term.let_var dc.(i).(j)))
  in
  (* Not what it appears to be: a term below that contains an [ext]
     expression mentions the coefficients [dc], which are not among [params],
     so [gen_cond_and_exps_of_fun] drops it with [terms_over], and only the
     constructor terms over the arguments themselves become candidates.  The
     record candidate is passed as [extra_terms] for that reason. *)
  let terms =
    Set.to_list
    @@ Datatype.enum_cons_terms tf_params.depth sret
    @@ Set.Poly.of_list @@ Term.of_sort_env params
    @ List.init tf_params.ext ~f:(fun i ->
        T_int.mk_sum dc.(i).(0)
        @@ List.mapi int_terms ~f:(fun j -> T_int.mk_mul dc.(i).(j + 1)))
  in
  (* the record candidate and the coefficient arrays of its leaves, one array
     [c] per leaf with [c.(0)] the constant *)
  let record_term, record_coeffs =
    match record_leaf_depth with
    | None -> ([], [])
    | Some depth -> (
        let leaf_terms =
          List.dedup_and_sort ~compare:Stdlib.compare
          @@ List.concat_map params ~f:(fun (x, s) ->
              int_leaves_through_records depth (Term.mk_var x s) s)
        in
        let coeffs = ref [] in
        let mk_leaf () =
          let c = gen_params_0d T_int.SInt (List.length leaf_terms + 1) in
          coeffs := c :: !coeffs;
          T_int.mk_sum c.(0)
            (List.mapi leaf_terms ~f:(fun j -> T_int.mk_mul c.(j + 1)))
        in
        match record_of_int_leaves depth sret mk_leaf with
        | None -> ([], [])
        | Some t -> ([ t ], List.rev !coeffs))
  in
  let template =
    gen_cond_and_exps_of_fun ~extra_terms:record_term ~print
      { tf_params with terms; quals }
      tf_sub_params params (vret_opt, sret)
  in
  let coeff_arrays =
    List.init tf_params.ext ~f:(fun i -> dc.(i)) @ record_coeffs
  in
  let expr_const_bounds =
    match tf_params.ubed with
    | Some ubed ->
        Formula.and_of
        @@ List.map coeff_arrays ~f:(fun c ->
            Formula.leq (T_int.mk_abs c.(0)) (T_int.mk_int ubed))
    | _ -> Formula.mk_true ()
  in
  let expr_coeffs_bounds =
    match tf_params.ubec with
    | Some ubec ->
        Formula.and_of
        @@ List.map coeff_arrays ~f:(fun c ->
            Formula.leq
              (Array.foldi c ~init:(T_int.zero ()) ~f:(fun j acc c ->
                   if j = 0 then acc else T_int.mk_add acc @@ T_int.mk_abs c))
              (T_int.mk_int ubec))
    | _ -> Formula.mk_true ()
  in
  let record_params_map =
    Set.Poly.of_list
    @@ List.concat_map record_coeffs ~f:(fun c ->
        List.map (Array.to_list c) ~f:(Term.let_var >> fst))
  in
  let templ_params =
    Map.force_merge template.templ_params
    @@ Map.of_set_exn
    @@ Logic.of_old_sort_env_set (Set.union ext_params_map record_params_map)
  in
  { template with templ_params; expr_coeffs_bounds; expr_const_bounds }

let gen_prop_fun ~print ~is_integ tf_params tf_sub_params params (vret, sret) :
    templ_func =
  let nd = List.length tf_params.shp in
  if nd <= 0 then
    {
      templ_params = Map.Poly.empty;
      hole_quals_map = [];
      func = T_real.rzero ();
      expr_selectors_bounds = Formula.mk_true ();
      expr_coeffs_bounds = Formula.mk_true ();
      expr_const_bounds = Formula.mk_true ();
      cond_coeffs_bounds = Formula.mk_true ();
      cond_const_bounds = Formula.mk_true ();
    }
  else
    let terms = terms_over tf_params.terms params in
    let txs =
      List.map ~f:T_irb.to_real_if_int
      @@ List.filter ~f:T_irb.is_sint_sreal
      @@ List.map ~f:(Tuple2.uncurry Term.mk_var) params
      @ if is_integ then [] else terms
    in
    let rc, dc =
      ( gen_params_1d T_int.SInt nd (List.length txs + 1),
        gen_params_2d_flex_variant T_int.SInt (nd - 1) tf_params.shp
          (if is_integ then List.length txs else List.length txs + 1) )
    in
    let r_x i =
      (if is_integ then Fn.id else T_real.mk_rabs ~info:Dummy)
      @@ T_real.mk_rsum
           (T_irb.mk_int_to_real rc.(i).(0))
           (List.mapi txs ~f:(fun j ->
                T_real.mk_rmul (T_irb.mk_int_to_real rc.(i).(j + 1))))
    in
    let d_x i j =
      T_real.mk_rsum
        (T_irb.mk_int_to_real dc.(i).(j).(0))
        (List.mapi ~f:(fun k ->
             T_real.mk_rmul (T_irb.mk_int_to_real dc.(i).(j).(k + 1)))
        @@ if is_integ then List.drop_last_exn txs else txs)
    in
    let templ_params_quals, hole_quals_map, func =
      let rest, last = List.rest_last (List.init nd ~f:(fun i -> (i, r_x i))) in
      let params = params @ [ (vret, sret) ] in
      let quals =
        List.filter ~f:(fun qual ->
            let tvs = Formula.tvs_of qual in
            (not is_integ)
            || not
               @@ Set.mem tvs (Term.tvar_of @@ List.last_exn txs))
        @@ quals_over tf_params.quals params
      in
      List.fold_right rest
        ~init:(Set.Poly.empty, [], snd last)
        ~f:(fun (i, t1) (templ_params_quals', hole_quals_map, t2) ->
          let templ_params_quals, quals, hole =
            gen_hole_for_qualifiers ~print (params, quals)
          in
          ( Set.union templ_params_quals templ_params_quals',
            (hole, quals) :: hole_quals_map,
            let cond =
              Formula.and_of
              @@ mk_pvar_app (Ident.name_of_tvar hole) params
                 :: List.init (List.nth_exn tf_params.shp i) ~f:(fun j ->
                     Formula.geq (d_x i j) (T_real.rzero ()))
            in
            T_bool.ifte cond t1 t2 ))
    in
    let expr_pos_neg_map, expr_coeffs_bounds =
      let expr_pos_neg_maps, phis =
        List.unzip
        @@ List.init nd ~f:(fun i ->
            mk_coeffs_bounds ~l1_box:tf_sub_params.bxec
              ~l1_split:tf_sub_params.spec
              ~l1_split_min:tf_sub_params.spmec L1
              (Array.to_list @@ Array.slice rc.(i) 1 (Array.length rc.(i)))
              tf_sub_params.lbec tf_params.ubec tf_sub_params.beec)
      in
      (Set.Poly.union_list expr_pos_neg_maps, Formula.and_of phis)
    in
    let expr_const_bounds =
      Formula.and_of
      @@ List.init nd ~f:(fun i ->
          mk_const_bounds rc.(i).(0) None tf_params.ubed tf_params.es)
    in
    let cond_pos_neg_map, cond_coeffs_bounds =
      let cond_pos_neg_mapss, phiss =
        List.unzip
        @@ List.init (nd - 1) ~f:(fun i ->
            List.unzip
            @@ List.init (List.nth_exn tf_params.shp i) ~f:(fun j ->
                mk_coeffs_bounds L1
                  (Array.to_list
                  @@ Array.slice dc.(i).(j) 1 (Array.length dc.(i).(j)))
                  None tf_params.ubcc None))
      in
      ( Set.Poly.union_list @@ List.map ~f:Set.Poly.union_list cond_pos_neg_mapss,
        Formula.and_of @@ List.map ~f:Formula.and_of phiss )
    in
    let cond_const_bounds =
      Formula.and_of
      @@ List.init (nd - 1) ~f:(fun i ->
          Formula.and_of
          @@ List.init (List.nth_exn tf_params.shp i) ~f:(fun j ->
              mk_const_bounds dc.(i).(j).(0) None tf_params.ubcd tf_params.cs))
    in
    let templ_params =
      let templ_params_fun =
        Set.Poly.of_list
        @@ List.map ~f:(Term.let_var >> fst)
        @@ (List.concat_map ~f:Array.to_list @@ Array.to_list rc)
        @ List.concat_map ~f:Array.to_list
        @@ List.concat_map ~f:Array.to_list
        @@ Array.to_list dc
      in
      Map.of_set_exn @@ Logic.of_old_sort_env_set
      @@ Set.Poly.union_list
           [
             expr_pos_neg_map;
             cond_pos_neg_map;
             templ_params_fun;
             templ_params_quals;
           ]
    in
    {
      templ_params;
      hole_quals_map;
      func;
      expr_selectors_bounds = Formula.mk_true () (*Dummy*);
      expr_coeffs_bounds;
      expr_const_bounds;
      cond_coeffs_bounds;
      cond_const_bounds;
    }

let gen_fun_bool_branch ~ignore_bool ~f params : templ_func =
  let rec aux = function
    | [] -> f ()
    | (x, sort) :: xs ->
        assert (Term.is_bool_sort sort);
        let templ1 = aux xs in
        let templ2 = aux xs in
        ite_templ (Formula.of_bool_var x) templ1 templ2
  in
  aux
    (if ignore_bool then [] else List.filter params ~f:(snd >> Term.is_bool_sort))

exception No_function_template of string
(** Raised by the template generators when no template of their family can
    express the unknown: the result sort is one the family has no form for (a
    function into a sequence, a string, a regular expression or a tuple; an
    [NE], admissible or integrable predicate over a sort its template does not
    take), or it is a universally quantified sort and no candidate term of that
    sort is a function of the arguments.  The hypothesis space is then empty,
    which is incompleteness and never a refutation: the template modules turn
    the exception into the refusal the constraint solver answers [unknown] to.
    A [failwith] here would end the run with an uncaught exception instead of
    a verdict. *)

let no_template_for ~what sort =
  raise
  @@ No_function_template
       (sprintf "[%s] no template of this family has result sort %s" what
          (Term.str_of_sort sort))

(** [svar_sel_terms ~depth sv params] are the terms of the universally
    quantified sort [sv] reached from the datatype-sorted [params] by a chain
    of at most [depth] selectors, in the order the arguments, constructors and
    selectors are declared.  A datatype already on the current chain is not
    entered again, so a recursive datatype does not multiply the chains.  The
    chains are taken over every constructor: a selector of a constructor other
    than the argument's is a term the theory leaves open (see
    [gen_svar_fun]). *)
let svar_sel_terms ~depth sv params =
  let rec from_term depth seen t =
    match Term.sort_of t with
    | T_dt.SDT dt
      when depth > 0
           && not (List.mem seen (Datatype.name_of dt) ~equal:String.equal) ->
        let seen = Datatype.name_of dt :: seen in
        List.concat_map (Datatype.conses_of dt) ~f:(fun cons ->
            List.concat_map (Datatype.sels_of_cons cons) ~f:(fun sel ->
                let t' = T_dt.mk_sel dt (Datatype.name_of_sel sel) t in
                match Datatype.sort_of_sel dt sel with
                | Sort.SVar sv' when Ident.svar_equal sv sv' -> [ t' ]
                | T_dt.SDT _ -> from_term (depth - 1) seen t'
                | _ -> []))
    | _ -> []
  in
  List.concat_map params ~f:(fun (x, s) -> from_term depth [] (Term.mk_var x s))

(** [svar_candidates ~print tf_params sv params] are the candidate results of a
    function of [params] into the universally quantified sort [sv].

    - If some argument has sort [sv], the candidates are exactly those
      arguments, in order, and nothing else is computed or printed.
    - Otherwise (the fallback) they are the values stored inside the
      datatype-sorted arguments, reached by [svar_sel_terms] with at most
      [max 1 tf_params.depth] selectors, followed by the hypothesis-space
      terms of sort [sv] over the arguments, without duplicates.  A selector
      applied to an argument built by another constructor is a term the
      theory leaves open: it denotes some value of the sort, fixed in each
      model and possibly different across models.  It is still a candidate
      like any other -- a function of the arguments in every model, so the
      predicate stays total and single-valued -- and whether it solves the
      problem is decided by validation, which reads such terms per model.
      The typical need is a witness that exists only under a guard:
      [exists r. v = Break r /\ ...] is witnessed by the [Break] payload of
      [v], and where [v] is not a [Break] the guard is false and the choice
      does not matter.
    - An empty result means no term of the sort is a function of the
      arguments within these bounds.

    No fresh name is drawn on either path. *)
let svar_candidates ~print (tf_params : fun_tfp) sv params =
  let exact =
    List.filter_map params ~f:(function
      | x, (Sort.SVar sv' as s) when Ident.svar_equal sv sv' ->
          Some (Term.mk_var x s)
      | _ -> None)
  in
  if not (List.is_empty exact) then exact
  else
    let stored =
      List.dedup_keep_last ~equal:Stdlib.( = )
        (svar_sel_terms ~depth:(max 1 tf_params.depth) sv params
        @ List.filter (terms_over tf_params.terms params) ~f:(fun t ->
            match Term.sort_of t with
            | Sort.SVar sv' -> Ident.svar_equal sv sv'
            | _ -> false))
    in
    print
    @@ lazy
         (sprintf
            "[gen_svar_fun] no argument of sort %s; stored-value candidates: \
             %s"
            (Ident.name_of_svar sv)
            (String.concat_map_list ~sep:", " stored ~f:Term.str_of));
    stored

(** The bounds of the template for a function into a sequence sort
    ([gen_seq_fun]).  [seq_concat_depth] is the number of concatenations a
    candidate may contain (0: none), [seq_max_candidates] the length of the
    atoms and of the concatenations (each at least 1), [seq_selector_depth]
    the length of the
    selector chains through single-constructor datatype arguments that reach a
    sequence or an element, and [seq_prefixes] whether the prefixes
    [seq.extract s 0 n] at integer arguments [n] are offered, and
    [seq_length_cuts] whether the cuts of a sequence at the length of a
    sequence argument are. *)
type seq_fun_tfp = {
  seq_concat_depth : int;
  seq_max_candidates : int;
  seq_selector_depth : int;
  seq_prefixes : bool;
  seq_length_cuts : bool;
}

(** [sel_terms_of_sort ~depth target params] are the terms of sort [target]
    reached from [params] by a chain of at most [depth] selectors, each of a
    datatype with exactly one constructor (a tuple, a record, a reference
    wrapper), in the order the arguments and selectors are declared.  Such a
    selector is total and fixed by the theory, so every result denotes the
    same value in every model.  A datatype already on the chain is not entered
    again. *)
let sel_terms_of_sort ~depth target params =
  let rec from_term depth seen t =
    match Term.sort_of t with
    | T_dt.SDT dt
      when depth > 0
           && List.length (Datatype.conses_of dt) = 1
           && not (List.mem seen (Datatype.name_of dt) ~equal:String.equal) ->
        let seen = Datatype.name_of dt :: seen in
        List.concat_map (Datatype.conses_of dt) ~f:(fun cons ->
            List.concat_map (Datatype.sels_of_cons cons) ~f:(fun sel ->
                let t' = T_dt.mk_sel dt (Datatype.name_of_sel sel) t in
                let s' = Datatype.sort_of_sel dt sel in
                (if Stdlib.( = ) s' target then [ t' ] else [])
                @
                match s' with
                | T_dt.SDT _ -> from_term (depth - 1) seen t'
                | _ -> []))
    | _ -> []
  in
  List.concat_map params ~f:(fun (x, s) -> from_term depth [] (Term.mk_var x s))

(** [seq_candidates cfg ~terms se params] are the candidate results of a
    function of [params] into [Seq se], without duplicates, in parts each
    cut to [cfg.seq_max_candidates] (so at most three times that many in
    all):
    - first the atoms: the arguments of sort [Seq se], the sequences reached
      from single-constructor datatype arguments ([sel_terms_of_sort]), the
      hypothesis-space terms of that sort over the arguments, [seq.empty], the
      units [seq.unit e] of the element terms [e] found the same way (the
      arguments of sort [se], then selector chains, then hypothesis-space
      terms), and, with [cfg.seq_prefixes], [seq.extract s 0 n] for each
      sequence atom [s] and integer argument [n];
    - with [cfg.seq_length_cuts], the length cuts: for each sequence atom [s]
      and each argument [s'] of a sequence sort (of any element sort) other
      than [s], the prefix [seq.extract s 0 (seq.len s')] and the suffix
      [seq.extract s (seq.len s - seq.len s') (seq.len s')] of length
      [|s'|] (when [|s'| > |s|], the theory's [seq.extract] makes the
      prefix [s] itself and the suffix empty); they witness a history that
      overlaps its neighbour in one element, as a transitivity clause over
      state histories one longer than the item sequences asks
      ([hab ++ suffix hbc |bc|], [prefix hab |ab| ++ hbc]);
    - then, for [k] = 1 to [cfg.seq_concat_depth], the concatenations
      [c ++ a] of a candidate [c] with [k - 1] concatenations and a non-empty
      atom [a], level by level, each level taking in turn an extension by a
      unit ([s ++ seq.unit x], first, so that a history extended by one
      element comes first), an extension by a sequence ([s ++ s'], [s'] an
      argument, selector or prefix sequence) and one involving a length cut
      on either side.
    The concatenations have a budget of their own because the atoms alone can
    fill the cap: with a dozen element-sorted arguments the units did, and the
    concatenation of two sequence arguments -- the witness of a transitivity
    clause [ab ++ bc] -- was cut before it was built.  The alternation keeps
    both shapes of extension within the budget whichever kind of atom is more
    numerous; the length cuts have their own budget for the same reason.
    Every candidate is a well-sorted term of sort [Seq se] whose free
    variables are among [params] (the hypothesis-space terms are filtered by
    [terms_over]), and each is total: concatenation, units and extraction are
    defined everywhere in the theory of sequences, and the selectors used have
    no wrong constructor.  The list is never empty ([seq.empty] is always an
    atom).  No fresh name is drawn. *)
let seq_candidates cfg ~terms se params =
  let sseq = T_seq.SSeq se in
  let of_sort sort =
    List.filter_map params ~f:(fun (x, s) ->
        if Stdlib.( = ) s sort then Some (Term.mk_var x s) else None)
    @ sel_terms_of_sort ~depth:cfg.seq_selector_depth sort params
    @ List.filter (terms_over terms params) ~f:(fun t ->
        Stdlib.( = ) (Term.sort_of t) sort)
  in
  let dedup = List.dedup_keep_last ~equal:Stdlib.( = ) in
  let seqs = dedup (of_sort sseq) in
  let units = List.map ~f:(T_seq.mk_unit se) @@ dedup (of_sort se) in
  let prefixes =
    if cfg.seq_prefixes then
      List.concat_map seqs ~f:(fun s ->
          List.filter_map params ~f:(fun (n, sn) ->
              if Term.is_int_sort sn then
                Some (T_seq.mk_extract se s (T_int.zero ()) (Term.mk_var n sn))
              else None))
    else []
  in
  let cap = max 1 cfg.seq_max_candidates in
  let cuts =
    if cfg.seq_length_cuts then
      let all_seq_args =
        List.filter_map params ~f:(fun (x, s) ->
            match s with T_seq.SSeq _ -> Some (Term.mk_var x s) | _ -> None)
      in
      List.take
        (dedup
           (List.concat_map seqs ~f:(fun s ->
                List.concat_map all_seq_args ~f:(fun s' ->
                    if Stdlib.( = ) s s' then []
                    else
                      let len' =
                        match Term.sort_of s' with
                        | T_seq.SSeq se' -> T_seq.mk_len se' s'
                        | _ -> assert false
                      in
                      [
                        T_seq.mk_extract se s (T_int.zero ()) len';
                        T_seq.mk_extract se s
                          (T_int.mk_sub (T_seq.mk_len se s) len')
                          len';
                      ]))))
        cap
    else []
  in
  let nonempty = units @ seqs @ prefixes @ cuts in
  let atoms = dedup (seqs @ [ T_seq.mk_empty se ] @ units @ prefixes) in
  let rec round_robin = function
    | [] -> []
    | lists -> (
        match List.filter lists ~f:(Fn.non List.is_empty) with
        | [] -> []
        | lists ->
            List.map lists ~f:List.hd_exn
            @ round_robin (List.map lists ~f:List.tl_exn))
  in
  let is_unit a = List.mem units a ~equal:Stdlib.( = ) in
  let is_cut a = List.mem cuts a ~equal:Stdlib.( = ) in
  let rec levels k prev acc =
    if k > cfg.seq_concat_depth || List.length acc >= cap then acc
    else
      let ext ~f =
        List.concat_map prev ~f:(fun c ->
            List.filter_map nonempty ~f:(fun a ->
                if f c a then Some (T_seq.mk_concat se c a) else None))
      in
      let plain a = not (is_unit a || is_cut a) in
      let next =
        List.take
          (round_robin
             [
               ext ~f:(fun c a -> (not (is_cut c)) && is_unit a);
               ext ~f:(fun c a -> (not (is_cut c)) && plain a);
               ext ~f:(fun c a -> is_cut c || is_cut a);
             ])
          cap
      in
      levels (k + 1) next (dedup (acc @ next))
  in
  let concats =
    levels 1
      (List.filter atoms ~f:(fun t -> List.mem nonempty t ~equal:Stdlib.( = ))
      @ cuts)
      []
  in
  dedup (List.take atoms cap @ cuts @ List.take concats cap)

let rec gen_fun ?linear_own_args_only ?real_const ?record_leaf_depth
    ?(fp_result = false) ~print ~ignore_bool ?seq_result tf_params
    tf_sub_params params ret : templ_func =
  gen_fun_bool_branch ~ignore_bool
    ~f:(fun () ->
      (match (ret, seq_result) with
      | (_, T_fp.SFP _), _ when fp_result -> gen_fp_fun
      | (_, T_bool.SBool), _ -> gen_bool_fun
      | (_, (T_int.SInt | T_real.SReal | T_bv.SBV _)), _ ->
          gen_irb_fun ?linear_own_args_only ?real_const
      | (_, T_array.SArray _), _ -> gen_array_fun ?linear_own_args_only
      | (_, T_dt.SDT _), _ -> gen_dt_fun ?record_leaf_depth
      | (_, Sort.SVar _), _ -> gen_svar_fun
      | (_, T_seq.SSeq _), Some cfg -> gen_seq_fun cfg
      | (_, sort), _ -> no_template_for ~what:"gen_fun" sort)
        ~print tf_params tf_sub_params params ret)
    params

(** [gen_seq_fun cfg] is the template for a function into a sequence sort
    [Seq se], built only when the caller passes [seq_result] to [gen_fun]
    (without it such a result sort has no template and [No_function_template]
    is raised).  The candidate results are [seq_candidates cfg] -- finitely
    many well-sorted, total terms over the arguments -- and the shared
    selection machinery picks one per branch of an [ite] chain whose guards
    are learned qualifier holes and linear conditions over the integer
    arguments.  Whatever the template parameters are, the result is therefore
    an [ite] over total terms of the arguments: it denotes exactly one value at
    every argument, so the predicate [y = f(x)] read back from a solution is
    total and single-valued by construction. *)
and gen_seq_fun cfg ~print tf_params tf_sub_params params (vret_opt, sret) :
    templ_func =
  match sret with
  | T_seq.SSeq se ->
      let terms = seq_candidates cfg ~terms:tf_params.terms se params in
      print
      @@ lazy
           (sprintf "[gen_seq_fun] %d candidate results: %s"
              (List.length terms)
              (String.concat_map_list ~sep:", " terms ~f:Term.str_of));
      gen_cond_and_exps_of_fun ~print
        { tf_params with terms; quals = quals_over tf_params.quals params }
        tf_sub_params params (vret_opt, sret)
  | sort -> no_template_for ~what:"gen_seq_fun" sort

(** [gen_array_fun] supports exactly an array result sort [SArray (sidx, selm)]
   and builds a constant array whose element is [gen_fun]'s template for
   [selm] (the index is not read).  It raises [No_function_template] when the
   element sort has no template, or when the result sort is not an array: an
   array of values the family cannot express is no more expressible than the
   values themselves, and replacing it by one fixed dummy array would hide the
   empty hypothesis space behind a candidate that cannot be refined.  Any other
   failure while building the element template (a depth bound of zero) still
   gives that dummy array. *)
and gen_array_fun ?linear_own_args_only ~print tf_params tf_sub_params params
    (vret_opt, sret) : templ_func =
  match sret with
  | T_array.SArray (sidx, selm) -> (
      try
        assert (tf_params.depth <> 0);
        let templ_elem =
          gen_fun ?linear_own_args_only ~print ~ignore_bool:true tf_params
            tf_sub_params params (vret_opt, selm)
          (*ToDo:sidx is ignored*)
        in
        {
          templ_elem with
          func = T_array.mk_const_array sidx selm templ_elem.func;
        }
      with
      | No_function_template _ as exn_ -> raise exn_
      | exn_ when not (Common.Timer.is_async exn_) ->
          {
            templ_params = Map.Poly.empty;
            hole_quals_map = [];
            func = Term.mk_dummy sret;
            expr_selectors_bounds = Formula.mk_true ();
            expr_coeffs_bounds = Formula.mk_true ();
            expr_const_bounds = Formula.mk_true ();
            cond_coeffs_bounds = Formula.mk_true ();
            cond_const_bounds = Formula.mk_true ();
          })
  | sort -> no_template_for ~what:"gen_array_fun" sort

and gen_fp_fun ~print tf_params tf_sub_params params (vret_opt, sret) :
    templ_func =
  (* A floating-point result, built only when the caller passes [fp_result]
     to [gen_fun]: an [ite] chain, under learned conditions over the
     arguments, choosing among the arguments of the result's sort, the
     floating-point constants of that sort the problem mentions, and one
     fresh parameter of that sort that the synthesizer solves for.  The
     parameter is what makes the template able to name a value that no
     argument holds -- a skolem function for a nondeterministic float, whose
     witness is usually a particular constant -- and the solver that fixes
     the template's parameters decides it in the floating-point theory, so
     any value of the format, NaN and the infinities included, is in the
     hypothesis space.  Arithmetic on the arguments is not: a witness that
     must be [x + 1.0] lies outside.  Every member is a total function of the
     arguments, as with the other result sorts. *)
  let c = Term.mk_var (Ident.mk_fresh_parameter ()) sret in
  let args =
    List.filter_map params ~f:(fun (x, s) ->
        if Stdlib.(s = sret) then Some (Term.mk_var x s) else None)
  in
  let consts =
    List.filter tf_params.consts ~f:(fun t -> Stdlib.(Term.sort_of t = sret))
  in
  let templ =
    gen_cond_and_exps_of_fun ~extra_terms:(args @ consts @ [ c ]) ~print
      { tf_params with terms = []; quals = quals_over tf_params.quals params }
      tf_sub_params params (vret_opt, sret)
  in
  {
    templ with
    templ_params =
      Map.Poly.set templ.templ_params
        ~key:(fst (fst (Term.let_var c)))
        ~data:(Logic.ExtTerm.of_old_sort sret);
  }

and gen_svar_fun ~print tf_params tf_sub_params params (vret_opt, sret) :
    templ_func =
  match sret with
  | Sort.SVar sv ->
      (* The result sort is a universally quantified sort: the solution has to
         be right for every non-empty type the sort may stand for, and nothing
         in the term language builds a value of such a type -- there is no
         constant, no constructor and no operation to apply. By parametricity a
         function into it can therefore only hand back one of the values it was
         given, so the candidate results are terms built from the arguments,
         chosen by [svar_candidates], and the shared machinery below picks
         among them under a learned condition.  When there is none the
         template cannot be built and [No_function_template] is raised, for the
         caller to turn into an answer. *)
      let terms = svar_candidates ~print tf_params sv params in
      if List.is_empty terms then
        raise
        @@ No_function_template
             (sprintf
                "[gen_fun] no argument of the universally quantified sort %s \
                 to return, nor one stored in an argument of a datatype sort: \
                 a witness of that sort does exist, since the sort ranges over \
                 non-empty types only, but it cannot be a function of these \
                 arguments, which is what this template would have to produce"
                (Term.str_of_sort sret))
      else
        gen_cond_and_exps_of_fun ~print
          { tf_params with terms; quals = quals_over tf_params.quals params }
          tf_sub_params params (vret_opt, sret)
  | _ -> failwith "gen_svar_fun"

let gen_prop ~print ~ignore_bool ?(is_integ = false) tf_params tf_sub_params
    params ret : templ_func =
  gen_fun_bool_branch ~ignore_bool
    ~f:(fun () ->
      (match ret with
      | _, T_real.SReal -> gen_prop_fun
      | _, T_tuple.STuple sorts when List.for_all sorts ~f:Term.is_real_sort ->
          gen_prop_fun
      | _, sort -> no_template_for ~what:"gen_prop" sort)
        ~print ~is_integ tf_params tf_sub_params params ret)
    params

(** Templates for ordinary predicate variables *)

type templ_pred = {
  templ_params : Logic.sort_env_map;
  hole_quals_map : hole_qualifiers_map;
  pred : Formula.t;
  coeffs_bounds : Formula.t;
  consts_bounds : Formula.t;
  quals_bounds : Formula.t;
  single_term_atoms : bool;
      (* some affine atom of [pred] chooses its one term by a chain
         ([T_irb.affine_exp_of ~single_term]): [pred] then means the summed
         atoms only where [coeffs_bounds] holds *)
}

type pred_tfp = {
  consts : Term.t list;
  terms : Term.t list;
  quals : Formula.t list;
  shp : int list;
  ubc : Z.t option;
  ubd : Z.t option;
  s : Z.t Set.Poly.t;
}

type pred_tfsp = { bec : Z.t option }

(* A template parameter bound that is not hard is left out of the synthesis
   question for an unknown of at least this many arguments (the solver's rule;
   it reads this value), so a caller relying on such a bound being asserted
   checks the arity against it first. *)
let soft_bounds_arity_limit = 64

(* [single_term_atoms]: the caller asserts every coefficient bound this
   returns ([coeffs_bounds]) beside every use of the template, and adds it to
   any unsat core it reads that rests on the template, so where that bound is
   an L1 bound of at most 1 the affine atoms may choose their one term by a
   chain instead of summing a term per coefficient
   ([T_irb.affine_exp_of ~single_term], which says when the two are equal);
   the result's [single_term_atoms] then says so.  It changes nothing
   elsewhere: real coefficients, a larger or no bound. *)
let gen_dnf ~print ?(eq_atom = false) ?(real_coeff = false)
    ?(ignore_hole = false) ?(hidden = Set.Poly.empty)
    ?(single_term_atoms = false) ~br_bools ~only_bools tf_params tfs_params
    params : templ_pred =
  (* A qualifier is a statement about the predicate's parameters, so one
     mentioning anything else is not a statement this template can make: the
     hole it would go into is a function of [params] alone, and the variable
     would be left free in the generated predicate.  Dropping it here rather
     than at each caller is what lets a producer offer a qualifier SCHEMA --
     one written about columns that only some templates generate -- without
     having to know which template will receive it. *)
  let tf_params =
    let ps = Set.Poly.of_list @@ List.map ~f:fst params in
    let quals, dropped =
      List.partition_tf tf_params.quals ~f:(fun q ->
          Set.is_subset (Formula.tvs_of q) ~of_:ps)
    in
    List.iter dropped ~f:(fun q ->
        print
        @@ lazy
             (sprintf
                "dropping the qualifier %s: it mentions %s, which this \
                 template's parameters do not include"
                (Formula.str_of q)
                (String.concat_map_set ~sep:", " ~f:Ident.name_of_tvar
                @@ Set.diff (Formula.tvs_of q) ps)));
    { tf_params with quals }
  in
  (* [hidden]: parameters the template is not to read yet (a tier
     restriction); no qualifier and no term of an affine atom mentions one.
     Every other parameter is read as without it, and the predicate is still
     a function of all of [params]. *)
  let tf_params =
    if Set.is_empty hidden then tf_params
    else
      {
        tf_params with
        quals =
          List.filter tf_params.quals ~f:(fun q ->
              Set.are_disjoint (Formula.tvs_of q) hidden);
      }
  in
  let terms =
    let terms =
      List.map ~f:(fun t -> (t, Term.sort_of t))
      @@ Term.of_sort_env params
      @ terms_over tf_params.terms params
    in
    let terms =
      if Set.is_empty hidden then terms
      else
        List.filter terms ~f:(fun (t, _) ->
            Set.are_disjoint (Term.tvs_of t) hidden)
    in
    if only_bools then List.filter terms ~f:(snd >> Term.is_bool_sort)
    else terms
  in
  (* whether the affine atoms are built in the chain form: decided once, with
     [gen_atom_templ] below, and true only where the shape has an atom *)
  let chain_atoms = ref false in
  let gen_atom_templ =
    (* generate template affine equality (if eq_atom) or inequality (otherwise) *)
    let sort =
      if List.is_empty terms && real_coeff then T_real.SReal
      else T_irb.num_sort_of terms
    in
    let single_term =
      single_term_atoms && (not real_coeff)
      && match tf_params.ubc with Some ubc -> Z.leq ubc Z.one | None -> false
    in
    if
      single_term && Term.is_bv_sort sort
      && List.exists tf_params.shp ~f:(fun n -> n > 0)
    then (
      chain_atoms := true;
      Common.PhaseTime.event "single-term-bv-atoms");
    T_irb.(
      if eq_atom then eq_of ~real_coeff ~single_term
      else ineq_of ~real_coeff ~single_term)
      sort
  in
  let num_ts = T_irb.num_terms_of terms in
  let ( templ_paramss,
        hole_quals_map,
        disjuncs,
        coeffs_bounds,
        consts_bounds,
        quals_bounds ) =
    List.unzip6
    @@ List.init (List.length tf_params.shp) ~f:(fun idx ->
        let templ_paramss, preds, coeffs_bounds, consts_bounds, quals_bounds =
          List.unzip5
          @@ List.init (List.nth_exn tf_params.shp idx) ~f:(fun _ ->
              let templ_params, coeffs_const_list, pred =
                if br_bools then T_irb.br_bools_of gen_atom_templ terms
                else gen_atom_templ num_ts
              in
              let templ_paramss, coeffs_bounds, consts_bounds, quals_bounds =
                List.unzip4
                @@ List.map coeffs_const_list ~f:(fun (coeffs, const) ->
                    let pos_neg_map, coeffs_bound =
                      if real_coeff then
                        mk_coeffs_bounds_of_real L1 coeffs None
                          (Option.map ~f:Q.of_bigint tf_params.ubc)
                          (Option.map ~f:Q.of_bigint tfs_params.bec)
                      else
                        mk_coeffs_bounds L1 coeffs None tf_params.ubc
                          tfs_params.bec
                    in
                    let consts_bound =
                      if real_coeff then
                        mk_const_bounds_real const None
                          (Option.map ~f:Q.of_bigint tf_params.ubd)
                          (Set.Poly.map ~f:Q.of_bigint tf_params.s)
                      else mk_const_bounds const None tf_params.ubd tf_params.s
                    in
                    let quals_bound = (*ToDo*) Formula.mk_true () in
                    let templ_params =
                      Set.union pos_neg_map @@ Set.Poly.of_list
                      @@ List.map ~f:(Term.let_var >> fst) (const :: coeffs)
                    in
                    (templ_params, coeffs_bound, consts_bound, quals_bound))
              in
              ( Set.Poly.union_list @@ (templ_params :: templ_paramss),
                pred,
                Formula.and_of coeffs_bounds,
                Formula.and_of consts_bounds,
                Formula.and_of quals_bounds ))
        in
        let templ_params_quals, quals, hole =
          gen_hole_for_qualifiers ~print (params, tf_params.quals)
        in
        ( Set.Poly.union_list (templ_params_quals :: templ_paramss),
          (hole, quals),
          Formula.and_of
            (if ignore_hole then preds
             else mk_pvar_app (Ident.name_of_tvar hole) params :: preds),
          Formula.and_of coeffs_bounds,
          Formula.and_of consts_bounds,
          Formula.and_of quals_bounds ))
  in
  {
    templ_params =
      Map.of_set_exn @@ Logic.of_old_sort_env_set
      @@ Set.Poly.union_list templ_paramss;
    hole_quals_map;
    pred = Formula.or_of disjuncs;
    coeffs_bounds = Formula.and_of coeffs_bounds;
    consts_bounds = Formula.and_of consts_bounds;
    quals_bounds = Formula.and_of quals_bounds;
    single_term_atoms = !chain_atoms;
  }

(** Templates for functional predicate variables *)

type templ_func_pred = {
  templ_params : Logic.sort_env_map;
  hole_quals_map : hole_qualifiers_map;
  pred : Formula.t;
  expr_selectors_bounds : Formula.t;
  expr_coeffs_bounds : Formula.t;
  expr_const_bounds : Formula.t;
  cond_coeffs_bounds : Formula.t;
  cond_const_bounds : Formula.t;
}

let gen_fn_predicate ?linear_own_args_only ?record_leaf_depth ?fp_result ~print
    ~ignore_bool ?seq_result tf_params tf_sub_params params : templ_func_pred =
  let params, (xret, sret) = List.rest_last params in
  (* assert (Fn.non Term.is_bool_sort (snd ret)); *)
  let templ =
    gen_fun ?linear_own_args_only ?record_leaf_depth ?fp_result ~print ~ignore_bool
      ?seq_result tf_params
      tf_sub_params params
      (Some xret, sret)
  in
  {
    templ_params = templ.templ_params;
    hole_quals_map = templ.hole_quals_map;
    pred = Formula.eq (Tuple2.uncurry Term.mk_var (xret, sret)) templ.func;
    expr_selectors_bounds = templ.expr_selectors_bounds;
    expr_coeffs_bounds = templ.expr_coeffs_bounds;
    expr_const_bounds = templ.expr_const_bounds;
    cond_coeffs_bounds = templ.cond_coeffs_bounds;
    cond_const_bounds = templ.cond_const_bounds;
  }

(** A template for a total predicate built from the functional one:
    [P(ū, v̄) := (v₁ = f₁(ū) ∧ v₂ = f₂(ū, v₁) ∧ …) ∨ ψ(ū, v̄)], where [ū] are
    the arguments at the [universal] positions, [v̄] the others in argument
    order, each [fᵢ] the guarded piecewise term [gen_fun] builds for a
    functional predicate's result, and [ψ] -- present only when [relation]
    holds -- a DNF template over all the arguments.

    Every member is total over [ū], whatever the parameters are: [gen_fun]
    returns a term (an [ite] chain ending in an unguarded branch), so it
    denotes a value at every argument, and choosing [v₁], [v₂], … in turn by
    the [fᵢ] satisfies the first disjunct.  [ψ] only adds points, so it
    cannot remove that witness.  With [universal] all but the last position
    and no [ψ] the template is exactly the functional one; [ψ] makes it a
    general total relation containing the graph of a function, which is what
    a total predicate may be and a functional one may not.

    [ψ] reuses the functional template's condition bounds (its coefficients
    and constants are reported under the condition labels), and its shape is
    [shp], the same number of disjuncts and conjuncts as the function's
    guards. *)
let gen_tot_fun_predicate ?linear_own_args_only ?record_leaf_depth ?fp_result ~print
    ~ignore_bool ~universal
    ~relation ?seq_result (tf_params : fun_tfp) (tf_sub_params : fun_tfsp) params : templ_func_pred =
  let us, vs =
    List.partition_tf (List.mapi params ~f:(fun i p -> (i, p)))
      ~f:(fun (i, _) -> List.mem universal i ~equal:Int.equal)
  in
  let us = List.map us ~f:snd and vs = List.map vs ~f:snd in
  let graphs, _ =
    List.fold vs ~init:([], us) ~f:(fun (acc, args) (xret, sret) ->
        let templ =
          gen_fun ?linear_own_args_only ?record_leaf_depth ?fp_result ~print
            ~ignore_bool ?seq_result tf_params tf_sub_params args (Some xret, sret)
        in
        ( acc @ [ (Formula.eq (Term.mk_var xret sret) templ.func, templ) ],
          args @ [ (xret, sret) ] ))
  in
  let templs = List.map graphs ~f:snd in
  let and_of f = Formula.and_of @@ List.map templs ~f in
  let base : templ_func_pred =
    {
      templ_params =
        Map.force_merge_list
        @@ List.map templs ~f:(fun (t : templ_func) -> t.templ_params);
      hole_quals_map =
        List.concat_map templs ~f:(fun (t : templ_func) -> t.hole_quals_map);
      pred = Formula.and_of @@ List.map graphs ~f:fst;
      expr_selectors_bounds = and_of (fun t -> t.expr_selectors_bounds);
      expr_coeffs_bounds = and_of (fun t -> t.expr_coeffs_bounds);
      expr_const_bounds = and_of (fun t -> t.expr_const_bounds);
      cond_coeffs_bounds = and_of (fun t -> t.cond_coeffs_bounds);
      cond_const_bounds = and_of (fun t -> t.cond_const_bounds);
    }
  in
  if not relation then base
  else
    let psi =
      gen_dnf ~print ~br_bools:false ~only_bools:false
        ({
           consts = tf_params.consts;
           terms = tf_params.terms;
           quals = tf_params.quals;
           shp = tf_params.shp;
           ubc = tf_params.ubcc;
           ubd = tf_params.ubcd;
           s = tf_params.cs;
         }
          : pred_tfp)
        ({ bec = tf_sub_params.becc } : pred_tfsp)
        params
    in
    {
      base with
      templ_params = Map.force_merge base.templ_params psi.templ_params;
      hole_quals_map = base.hole_quals_map @ psi.hole_quals_map;
      pred = Formula.mk_or base.pred psi.pred;
      cond_coeffs_bounds =
        Formula.mk_and base.cond_coeffs_bounds psi.coeffs_bounds;
      cond_const_bounds =
        Formula.mk_and base.cond_const_bounds psi.consts_bounds;
    }

(** Templates for total predicate variables.  [universal] lists the
    universally quantified positions; the template defines a witness for the
    others, in some order, each from the universal positions and the ones
    defined before it, so every member is total by construction.  With no
    universal position it is a non-empty set. *)

type templ_ne_pred = {
  templ_params : Logic.sort_env_map;
  hole_quals_map : hole_qualifiers_map;
  pred : Formula.t;
  ne_constr : Formula.t;
  scope_constr : Formula.t;
  coeffs_bounds : Formula.t;
  consts_bounds : Formula.t;
}

type ne_pred_tfp = {
  consts : Term.t list;
  terms : Term.t list;
  quals : Formula.t list;
  dep : int;
  ext : int;
  ubc : int;
  ubd : int;
}

let gen_bool_ne_template ~print:_ tfp b_j params (rv, rs) =
  let quals =
    List.dedup_and_sort ~compare:Stdlib.compare
      (Formula.mk_true () :: Formula.mk_false () :: quals_over tfp.quals params)
  in
  let pred =
    Formula.and_of
    @@ List.mapi quals ~f:(fun i qual ->
        Formula.mk_imply
          (Formula.eq b_j @@ T_int.mk_int @@ Z.of_int i)
          (Formula.eq (Term.mk_var rv rs) @@ T_bool.of_formula qual))
  in
  let scope_constr =
    Formula.and_of
      [
        Formula.geq b_j @@ T_int.zero ();
        Formula.leq b_j @@ T_int.mk_int @@ Z.of_int @@ List.length quals;
      ]
  in
  {
    templ_params = Map.Poly.empty;
    hole_quals_map = [] (* dummy*);
    pred;
    ne_constr = Formula.mk_true () (* dummy*);
    scope_constr;
    coeffs_bounds = Formula.mk_true ();
    consts_bounds = Formula.mk_true ();
  }

let gen_int_ne_template ?(exact_affine_coeff = false) ~print tfp b_j params
    (rv, rs) =
  print
  @@ lazy
       (sprintf "gen_int_ne_template terms: %s"
       @@ String.concat_map_list ~sep:"," tfp.terms ~f:Term.str_of);
  let int_terms =
    List.dedup_and_sort ~compare:Stdlib.compare
    @@ List.filter ~f:T_int.is_sint
    @@ Term.of_sort_env params
    @ terms_over tfp.terms params
  in
  let quals =
    let vs = Set.Poly.of_list ((rv, rs) :: params) in
    List.filter tfp.quals ~f:(fun phi ->
        match Normalizer.normalize phi with
        | Formula.Atom (Atom.App (Predicate.Psym T_bool.Eq, [ t1; _ ], _), _) as
          phi
          when AffineTerm.is_affine t1 ->
            let tvs = Formula.term_sort_env_of phi in
            Set.is_subset tvs ~of_:vs
            && Set.mem tvs (rv, rs)
            && not @@ Set.is_empty
               @@ AffineTerm.extract_term ~exact_coeff:exact_affine_coeff (rv, rs)
                    (Evaluator.simplify_term >> Normalizer.normalize_term)
                    t1
        | _ -> false)
  in
  print
  @@ lazy
       (sprintf "gen_int_ne_template int_terms: %s"
       @@ String.concat_map_list ~sep:"," int_terms ~f:Term.str_of);
  let dc = gen_params_0d T_int.SInt (List.length int_terms + 1) in
  let sel_terms, cond =
    let sel_terms, conds =
      List.unzip
      @@ List.filter_map int_terms ~f:(function
        | Term.FunApp (T_dt.DTSel (sel_name, dt, _sort), [ t ], _) as term ->
            Option.map (Datatype.look_up_cons_of_sel dt sel_name)
              ~f:(fun cons ->
                ( term,
                  Formula.mk_atom
                  @@ T_dt.mk_is_cons dt (Datatype.name_of_cons cons) t ))
        | _ -> None)
    in
    (Set.Poly.of_list sel_terms, Formula.and_of conds)
  in
  let pred =
    let pred_t =
      Formula.mk_imply cond
      @@ Formula.eq (Term.mk_var rv rs)
      @@ T_int.mk_sum dc.(0)
      @@ List.mapi int_terms ~f:(fun i t -> T_int.mk_mul dc.(i + 1) t)
    in
    let pred_f =
      Formula.mk_imply (Formula.mk_neg cond)
      @@ Formula.eq (Term.mk_var rv rs)
      @@ T_int.mk_sum dc.(0)
      @@ List.mapi int_terms ~f:(fun i t ->
          T_int.mk_mul
            (if Set.mem sel_terms t then T_int.zero () else dc.(i + 1))
            t)
    in
    Formula.and_of
    @@ Formula.mk_imply
         (Formula.eq b_j @@ T_int.mk_int Z.zero)
         (Formula.and_of [ pred_t; pred_f ])
       :: List.mapi quals ~f:(fun i qual ->
           Formula.mk_imply
             (Formula.eq b_j @@ T_int.mk_int @@ Z.of_int (i + 1))
             qual)
  in
  let consts_bounds =
    Formula.leq (T_int.mk_abs dc.(0)) (T_int.mk_int @@ Z.of_int tfp.ubd)
  in
  let coeffs_bounds =
    Formula.leq
      (Array.foldi dc ~init:(T_int.zero ()) ~f:(fun i acc c ->
           if i = 0 then acc else T_int.mk_add acc @@ T_int.mk_abs c))
      (T_int.mk_int @@ Z.of_int tfp.ubc)
  in
  let templ_params =
    Map.Poly.of_alist_exn @@ Array.to_list
    @@ Array.map dc ~f:(Term.let_var >> fst >> Logic.ExtTerm.of_old_sort_bind)
  in
  let scope_constr =
    Formula.and_of
      [
        Formula.geq b_j @@ T_int.zero ();
        Formula.leq b_j @@ T_int.mk_int @@ Z.of_int (List.length quals + 1);
      ]
  in
  {
    templ_params;
    hole_quals_map = [] (* dummy*);
    pred;
    ne_constr = Formula.mk_true () (* dummy*);
    scope_constr;
    coeffs_bounds;
    consts_bounds;
  }

let gen_dt_ne_template ~print:_ tfp b_j params (rv, rs) =
  let int_terms =
    List.dedup_and_sort ~compare:Stdlib.compare
    @@ List.filter ~f:T_int.is_sint
    @@ Term.of_sort_env params
    @ terms_over tfp.terms params
  in
  let dc = gen_params_1d T_int.SInt tfp.ext (List.length int_terms + 1) in
  let cons_terms =
    let affines =
      List.init tfp.ext ~f:(fun i ->
          T_int.mk_sum dc.(i).(0)
          @@ List.mapi int_terms ~f:(fun j t -> T_int.mk_mul dc.(i).(j + 1) t))
    in
    Set.to_list
    @@ Datatype.enum_cons_terms tfp.dep rs
    @@ Set.Poly.of_list @@ affines
    @ List.map params ~f:(Tuple2.uncurry Term.mk_var)
  in
  let pred =
    Formula.and_of
    @@ List.mapi cons_terms ~f:(fun i t ->
        Formula.mk_imply
          (Formula.eq b_j @@ T_int.mk_int @@ Z.of_int i)
          (Formula.eq (Term.mk_var rv rs) t))
  in
  let scope_constr =
    Formula.and_of
      [
        Formula.geq b_j @@ T_int.zero ();
        Formula.leq b_j @@ T_int.mk_int @@ Z.of_int @@ List.length cons_terms;
      ]
  in
  let consts_bounds =
    Formula.and_of
    @@ List.init tfp.ext ~f:(fun i ->
        Formula.leq (T_int.mk_abs dc.(i).(0)) (T_int.mk_int @@ Z.of_int tfp.ubd))
  in
  let coeffs_bounds =
    Formula.and_of
    @@ List.init tfp.ext ~f:(fun i ->
        Formula.leq
          (Array.foldi dc.(i) ~init:(T_int.zero ()) ~f:(fun j acc c ->
               if j = 0 then acc else T_int.mk_add acc @@ T_int.mk_abs c))
          (T_int.mk_int @@ Z.of_int tfp.ubc))
  in
  let templ_params =
    Map.Poly.of_alist_exn @@ List.concat
    @@ List.init tfp.ext ~f:(fun i ->
        Array.to_list
        @@ Array.map dc.(i)
             ~f:(Term.let_var >> fst >> Logic.ExtTerm.of_old_sort_bind))
  in
  {
    templ_params;
    hole_quals_map = [] (* dummy*);
    pred;
    ne_constr = Formula.mk_true () (* dummy*);
    scope_constr;
    coeffs_bounds;
    consts_bounds;
  }

let gen_ne_template ?(exact_affine_coeff = false) ~print ?(universal = []) tfp
    params =
  let us, vs =
    List.partition_tf (List.mapi params ~f:(fun i p -> (i, p)))
      ~f:(fun (i, _) -> List.mem universal i ~equal:Int.equal)
  in
  let us = List.map us ~f:snd and vs = List.map vs ~f:snd in
  let param_permutation = List.permutation_of @@ List.map vs ~f:List.return in
  let bc = gen_params_0d T_int.SInt (List.length vs + 1) in
  let mk_select_i op i =
    Formula.mk_binop op (Formula.eq bc.(0) (T_int.mk_int @@ Z.of_int i))
  in
  let templs =
    List.mapi param_permutation ~f:(fun i params ->
        let templs =
          List.mapi params ~f:(fun j r ->
              let xs = us @ List.take params j in
              (match snd r with
              | T_dt.SDT _ -> gen_dt_ne_template
              | T_int.SInt -> gen_int_ne_template ~exact_affine_coeff
              | T_bool.SBool -> gen_bool_ne_template
              | sort -> no_template_for ~what:"gen_ne_template" sort)
                ~print tfp
                bc.(j + 1)
                xs r)
        in
        {
          templ_params =
            Map.force_merge_list @@ List.map templs ~f:(fun t -> t.templ_params);
          hole_quals_map = [] (* dummy*);
          pred =
            mk_select_i Formula.Imply i
            @@ Formula.and_of
            @@ List.map templs ~f:(fun t -> t.pred);
          ne_constr = Formula.mk_true () (* dummy*);
          scope_constr =
            mk_select_i Formula.Imply i
            @@ Formula.and_of
            @@ List.map templs ~f:(fun t -> t.scope_constr);
          coeffs_bounds =
            mk_select_i Formula.Imply i
            @@ Formula.and_of
            @@ List.map templs ~f:(fun t -> t.coeffs_bounds);
          consts_bounds =
            mk_select_i Formula.Imply i
            @@ Formula.and_of
            @@ List.map templs ~f:(fun t -> t.consts_bounds);
        })
  in
  let ne_constr =
    Formula.and_of
    @@ [
         Formula.geq bc.(0) @@ T_int.zero ();
         Formula.lt bc.(0)
         @@ T_int.mk_int @@ Z.of_int
         @@ List.length param_permutation;
       ]
    @ List.map templs ~f:(fun t -> t.ne_constr)
  in
  let templ_params =
    Map.force_merge_list
      ((Logic.of_old_sort_env_map @@ Map.Poly.of_alist_exn @@ Array.to_list
       @@ Array.map bc ~f:(Term.let_var >> fst))
      :: List.map templs ~f:(fun t -> t.templ_params))
  in
  {
    templ_params;
    hole_quals_map = List.concat_map templs ~f:(fun t -> t.hole_quals_map);
    pred = Formula.and_of @@ List.map templs ~f:(fun t -> t.pred);
    ne_constr;
    scope_constr =
      Formula.and_of @@ List.map templs ~f:(fun t -> t.scope_constr);
    coeffs_bounds =
      Formula.and_of @@ List.map templs ~f:(fun t -> t.coeffs_bounds);
    consts_bounds =
      Formula.and_of @@ List.map templs ~f:(fun t -> t.consts_bounds);
  }

(** Templates for admissible predicate variables.

    Every instantiation is admissible at the answer value [v] in the order of
    [adm]'s domain (it contains the domain's least element and is closed under
    suprema of omega-chains there), [d], [c_i] and the branch conditions being
    the template's parameters and [e] its piecewise-affine expression over the
    other arguments:
    - [Adm_expectation]: [0 <= v /\ d * v <= e], [d >= 0] (Kura and Unno,
      ICFP 2024, template (12) and its Lemma 6.1); per component for a tuple.
    - [Adm_probability]: the same with [v <= 1] conjoined.  [{v | v <= 1}] is
      admissible in [0, 1] with the usual order (it is the whole domain), and
      admissible sets are closed under intersection.
    - [Adm_liberal]: [0 <= v /\ v <= 1 /\ min(e, p) <= p * v] with
      [p = 1 + d >= 1]: the lower bound [v >= min(e/p, 1)].  In [0, 1] with the
      opposite order the least element is 1, which satisfies it since
      [min(e, p) <= p]; and the set is closed under infima of descending
      chains, which are the suprema of the opposite order, because it is an
      interval [[min(e/p, 1), 1]] closed at its lower end.  This is the shape
      of the paper's template for the [[0, 1]^op] component of conditional
      weakest pre-expectations (its section 6.2.3), applied to a scalar.
    - [Adm_conditional]: that paper's section 6.2.3 template on the pair. *)

let gen_adm_predicate ~print ~adm ~ignore_bool ~enable_lhs_param tf_params
    params : templ_func_pred =
  let with_cond = Kind.adm_with_cond adm in
  let params, ret = List.rest_last params in
  (* assert (Fn.non Term.is_bool_sort (snd ret)); *)
  let xs =
    match ret with
    | _, T_real.SReal when not with_cond -> [ Tuple2.uncurry Term.mk_var ret ]
    | _, T_tuple.STuple sorts
      when List.for_all sorts ~f:Term.is_real_sort
           && ((not with_cond) || List.length sorts = 2) ->
        List.mapi sorts ~f:(fun i _ ->
            T_tuple.mk_tuple_sel sorts (Tuple2.uncurry Term.mk_var ret) i)
    | _, sort -> no_template_for ~what:"gen_adm_predicate" sort
  in
  let lhs_params, ps, lhs_bounds, pxs =
    if enable_lhs_param then
      let coeffs = List.map xs ~f:(fun _ -> Ident.mk_fresh_parameter ()) in
      let lhs_params = List.map coeffs ~f:(Fn.flip Term.mk_var T_int.SInt) in
      ( Map.Poly.of_alist_exn
        @@ List.map coeffs ~f:(fun c -> (c, Logic.IntTerm.SInt)),
        lhs_params,
        List.map lhs_params ~f:(Formula.leq (T_int.zero ())),
        List.map2_exn lhs_params xs ~f:(fun p x ->
            T_real.mk_rmul (T_irb.mk_int_to_real p) x) )
    else (Map.Poly.empty, [], [], xs)
  in
  let templs =
    List.map pxs ~f:(fun _ ->
        gen_prop ~print ~ignore_bool tf_params
          { lbec = None; lbcc = None; beec = None; becc = None; bxec = false; bxcc = false;
            spec = false; spcc = false; spmec = l1_box_min; spmcc = l1_box_min }
          params ret)
  in
  let templ_params, pred =
    let templ_params =
      Map.force_merge_list
        (lhs_params :: List.map templs ~f:(fun t -> t.templ_params))
    in
    let funcs = List.map templs ~f:(fun t -> t.func) in
    if with_cond then
      match (xs, ps, pxs, funcs) with
      | [ x; score ], [ _; p2 ], [ px; pscore ], [ exp_x; exp_score ] ->
          let b = Ident.mk_fresh_parameter () in
          ( Map.Poly.add_exn templ_params ~key:b ~data:Logic.BoolTerm.SBool,
            let p = T_real.(mk_radd (rone ()) p2) in
            Formula.and_of
              [
                Formula.leq (T_real.rzero ()) x;
                Formula.leq px
                  (T_bool.ifte (Formula.of_bool_var b) exp_x
                     (T_real.mk_rmul score exp_x));
                Formula.leq
                  (T_real.mk_rmin exp_score p)
                  (T_real.mk_radd score pscore);
                (* min (e, p) <= p score where p>=1 *)
                Formula.leq score (T_real.rone ());
              ] )
      | _ -> assert false
    else
      match adm with
      | Kind.Adm_liberal -> (
          match (xs, ps, pxs, funcs) with
          | [ x ], [ p2 ], [ px ], [ exp_x ] ->
              let p = T_real.(mk_radd (rone ()) (T_irb.mk_int_to_real p2)) in
              ( templ_params,
                Formula.and_of
                  [
                    Formula.leq (T_real.rzero ()) x;
                    Formula.leq x (T_real.rone ());
                    (* min (e, p) <= p * x where p >= 1 *)
                    Formula.leq (T_real.mk_rmin exp_x p) (T_real.mk_radd x px);
                  ] )
          | [ x ], [], _, [ exp_x ] ->
              (* without the scaling parameter, p = 1 *)
              ( templ_params,
                Formula.and_of
                  [
                    Formula.leq (T_real.rzero ()) x;
                    Formula.leq x (T_real.rone ());
                    Formula.leq (T_real.mk_rmin exp_x (T_real.rone ())) x;
                  ] )
          | _ -> no_template_for ~what:"gen_adm_predicate (liberal)" (snd ret))
      | Kind.Adm_expectation | Kind.Adm_probability | Kind.Adm_conditional
      | Kind.Adm_finite ->
          let at_most_one x =
            match adm with
            | Kind.Adm_probability -> [ Formula.leq x (T_real.rone ()) ]
            | _ -> []
          in
          ( templ_params,
            Formula.and_of
            @@ List.map3_exn xs pxs funcs ~f:(fun x px exp_x ->
                Formula.and_of
                  ([
                     Formula.leq (T_real.rzero ()) x;
                     Formula.leq px exp_x;
                   ]
                  @ at_most_one x)) )
  in
  let expr_selectors_bounds =
    Formula.and_of @@ lhs_bounds
    @ List.map templs ~f:(fun t -> t.expr_selectors_bounds)
  in
  {
    templ_params;
    hole_quals_map = List.concat_map templs ~f:(fun t -> t.hole_quals_map);
    pred;
    expr_selectors_bounds;
    expr_coeffs_bounds =
      Formula.and_of @@ List.map templs ~f:(fun t -> t.expr_coeffs_bounds);
    expr_const_bounds =
      Formula.and_of @@ List.map templs ~f:(fun t -> t.expr_const_bounds);
    cond_coeffs_bounds =
      Formula.and_of @@ List.map templs ~f:(fun t -> t.cond_coeffs_bounds);
    cond_const_bounds =
      Formula.and_of @@ List.map templs ~f:(fun t -> t.cond_const_bounds);
  }

(** Templates for integrable predicate variables *)

let gen_integ_predicate ~print ~ignore_bool ~enable_lhs_param tf_params params :
    templ_func_pred =
  let params, ret = List.rest_last params in
  (* assert (Fn.non Term.is_bool_sort (snd ret)); *)
  let xs =
    match ret with
    | _, T_real.SReal -> [ Tuple2.uncurry Term.mk_var ret ]
    | _, T_tuple.STuple sorts when List.for_all sorts ~f:Term.is_real_sort ->
        List.mapi sorts ~f:(fun i _ ->
            T_tuple.mk_tuple_sel sorts (Tuple2.uncurry Term.mk_var ret) i)
    | _, sort -> no_template_for ~what:"gen_integ_predicate" sort
  in
  let lhs_params, lhs_bounds, pxs =
    if enable_lhs_param then
      let coeffs = List.map xs ~f:(fun _ -> Ident.mk_fresh_parameter ()) in
      let lhs_params = List.map coeffs ~f:(Fn.flip Term.mk_var T_int.SInt) in
      ( Map.Poly.of_alist_exn
        @@ List.map coeffs ~f:(fun c -> (c, Logic.IntTerm.SInt)),
        List.map lhs_params ~f:(Formula.leq (T_int.zero ())),
        List.map2_exn lhs_params xs ~f:(fun p x ->
            T_real.mk_rmul
              (T_irb.mk_int_to_real (*ToDo*) T_int.(mk_add p (mk_int Z.one)))
              x) )
    else (Map.Poly.empty, [], xs)
  in
  let templs =
    List.map pxs ~f:(fun _ ->
        gen_prop ~print ~ignore_bool ~is_integ:true tf_params
          { lbec = None; lbcc = None; beec = None; becc = None; bxec = false; bxcc = false;
            spec = false; spcc = false; spmec = l1_box_min; spmcc = l1_box_min }
          params ret)
  in
  let templ_params, pred =
    let templ_params =
      Map.force_merge_list
        (lhs_params :: List.map templs ~f:(fun t -> t.templ_params))
    in
    ( templ_params,
      Formula.and_of
      @@ List.map2_exn pxs
           (List.map templs ~f:(fun t -> t.func))
           ~f:(fun x exp_x ->
             Formula.mk_and
               (Formula.leq (T_real.rzero ()) x)
               (Formula.leq x exp_x)) )
  in
  let expr_selectors_bounds =
    Formula.and_of @@ lhs_bounds
    @ List.map templs ~f:(fun t -> t.expr_selectors_bounds)
  in
  {
    templ_params;
    hole_quals_map = List.concat_map templs ~f:(fun t -> t.hole_quals_map);
    pred;
    expr_selectors_bounds;
    expr_coeffs_bounds =
      Formula.and_of @@ List.map templs ~f:(fun t -> t.expr_coeffs_bounds);
    expr_const_bounds =
      Formula.and_of @@ List.map templs ~f:(fun t -> t.expr_const_bounds);
    cond_coeffs_bounds =
      Formula.and_of @@ List.map templs ~f:(fun t -> t.cond_coeffs_bounds);
    cond_const_bounds =
      Formula.and_of @@ List.map templs ~f:(fun t -> t.cond_const_bounds);
  }

(* A scalar uniform integral candidate shares the integrand's symbolic
   coefficients and qualifier selections. Generating another template would
   lose that relationship. This constructs candidates only: the midpoint
   equality must never be asserted as a constraint on arbitrary integrands.
   Nonnegativity of the selected affine integrand on the sampling interval
   remains an obligation of the caller's original constraints. *)
let gen_scalar_uniform_integ_pair ~print ~ignore_bool ~enable_lhs_param
    tf_params params =
  match List.rev params with
  | (v, sv) :: (y, sy) :: _
    when Term.is_real_sort sv && Term.is_real_sort sy
         && not (Ident.tvar_equal v y)
         && List.length params
            = Set.length (Set.Poly.of_list (List.map params ~f:fst)) ->
      let sample =
        gen_integ_predicate ~print ~ignore_bool ~enable_lhs_param tf_params params
      in
      (* The affine pieces may be selected only by guards independent of
         both the sample and the result bound.
         Inspect the actual qualifier map rather than relying on its current
         generator's filtering convention. *)
      if
        List.exists sample.hole_quals_map ~f:(fun (_, quals) ->
            List.exists quals ~f:(fun (_, (_, phi)) ->
                let fvs = Formula.tvs_of phi in
                Set.mem fvs y || Set.mem fvs v))
      then None
      else
        let sub =
          Map.Poly.singleton y (T_real.mk_real Q.(one / of_int 2))
        in
        let integral = { sample with pred = Formula.subst sub sample.pred } in
        let integral_params =
          List.filter params ~f:(fun (x, _) -> not (Ident.tvar_equal x y))
        in
        Some (sample, integral, integral_params)
  | _ -> None

(** Templates for well-founded predicate variables *)

(* the ranking function behind a WF/NWF/Parity template instance,
   uninstantiated (over template parameters and qualifier holes): per piece
   its discriminator over the first argument half and its lexicographic
   ranking tuple.  A checker rebuilds the decrease relation from it. *)
type cert_pieces = (Formula.t * Term.t list) list

type kind_cert_templ = {
  cert_params_shared : sort_env_list;
      (** the shared prefix of a global-WF family's parameters ([[]] otherwise)
      *)
  cert_params_x : sort_env_list;
  cert_params_y : sort_env_list;
  cert_levels : (cert_pieces * cert_pieces) list;
      (** per priority level (one for WF/NWF; the truncated priority for
          Parity), the pieces of the first argument half and of the second:
          discriminator and ranking tuple, both over all parameters *)
  cert_accepting : bool;
      (** a parity template at an accepting priority also admits the non-strict
          decrease *)
}

type templ_wf_pred = {
  templ_params : Logic.sort_env_map;
  hole_quals_map : hole_qualifiers_map;
  pred : Formula.t;
  cert : kind_cert_templ;
  rfun_selectors_bounds : Formula.t;
  rfun_coeffs_bounds : Formula.t;
  rfun_const_bounds : Formula.t;
  disc_coeffs_bounds : Formula.t;
  disc_const_bounds : Formula.t;
}

type wf_pred_tfp = {
  consts : Term.t list;
  terms : Term.t list;
  quals : Formula.t list;
  shp : int list;
  nl : int;
  ubrc : Z.t option;
  ubrd : Z.t option;
  ubdc : Z.t option;
  ubdd : Z.t option;
  ds : Z.t Set.Poly.t;
}

(* The terms a simplified ranking-function template is offered beyond its
   parameters.  For every equality or disequality qualifier [l = r] the two
   differences [r - l] and [l - r] are always selection terms; these add the
   absolute difference (a conditional choosing the non-negative one) per sort,
   the forward distance around a counter wrapping at 256 for an integer one
   (the bit-vector one is offered above width 8 regardless), and the
   problem's integer, real and bit-vector constants as terms of the affine
   parts.  The absolute differences over bit-vectors only and no integer wrap
   distance are how these measured on the C category of the Termination
   Competition -- a measured choice, not a difference between the sorts in
   principle; the constants are off as the template has always run. *)
type ranking_extra_terms = {
  int_abs_diff : bool; [@default false]
  int_wrap256_dist : bool; [@default false]
  real_abs_diff : bool; [@default false]
  bv_abs_diff : bool; [@default true]
  bv_wrap256_dist_both : bool; [@default true]
      (** also offer the bit-vector wrap distance in the other orientation.
          The equality qualifier [l = r] is symmetric, but the distance
          offered for it is [(r - l) mod 256] only, so which of the two
          counters it measures depends on how the qualifier happened to be
          written: a loop [for (c = c1; c != c2; c++)] over a byte [c] needs
          [(c2 - c) mod 256], and the qualifier printed as [zext c = c2]
          offers [(c - c2) mod 256], which grows.  [true] adds the mirrored
          term, a larger selection vocabulary, so it can move other runs *)
  constants : bool; [@default false]
}
[@@deriving yojson]

type wf_pred_tsfp = {
  extra_terms : ranking_extra_terms;
  norm_type : norm_type;
  lbrc : Z.t option;
  lbdc : Z.t option;
  berc : Z.t option;
  bedc : Z.t option;
}

let gen_wf_predicate ~print ~use_ifte tfp tsfp params : templ_wf_pred =
  assert (List.length params mod 2 = 0);
  let txs, tys =
    let irb_params = List.filter params ~f:(snd >> Term.is_irb_sort) in
    let size = List.length irb_params / 2 in
    let irb_params_x, irb_params_y = List.split_n irb_params size in
    ( List.map ~f:T_irb.to_int_if_rb (Term.of_sort_env irb_params_x),
      List.map ~f:T_irb.to_int_if_rb (Term.of_sort_env irb_params_y) )
  in
  let np = List.length tfp.shp in
  let rc, dc =
    ( gen_params_2d T_int.SInt tfp.nl np (List.length txs + 1),
      gen_params_3d_flex T_int.SInt tfp.nl
        (if use_ifte then np - 1 else np)
        tfp.shp
        (List.length txs + 1) )
  in
  let templ_params_quals, hole_quals_map, holes =
    let templ_params_qualsss, hole_quals_mapss, holess =
      let params_x, params_y = List.split_n params (List.length params / 2) in
      let x2y = Formula.rename @@ ren_of_sort_env_list params_x params_y in
      let quals = quals_over tfp.quals params_x in
      List.unzip3
      @@ List.init tfp.nl ~f:(fun i ->
          List.unzip3
          @@ List.init np ~f:(fun j ->
              let templ_params_quals, quals_x, hole =
                gen_hole_for_qualifiers ~print (params, quals)
              in
              let quals_y =
                List.map quals_x ~f:(Tuple2.map_snd ~f:(Tuple2.map_snd ~f:x2y))
              in
              let hole_x_name = Ident.name_of_tvar hole ^ "_x" in
              let hole_y_name = Ident.name_of_tvar hole ^ "_y" in
              ( templ_params_quals,
                [
                  (Ident.Tvar hole_x_name, quals_x);
                  (Ident.Tvar hole_y_name, quals_y);
                ],
                ( (i, j),
                  ( mk_pvar_app hole_x_name params,
                    mk_pvar_app hole_y_name params ) ) )))
    in
    ( Set.Poly.union_list @@ List.map ~f:Set.Poly.union_list templ_params_qualsss,
      List.concat @@ List.concat hole_quals_mapss,
      List.concat holess )
  in
  let pred =
    let r_x i j =
      T_int.mk_sum
        rc.(i).(j).(0)
        (List.mapi ~f:(fun k -> T_int.mk_mul rc.(i).(j).(k + 1)) txs)
    in
    let r_y i j =
      T_int.mk_sum
        rc.(i).(j).(0)
        (List.mapi ~f:(fun k -> T_int.mk_mul rc.(i).(j).(k + 1)) tys)
    in
    let d_x i j k =
      T_int.mk_sum
        dc.(i).(j).(k).(0)
        (List.mapi ~f:(fun l -> T_int.mk_mul dc.(i).(j).(k).(l + 1)) txs)
    in
    let d_y i j k =
      T_int.mk_sum
        dc.(i).(j).(k).(0)
        (List.mapi ~f:(fun l -> T_int.mk_mul dc.(i).(j).(k).(l + 1)) tys)
    in
    let disc_x i j =
      Formula.and_of
      @@ (fst @@ List.Assoc.find_exn ~equal:Stdlib.( = ) holes (i, j))
         :: List.init (List.nth_exn tfp.shp j) ~f:(fun k ->
             Formula.geq (d_x i j k) (T_int.zero ()))
    in
    let disc_y i j =
      Formula.and_of
      @@ (snd @@ List.Assoc.find_exn ~equal:Stdlib.( = ) holes (i, j))
         :: List.init (List.nth_exn tfp.shp j) ~f:(fun k ->
             Formula.geq (d_y i j k) (T_int.zero ()))
    in
    let rfun_x i =
      let rest, last =
        List.rest_last (List.init np ~f:(fun j -> (j, r_x i j)))
      in
      List.fold_right rest ~init:(snd last) ~f:(fun (j, t1) t2 ->
          T_bool.ifte (disc_x i j) t1 t2)
    in
    let rfun_y i =
      let rest, last =
        List.rest_last (List.init np ~f:(fun j -> (j, r_y i j)))
      in
      List.fold_right rest ~init:(snd last) ~f:(fun (j, t1) t2 ->
          T_bool.ifte (disc_y i j) t1 t2)
    in
    let r_geq_zero =
      let f =
        if use_ifte then fun i -> Formula.geq (rfun_x i) (T_int.zero ())
        else fun i ->
          Formula.and_of
          @@ List.init np ~f:(fun j ->
              Formula.mk_imply (disc_x i j)
                (Formula.geq (r_x i j) (T_int.zero ())))
      in
      Formula.and_of @@ List.init tfp.nl ~f
    in
    let d_x_geq_zero =
      if use_ifte then Formula.mk_true ()
      else
        Formula.and_of
        @@ List.init tfp.nl ~f:(fun i ->
            Formula.or_of @@ List.init np ~f:(fun j -> disc_x i j))
    in
    let d_y_geq_zero =
      if use_ifte then Formula.mk_true ()
      else
        Formula.and_of
        @@ List.init tfp.nl ~f:(fun i ->
            Formula.or_of @@ List.init np ~f:(fun j -> disc_y i j))
    in
    let x_gt_y =
      let f =
        if use_ifte then fun i ->
          Formula.and_of
          @@ Formula.geq (rfun_x i) (T_int.mk_add (rfun_y i) (T_int.one ()))
             :: List.init i ~f:(fun l ->
                 Formula.geq (rfun_x l) (T_int.mk_add (rfun_y l) (T_int.one ())))
        else fun i ->
          Formula.and_of
          @@ (Formula.or_of
             @@ List.init np ~f:(fun j ->
                 Formula.and_of
                 @@ disc_x i j
                    :: List.init np ~f:(fun k ->
                        Formula.mk_imply (disc_y i k)
                          (Formula.geq (r_x i j)
                             (T_int.mk_add (r_y i k) (T_int.one ()))))))
             :: List.init i ~f:(fun l ->
                 Formula.or_of
                 @@ List.init np ~f:(fun j ->
                     Formula.and_of
                     @@ disc_x l j
                        :: List.init np ~f:(fun k ->
                            Formula.mk_imply (disc_y l k)
                              (Formula.geq (r_x l j) (r_y l k)))))
      in
      Formula.or_of @@ List.init tfp.nl ~f
    in
    Formula.and_of [ r_geq_zero; d_x_geq_zero; d_y_geq_zero; x_gt_y ]
  in
  let rfun_pos_neg_map, rfun_coeffs_bounds =
    let rfun_pos_neg_mapss, phiss =
      List.unzip
      @@ List.init tfp.nl ~f:(fun i ->
          List.unzip
          @@ List.init np ~f:(fun j ->
              mk_coeffs_bounds tsfp.norm_type
                (Array.to_list
                @@ Array.slice rc.(i).(j) 1 (Array.length rc.(i).(j)))
                tsfp.lbrc tfp.ubrc tsfp.berc))
    in
    ( Set.Poly.union_list @@ List.map ~f:Set.Poly.union_list rfun_pos_neg_mapss,
      Formula.and_of @@ List.map ~f:Formula.and_of phiss )
  in
  let rfun_const_bounds =
    Formula.and_of
    @@ List.init tfp.nl ~f:(fun i ->
        Formula.and_of
        @@ List.init np ~f:(fun j ->
            mk_const_bounds
              rc.(i).(j).(0)
              None tfp.ubrd
              (Set.Poly.singleton Z.zero)))
  in
  let disc_pos_neg_map, disc_coeffs_bounds =
    let disc_pos_neg_mapsss, phisss =
      List.unzip
      @@ List.init tfp.nl ~f:(fun i ->
          List.unzip
          @@ List.init
               (if use_ifte then np - 1 else np)
               ~f:(fun j ->
                 List.unzip
                 @@ List.init (List.nth_exn tfp.shp j) ~f:(fun k ->
                     mk_coeffs_bounds tsfp.norm_type
                       (Array.to_list
                       @@ Array.slice
                            dc.(i).(j).(k)
                            1
                            (Array.length dc.(i).(j).(k)))
                       tsfp.lbdc tfp.ubdc tsfp.bedc)))
    in
    ( Set.Poly.union_list
      @@ List.map ~f:Set.Poly.union_list
      @@ List.map ~f:(List.map ~f:Set.Poly.union_list) disc_pos_neg_mapsss,
      Formula.and_of @@ List.map ~f:Formula.and_of
      @@ List.map ~f:(List.map ~f:Formula.and_of) phisss )
  in
  let disc_const_bounds =
    Formula.and_of
    @@ List.init tfp.nl ~f:(fun i ->
        Formula.and_of
        @@ List.init
             (if use_ifte then np - 1 else np)
             ~f:(fun j ->
               Formula.and_of
               @@ List.init (List.nth_exn tfp.shp j) ~f:(fun k ->
                   mk_const_bounds dc.(i).(j).(k).(0) None tfp.ubdd tfp.ds)))
  in
  let templ_params =
    let templ_params_fun =
      Set.Poly.of_list
      @@ List.map ~f:(Term.let_var >> fst)
      @@ (List.concat_map ~f:Array.to_list
         @@ List.concat_map ~f:Array.to_list
         @@ Array.to_list rc)
      @ List.concat_map ~f:Array.to_list
      @@ List.concat_map ~f:Array.to_list
      @@ List.concat_map ~f:Array.to_list
      @@ Array.to_list dc
    in
    Map.of_set_exn @@ Logic.of_old_sort_env_set
    @@ Set.Poly.union_list
         [
           rfun_pos_neg_map;
           disc_pos_neg_map;
           templ_params_fun;
           templ_params_quals;
         ]
  in
  {
    templ_params;
    hole_quals_map;
    pred;
    (* this generator does not expose its ranking structure; an empty
       certificate means "none" to the checker *)
    cert =
      (let params_x, params_y = List.split_n params (List.length params / 2) in
       {
         cert_params_shared = [];
         cert_params_x = params_x;
         cert_params_y = params_y;
         cert_levels = [];
         cert_accepting = false;
       });
    rfun_selectors_bounds = Formula.mk_true ();
    rfun_coeffs_bounds;
    rfun_const_bounds;
    disc_coeffs_bounds;
    disc_const_bounds;
  }

let size_fun_apps =
  List.filter_map ~f:(function
    | v, T_dt.SDT dt ->
        Option.some @@ Datatype.app_size_fun dt (Term.mk_var v @@ T_dt.SDT dt)
    | _ -> None)

(* [ts_of_sort_env_list ~extra params tfp]: the terms a ranking or
   discriminator template combines linearly (each one is multiplied by a
   coefficient in [T_irb.affine_exp_of]): the template's constants when
   [extra.constants] holds, then the variables of [params].
   Guarantees: every returned term has an int, real or bit-vector sort, so
   [T_irb.affine_exp_of] can multiply it by a coefficient and cast it to the
   template's numeric sort.
   [params] may carry any sort: an NWF or parity predicate's parameters are
   the whole state of its two locations, and a transition system over memory
   has array-sorted state variables.  A variable of another sort is left out
   here (the plain WF template filters its parameters the same way before
   calling) rather than handed to the affine builder, which has no product of
   a coefficient with an array and failed on the first such variable.  It
   still reaches the template through the qualifiers and the selector terms
   built from them. *)
let ts_of_sort_env_list ~extra params tfp =
  let consts =
    if not extra.constants then []
    else List.dedup_keep_last @@ List.filter tfp.consts ~f:T_irb.is_sirb
  in
  consts @ Term.of_sort_env (List.filter params ~f:(snd >> Term.is_irb_sort))

let sel_terms_of ~extra quals terms =
  List.dedup_keep_last
  (* filter out trivial candidates *)
  @@ List.filter_map ~f:(fun t ->
      if
        Term.is_var t
        || T_int.(is_neg t && (Term.is_var @@ fst @@ let_neg t))
        || T_real.(is_rneg t && (Term.is_var @@ fst @@ let_rneg t))
        || T_bv.(is_bvneg t && (Term.is_var @@ snd3 @@ let_bvneg t))
      then None
      else Some t)
  @@ List.map ~f:(fun t ->
      if
        T_int.(
          is_add t
          && (is_int @@ fst3 @@ let_add t)
          && Z.Compare.(let_int @@ fst3 @@ let_add t <= Z.zero))
      then snd3 @@ T_int.let_add t
      else t)
  @@ List.map ~f:(Normalizer.normalize_term >> Evaluator.simplify_term)
  @@ List.filter ~f:(Term.fvs_of >> Set.is_empty >> not)
  @@ List.filter ~f:T_irb.is_sirb
  @@ terms
  @ List.concat_map quals ~f:(function
    | Formula.Atom (Atom.App (Predicate.Psym psym, [ lhs; rhs ], _), _) -> (
        match (Term.sort_of lhs, psym) with
        | T_int.SInt, T_bool.(Eq | Neq) ->
            let t1 = T_int.mk_sub rhs lhs in
            let t2 = T_int.mk_sub lhs rhs in
            let tabs = T_bool.ifte (Formula.geq t1 (T_int.zero ())) t1 t2 in
            let tmod_dist8 =
              (* the same wrap-around distance as in the bit-vector case below,
                 for a byte counter modelled over the integers; 256 is the
                 modulus of the counter the program uses, which nothing in an
                 [Int] sort can supply. Off here and on for bit-vectors because
                 that is how the two measured on the C category of the
                 Termination Competition, not because the sorts differ in
                 principle -- the same goes for [tabs] just above. *)
              T_bool.ifte
                (Formula.mk_atom @@ T_int.mk_geq t1 (T_int.zero ()))
                t1
                (T_int.mk_sub (T_int.mk_int (Z.of_int 256)) t2)
            in
            (t1 :: t2 :: (if extra.int_abs_diff then [ tabs ] else []))
            @ if extra.int_wrap256_dist then [ tmod_dist8 ] else []
        | T_int.SInt, T_int.(Leq | Lt | Geq | Gt) ->
            let t1 = T_int.mk_sub rhs lhs in
            let t2 = T_int.mk_sub lhs rhs in
            [ t1; t2 ]
        | T_real.SReal, T_bool.(Eq | Neq) ->
            let t1 = T_real.mk_rsub rhs lhs in
            let t2 = T_real.mk_rsub lhs rhs in
            let tabs = T_bool.ifte (Formula.geq t1 (T_real.rzero ())) t1 t2 in
            t1 :: t2 :: (if extra.real_abs_diff then [ tabs ] else [])
        | T_real.SReal, T_real.(RLeq | RLt | RGeq | RGt) ->
            let t1 = T_real.mk_rsub rhs lhs in
            let t2 = T_real.mk_rsub lhs rhs in
            [ t1; t2 ]
        | T_bv.SBV size, T_bool.(Eq | Neq) ->
            let t1 = T_bv.mk_bvsub ~size rhs lhs in
            let t2 = T_bv.mk_bvsub ~size lhs rhs in
            let tabs =
              T_bool.ifte
                (Formula.mk_atom
                @@ T_bv.mk_bvgeq ~size ~signed:(Some true) t1
                     (T_bv.bvzero ~size ()))
                t1 t2
            in
            let tmod_dist8 =
              (* the forward distance around a counter that wraps at 256: the
                 ranking function a loop like [for (c = ...; c != target; c =
                 (c + 1) % 256)] needs, since the plain difference jumps
                 negative at the wrap. The 256 is the modulus of the *counter
                 the program models* -- a byte held in a wider machine word --
                 and not the modulus of the sort, which is why it cannot be
                 derived from [size]: substituting 2^size makes [mk_bvnum] wrap
                 it to zero, the false branch becomes [-t2 = t1], and the whole
                 conditional collapses into a copy of [t1] just below. That
                 collapse is also why the term is only offered above width 8 --
                 at width 8 or less 256 is already zero, and the copy survives
                 [dedup_keep_last] because it is a different term syntactically.
                 Bit extraction makes narrow widths common here. *)
              T_bool.ifte
                (Formula.mk_atom
                @@ T_bv.mk_bvgeq ~size ~signed:(Some true) t1
                     (T_bv.bvzero ~size ()))
                t1
                (T_bv.mk_bvsub ~size (T_bv.mk_bvnum ~size (Z.of_int 256)) t2)
            in
            let tmod_dist8_rev =
              T_bool.ifte
                (Formula.mk_atom
                @@ T_bv.mk_bvgeq ~size ~signed:(Some true) t2
                     (T_bv.bvzero ~size ()))
                t2
                (T_bv.mk_bvsub ~size (T_bv.mk_bvnum ~size (Z.of_int 256)) t1)
            in
            (t1 :: t2 :: (if extra.bv_abs_diff then [ tabs ] else []))
            @ (if T_bv.bits_of size > 8 then [ tmod_dist8 ] else [])
            @
            if T_bv.bits_of size > 8 && extra.bv_wrap256_dist_both then
              [ tmod_dist8_rev ]
            else []
        | T_bv.SBV size, T_bv.(BVLeq _ | BVLt _ | BVGeq _ | BVGt _) ->
            let t1 = T_bv.mk_bvsub ~size rhs lhs in
            let t2 = T_bv.mk_bvsub ~size lhs rhs in
            [ t1; t2 ]
        | _ -> [])
    | _ -> [])

let mk_decrease ~print ?(strict = true) tfp tsfp np params num_sort
    (rc, dc, ren_x_y, quals_x, num_txs, num_tys, sel_terms_x) =
  let templ_params_quals, hole_quals_map, holes =
    let templ_params_qualss, hole_quals_maps, holes =
      List.unzip3
      @@ List.init np ~f:(fun i ->
          let templ_params_quals, quals_x, hole =
            gen_hole_for_qualifiers ~print (params, quals_x)
          in
          let quals_y =
            List.map quals_x
              ~f:
                (Tuple2.map_snd ~f:(Tuple2.map_snd ~f:(Formula.rename ren_x_y)))
          in
          let hole_x_name = Ident.name_of_tvar hole ^ "_x" in
          let hole_y_name = Ident.name_of_tvar hole ^ "_y" in
          ( templ_params_quals,
            [
              (Ident.Tvar hole_x_name, quals_x);
              (Ident.Tvar hole_y_name, quals_y);
            ],
            (i, (mk_pvar_app hole_x_name params, mk_pvar_app hole_y_name params))
          ))
    in
    (Set.Poly.union_list templ_params_qualss, List.concat hole_quals_maps, holes)
  in
  let cert_r_x_ref = ref (fun _ _ -> Term.mk_dummy T_int.SInt) in
  let cert_disc_x_ref = ref (fun _ -> Formula.mk_true ()) in
  let cert_r_y_ref = ref (fun _ _ -> Term.mk_dummy T_int.SInt) in
  let cert_disc_y_ref = ref (fun _ -> Formula.mk_true ()) in
  let pred =
    let r_x i j =
      gen_sel_expr sel_terms_x rc.(i).(j).(Array.length rc.(i).(j) - 1)
      @@ T_irb.affine_exp_of num_sort rc.(i).(j) num_txs
    in
    cert_r_x_ref := r_x;
    let sel_terms_y = List.map sel_terms_x ~f:(Term.rename ren_x_y) in
    let r_y i j =
      gen_sel_expr sel_terms_y rc.(i).(j).(Array.length rc.(i).(j) - 1)
      @@ T_irb.affine_exp_of num_sort rc.(i).(j) num_tys
    in
    cert_r_y_ref := r_y;
    let d_x i j = T_irb.affine_exp_of num_sort dc.(i).(j) num_txs in
    let d_y i j = T_irb.affine_exp_of num_sort dc.(i).(j) num_tys in
    let disc_x i =
      Formula.and_of
      @@ (if false then []
          else [ fst @@ List.Assoc.find_exn ~equal:Stdlib.( = ) holes i ])
      @ List.init (List.nth_exn tfp.shp i) ~f:(fun j ->
          Formula.mk_atom
          @@ T_irb.geq_of num_sort (d_x i j) (T_irb.zero_of num_sort))
    in
    let disc_y i =
      Formula.and_of
      @@ (if false then []
          else [ snd @@ List.Assoc.find_exn ~equal:Stdlib.( = ) holes i ])
      @ List.init (List.nth_exn tfp.shp i) ~f:(fun j ->
          Formula.mk_atom
          @@ T_irb.geq_of num_sort (d_y i j) (T_irb.zero_of num_sort))
    in
    cert_disc_x_ref := disc_x;
    cert_disc_y_ref := disc_y;
    let d_y_geq_zero = Formula.or_of @@ List.init np ~f:disc_y in
    let ldec i j =
      let phi =
        Formula.or_of
        @@ List.init tfp.nl ~f:(fun k ->
            Formula.and_of
            @@ (Formula.mk_atom
               @@ T_irb.geq_of num_sort (r_x i k) (T_irb.zero_of num_sort))
               :: T_irb.gt_of num_sort (r_x i k) (r_y j k)
               :: List.init k ~f:(fun l ->
                   Formula.or_of
                     [
                       Formula.and_of
                         [
                           T_irb.gt_of num_sort (T_irb.zero_of num_sort)
                             (r_x i l);
                           T_irb.gt_of num_sort (T_irb.zero_of num_sort)
                             (r_y j l);
                         ];
                       Formula.mk_atom
                       @@ T_irb.geq_of num_sort (r_x i l) (r_y j l);
                     ]))
      in
      if strict then phi
      else
        Formula.or_of
          [
            phi;
            Formula.and_of
            @@ List.init tfp.nl ~f:(fun l ->
                Formula.or_of
                  [
                    Formula.and_of
                      [
                        T_irb.gt_of num_sort (T_irb.zero_of num_sort) (r_x i l);
                        T_irb.gt_of num_sort (T_irb.zero_of num_sort) (r_y j l);
                      ];
                    Formula.mk_atom @@ T_irb.geq_of num_sort (r_x i l) (r_y j l);
                  ]);
          ]
    in
    let pdec =
      Formula.or_of
      @@ List.init np ~f:(fun i ->
          Formula.and_of
          @@ disc_x i
             :: List.init np ~f:(fun j ->
                 Formula.mk_imply (disc_y j) (ldec i j)))
    in
    Formula.and_of [ d_y_geq_zero; pdec ]
  in
  let cert_r_x = !cert_r_x_ref and cert_disc_x = !cert_disc_x_ref in
  let cert_r_y = !cert_r_y_ref and cert_disc_y = !cert_disc_y_ref in
  let rfun_selectors_bounds =
    Formula.and_of
    @@ List.init np ~f:(fun i ->
        Formula.and_of
        @@ List.init tfp.nl ~f:(fun j ->
            let tx = rc.(i).(j).(Array.length rc.(i).(j) - 1) in
            Formula.and_of
            @@ Formula.mk_range tx Z.zero (Z.of_int @@ List.length sel_terms_x)))
  in
  let rfun_pos_neg_map, rfun_coeffs_bounds =
    let rfun_pos_neg_mapss, phiss =
      List.unzip
      @@ List.init np ~f:(fun i ->
          List.unzip
          @@ List.init tfp.nl ~f:(fun j ->
              mk_coeffs_bounds tsfp.norm_type
                (Array.to_list
                @@ Array.slice rc.(i).(j) 1 (Array.length rc.(i).(j) - 1))
                tsfp.lbrc tfp.ubrc tsfp.berc))
    in
    ( Set.Poly.union_list @@ List.map ~f:Set.Poly.union_list rfun_pos_neg_mapss,
      Formula.and_of @@ List.map ~f:Formula.and_of phiss )
  in
  let rfun_const_bounds =
    Formula.and_of
    @@ List.init np ~f:(fun i ->
        Formula.and_of
        @@ List.init tfp.nl ~f:(fun j ->
            mk_const_bounds
              rc.(i).(j).(0)
              None tfp.ubrd
              (Set.Poly.singleton Z.zero)))
  in
  let disc_pos_neg_map, disc_coeffs_bounds =
    let disc_pos_neg_maps, phis =
      List.unzip
      @@ List.init np ~f:(fun i ->
          let disc_pos_neg_maps, phis =
            List.unzip
            @@ List.init (List.nth_exn tfp.shp i) ~f:(fun j ->
                mk_coeffs_bounds tsfp.norm_type
                  (Array.to_list
                  @@ Array.slice dc.(i).(j) 1 (Array.length dc.(i).(j)))
                  tsfp.lbdc tfp.ubdc tsfp.bedc)
          in
          (Set.Poly.union_list disc_pos_neg_maps, Formula.and_of phis))
    in
    (Set.Poly.union_list disc_pos_neg_maps, Formula.and_of phis)
  in
  let disc_const_bounds =
    Formula.and_of
    @@ List.init np ~f:(fun i ->
        Formula.and_of
        @@ List.init (List.nth_exn tfp.shp i) ~f:(fun j ->
            mk_const_bounds dc.(i).(j).(0) None tfp.ubdd tfp.ds))
  in
  let templ_params =
    let templ_params_fun =
      Set.Poly.of_list
      @@ List.map ~f:(Term.let_var >> fst)
      @@ (List.concat_map ~f:Array.to_list
         @@ List.concat_map ~f:Array.to_list
         @@ Array.to_list rc)
      @ List.concat_map ~f:Array.to_list
      @@ List.concat_map ~f:Array.to_list
      @@ Array.to_list dc
    in
    Map.of_set_exn @@ Logic.of_old_sort_env_set
    @@ Set.Poly.union_list
         [
           rfun_pos_neg_map;
           disc_pos_neg_map;
           templ_params_fun;
           templ_params_quals;
         ]
  in
  let cert =
    let params_x, params_y = List.split_n params (List.length params / 2) in
    {
      cert_params_x = params_x;
      cert_params_y = params_y;
      cert_params_shared = [];
      cert_levels =
        [
          ( List.init np ~f:(fun i ->
                (cert_disc_x i, List.init tfp.nl ~f:(fun k -> cert_r_x i k))),
            List.init np ~f:(fun i ->
                (cert_disc_y i, List.init tfp.nl ~f:(fun k -> cert_r_y i k))) );
        ];
      cert_accepting = false;
    }
  in
  {
    templ_params;
    hole_quals_map;
    pred;
    cert;
    rfun_selectors_bounds;
    rfun_coeffs_bounds;
    rfun_const_bounds;
    disc_coeffs_bounds;
    disc_const_bounds;
  }

let gen_simplified_wf_predicate ~print tfp tsfp params : templ_wf_pred =
  assert (List.length params mod 2 = 0);
  let params_x, params_y = List.split_n params (List.length params / 2) in
  let ren_x_y, ren_y_x =
    ( ren_of_sort_env_list params_x params_y,
      ren_of_sort_env_list params_y params_x )
  in
  let quals_x = quals_over tfp.quals params_x in
  let sel_terms_x =
    sel_terms_of ~extra:tsfp.extra_terms quals_x
      (List.map ~f:(Term.rename ren_y_x) (size_fun_apps params @ tfp.terms))
  in
  let txs, tys =
    let irb_params = List.filter params ~f:(snd >> Term.is_irb_sort) in
    let size = List.length irb_params / 2 in
    let irb_params_x, irb_params_y = List.split_n irb_params size in
    let extra = tsfp.extra_terms in
    ( ts_of_sort_env_list ~extra irb_params_x tfp,
      ts_of_sort_env_list ~extra irb_params_y tfp )
  in
  let num_txs = List.map txs ~f:(fun t -> (t, Term.sort_of t)) in
  let num_tys = List.map tys ~f:(fun t -> (t, Term.sort_of t)) in
  let num_sort = T_irb.num_sort_of (num_txs @ num_tys) in
  let sel_terms_x =
    List.map sel_terms_x ~f:(fun t -> T_irb.cast (Term.sort_of t, num_sort) t)
  in
  print
  @@ lazy
       (sprintf "[gen_simplified_wf_predicate] sel_terms_x: %s"
          (String.concat_map_list ~sep:", " ~f:Term.str_of sel_terms_x));
  let np = List.length tfp.shp in
  let rc, dc =
    ( gen_params_2d num_sort np tfp.nl (List.length txs + 1 + 1 (*selector*)),
      gen_params_2d_flex num_sort np tfp.shp (List.length txs + 1) )
  in
  mk_decrease ~print tfp tsfp np params num_sort
    (rc, dc, ren_x_y, quals_x, num_txs, num_tys, sel_terms_x)

let find_and_update tbl key ~f =
  match Hashtbl.Poly.find tbl key with
  | Some data -> data
  | None ->
      let data = f key in
      Hashtbl.Poly.add_exn tbl ~key ~data;
      data

let mk_decrease ~print ?(strict = true) tfp tsfp np params num_sort
    (rc_x, dc_x, qd_x, tag_x, quals_x, num_txs, sel_terms_x)
    (rc_y, dc_y, qd_y, tag_y, quals_y, num_tys, sel_terms_y) =
  let templ_params_quals, hole_quals_map, holes =
    let templ_params_qualss, hole_quals_maps, holes =
      List.unzip3
      @@ List.init np ~f:(fun i ->
          let templ_params_quals_x, quals_x, hole_x =
            print
            @@ lazy
                 ("quals_x: "
                 ^ String.concat_map_list ~sep:", " ~f:Formula.str_of quals_x);
            gen_hole_for_qualifiers ~print ~qds:(Some qd_x.(i)) (params, quals_x)
          in
          let templ_params_quals_y, quals_y, hole_y =
            print
            @@ lazy
                 ("quals_y: "
                 ^ String.concat_map_list ~sep:", " ~f:Formula.str_of quals_y);
            gen_hole_for_qualifiers ~print ~qds:(Some qd_y.(i)) (params, quals_y)
          in
          let hole_x_name = Ident.name_of_tvar hole_x ^ "_x" in
          let hole_y_name = Ident.name_of_tvar hole_y ^ "_y" in
          ( Set.union templ_params_quals_x templ_params_quals_y,
            [
              (Ident.Tvar hole_x_name, quals_x);
              (Ident.Tvar hole_y_name, quals_y);
            ],
            (i, (mk_pvar_app hole_x_name params, mk_pvar_app hole_y_name params))
          ))
    in
    (Set.Poly.union_list templ_params_qualss, List.concat hole_quals_maps, holes)
  in
  let cert_r_x_ref = ref (fun _ _ -> Term.mk_dummy T_int.SInt) in
  let cert_disc_x_ref = ref (fun _ -> Formula.mk_true ()) in
  let cert_r_y_ref = ref (fun _ _ -> Term.mk_dummy T_int.SInt) in
  let cert_disc_y_ref = ref (fun _ -> Formula.mk_true ()) in
  let pred =
    let r_x i j =
      gen_sel_expr sel_terms_x rc_x.(i).(j).(Array.length rc_x.(i).(j) - 1)
      @@ T_irb.affine_exp_of num_sort rc_x.(i).(j) num_txs
    in
    cert_r_x_ref := r_x;
    let r_y i j =
      gen_sel_expr sel_terms_y rc_y.(i).(j).(Array.length rc_y.(i).(j) - 1)
      @@ T_irb.affine_exp_of num_sort rc_y.(i).(j) num_tys
    in
    cert_r_y_ref := r_y;
    let d_x i j = T_irb.affine_exp_of num_sort dc_x.(i).(j) num_txs in
    let d_y i j = T_irb.affine_exp_of num_sort dc_y.(i).(j) num_tys in
    let disc_x i =
      Formula.and_of
      @@ (fst @@ List.Assoc.find_exn ~equal:Stdlib.( = ) holes i)
         :: List.init (List.nth_exn tfp.shp i) ~f:(fun j ->
             Formula.mk_atom
             @@ T_irb.geq_of num_sort (d_x i j) (T_irb.zero_of num_sort))
    in
    let disc_y i =
      Formula.and_of
      @@ (snd @@ List.Assoc.find_exn ~equal:Stdlib.( = ) holes i)
         :: List.init (List.nth_exn tfp.shp i) ~f:(fun j ->
             Formula.mk_atom
             @@ T_irb.geq_of num_sort (d_y i j) (T_irb.zero_of num_sort))
    in
    cert_disc_x_ref := disc_x;
    cert_disc_y_ref := disc_y;
    let d_y_geq_zero = Formula.or_of @@ List.init np ~f:disc_y in
    let ldec i j =
      let phi =
        Formula.or_of
        @@ List.init tfp.nl ~f:(fun k ->
            Formula.and_of
            @@ (Formula.mk_atom
               @@ T_irb.geq_of num_sort (r_x i k) (T_irb.zero_of num_sort))
               :: T_irb.gt_of num_sort (r_x i k) (r_y j k)
               :: List.init k ~f:(fun l ->
                   Formula.or_of
                     [
                       Formula.and_of
                         [
                           T_irb.gt_of num_sort (T_irb.zero_of num_sort)
                             (r_x i l);
                           T_irb.gt_of num_sort (T_irb.zero_of num_sort)
                             (r_y j l);
                         ];
                       Formula.mk_atom
                       @@ T_irb.geq_of num_sort (r_x i l) (r_y j l);
                     ]))
      in
      if strict then phi
      else
        Formula.or_of
          [
            phi;
            Formula.and_of
            @@ List.init tfp.nl ~f:(fun l ->
                Formula.or_of
                  [
                    Formula.and_of
                      [
                        T_irb.gt_of num_sort (T_irb.zero_of num_sort) (r_x i l);
                        T_irb.gt_of num_sort (T_irb.zero_of num_sort) (r_y j l);
                      ];
                    Formula.mk_atom @@ T_irb.geq_of num_sort (r_x i l) (r_y j l);
                  ]);
          ]
    in
    let pdec =
      Formula.or_of
      @@ List.init np ~f:(fun i ->
          Formula.and_of
          @@ disc_x i
             :: List.init np ~f:(fun j ->
                 Formula.mk_imply (disc_y j) (ldec i j)))
    in
    Formula.and_of [ d_y_geq_zero; pdec ]
  in
  let cert_r_x = !cert_r_x_ref and cert_disc_x = !cert_disc_x_ref in
  let cert_r_y = !cert_r_y_ref and cert_disc_y = !cert_disc_y_ref in
  let rfun_selectors_bounds =
    Formula.and_of
    @@ List.init np ~f:(fun i ->
        Formula.and_of @@ List.concat
        @@ List.init tfp.nl ~f:(fun j ->
            Formula.mk_range
              rc_x.(i).(j).(Array.length rc_x.(i).(j) - 1)
              Z.zero
              (Z.of_int @@ List.length sel_terms_x)
            @ Formula.mk_range
                rc_y.(i).(j).(Array.length rc_y.(i).(j) - 1)
                Z.zero
                (Z.of_int @@ List.length sel_terms_y)))
  in
  let rfun_pos_neg_map, rfun_coeffs_bounds =
    let rfun_pos_neg_maps, phis =
      List.unzip
      @@ List.init np ~f:(fun i ->
          let rfun_pos_neg_maps_x, phis_x =
            List.unzip
            @@ List.init tfp.nl ~f:(fun j ->
                mk_coeffs_bounds tsfp.norm_type
                  (Array.to_list
                  @@ Array.slice rc_x.(i).(j) 1 (Array.length rc_x.(i).(j) - 1)
                  )
                  tsfp.lbrc tfp.ubrc tsfp.berc)
          in
          let rfun_pos_neg_maps_y, phis_y =
            if Stdlib.(tag_x = tag_y) then ([], [])
            else
              List.unzip
              @@ List.init tfp.nl ~f:(fun j ->
                  mk_coeffs_bounds tsfp.norm_type
                    (Array.to_list
                    @@ Array.slice rc_y.(i).(j) 1 (Array.length rc_y.(i).(j) - 1)
                    )
                    tsfp.lbrc tfp.ubrc tsfp.berc)
          in
          ( Set.Poly.union_list (rfun_pos_neg_maps_x @ rfun_pos_neg_maps_y),
            Formula.and_of (phis_x @ phis_y) ))
    in
    (Set.Poly.union_list rfun_pos_neg_maps, Formula.and_of phis)
  in
  let rfun_const_bounds =
    Formula.and_of
    @@ List.init np ~f:(fun i ->
        Formula.and_of
        @@ List.init tfp.nl ~f:(fun j ->
            mk_const_bounds
              rc_x.(i).(j).(0)
              None tfp.ubrd
              (Set.Poly.singleton Z.zero)))
    @
    if Stdlib.(tag_x = tag_y) then []
    else
      List.init np ~f:(fun i ->
          Formula.and_of
          @@ List.init tfp.nl ~f:(fun j ->
              mk_const_bounds
                rc_y.(i).(j).(0)
                None tfp.ubrd
                (Set.Poly.singleton Z.zero)))
  in
  let disc_pos_neg_map, disc_coeffs_bounds =
    let disc_pos_neg_maps, phis =
      List.unzip
      @@ List.init np ~f:(fun i ->
          let disc_pos_neg_maps_x, phis_x =
            List.unzip
            @@ List.init (List.nth_exn tfp.shp i) ~f:(fun j ->
                mk_coeffs_bounds tsfp.norm_type
                  (Array.to_list
                  @@ Array.slice dc_x.(i).(j) 1 (Array.length dc_x.(i).(j)))
                  tsfp.lbdc tfp.ubdc tsfp.bedc)
          in
          let disc_pos_neg_maps_y, phis_y =
            if Stdlib.(tag_x = tag_y) then ([], [])
            else
              List.unzip
              @@ List.init (List.nth_exn tfp.shp i) ~f:(fun j ->
                  mk_coeffs_bounds tsfp.norm_type
                    (Array.to_list
                    @@ Array.slice dc_y.(i).(j) 1 (Array.length dc_y.(i).(j)))
                    tsfp.lbdc tfp.ubdc tsfp.bedc)
          in
          ( Set.Poly.union_list (disc_pos_neg_maps_x @ disc_pos_neg_maps_y),
            Formula.and_of (phis_x @ phis_y) ))
    in
    (Set.Poly.union_list disc_pos_neg_maps, Formula.and_of phis)
  in
  let disc_const_bounds =
    Formula.and_of
    @@ List.init np ~f:(fun i ->
        Formula.and_of
        @@ List.init (List.nth_exn tfp.shp i) ~f:(fun j ->
            mk_const_bounds dc_x.(i).(j).(0) None tfp.ubdd tfp.ds))
    @
    if Stdlib.(tag_x = tag_y) then []
    else
      List.init np ~f:(fun i ->
          Formula.and_of
          @@ List.init (List.nth_exn tfp.shp i) ~f:(fun j ->
              mk_const_bounds dc_y.(i).(j).(0) None tfp.ubdd tfp.ds))
  in
  let templ_params =
    let templ_params_fun =
      Set.Poly.of_list
      @@ List.map ~f:(Term.let_var >> fst)
      @@ (List.concat_map ~f:Array.to_list
         @@ List.concat_map ~f:Array.to_list
         @@ Array.to_list rc_x)
      @ (List.concat_map ~f:Array.to_list
        @@ List.concat_map ~f:Array.to_list
        @@ Array.to_list rc_y)
      @ (List.concat_map ~f:Array.to_list
        @@ List.concat_map ~f:Array.to_list
        @@ Array.to_list dc_x)
      @ List.concat_map ~f:Array.to_list
      @@ List.concat_map ~f:Array.to_list
      @@ Array.to_list dc_y
    in
    Map.of_set_exn @@ Logic.of_old_sort_env_set
    @@ Set.Poly.union_list
         [
           rfun_pos_neg_map;
           disc_pos_neg_map;
           templ_params_fun;
           templ_params_quals;
         ]
  in
  let cert =
    let params_x, params_y = List.split_n params (List.length params / 2) in
    {
      cert_params_x = params_x;
      cert_params_y = params_y;
      cert_params_shared = [];
      cert_levels =
        [
          ( List.init np ~f:(fun i ->
                (cert_disc_x i, List.init tfp.nl ~f:(fun k -> cert_r_x i k))),
            List.init np ~f:(fun i ->
                (cert_disc_y i, List.init tfp.nl ~f:(fun k -> cert_r_y i k))) );
        ];
      cert_accepting = false;
    }
  in
  {
    templ_params;
    hole_quals_map;
    pred;
    cert;
    rfun_selectors_bounds;
    rfun_coeffs_bounds;
    rfun_const_bounds;
    disc_coeffs_bounds;
    disc_const_bounds;
  }

let gen_simplified_nwf_predicate ~print (rcs, dcs, qds) tfp tsfp
    ( params_shared,
      (tag_x : Ident.tvar),
      params_x,
      (tag_y : Ident.tvar),
      params_y ) (quals_x, terms_x) (quals_y, terms_y) : templ_wf_pred =
  let params = params_shared @ params_x @ params_y in
  let sel_terms_x =
    sel_terms_of ~extra:tsfp.extra_terms quals_x
      (size_fun_apps (params_shared @ params_x) @ terms_x)
  in
  let sel_terms_y =
    sel_terms_of ~extra:tsfp.extra_terms quals_y
      (size_fun_apps (params_shared @ params_y) @ terms_y)
  in
  print
  @@ lazy
       (sprintf "[gen_simplified_nwf_predicate] sel_terms_x: %s"
          (String.concat_map_list ~sep:", " ~f:Term.str_of sel_terms_x));
  print
  @@ lazy
       (sprintf "[gen_simplified_nwf_predicate] sel_terms_y: %s"
          (String.concat_map_list ~sep:", " ~f:Term.str_of sel_terms_y));
  let num_txs, num_tys =
    let txs, tys =
      let extra = tsfp.extra_terms in
      ( ts_of_sort_env_list ~extra (params_shared @ params_x) tfp,
        ts_of_sort_env_list ~extra (params_shared @ params_y) tfp )
    in
    ( List.map txs ~f:(fun t -> (t, Term.sort_of t)),
      List.map tys ~f:(fun t -> (t, Term.sort_of t)) )
  in
  let num_sort = T_irb.num_sort_of (num_txs @ num_tys) in
  let sel_terms_x =
    List.map sel_terms_x ~f:(fun t -> T_irb.cast (Term.sort_of t, num_sort) t)
  in
  let sel_terms_y =
    List.map sel_terms_y ~f:(fun t -> T_irb.cast (Term.sort_of t, num_sort) t)
  in
  let np = List.length tfp.shp in
  let rc_x, rc_y, dc_x, dc_y, qd_x, qd_y =
    ( find_and_update rcs tag_x ~f:(fun _ ->
          gen_params_2d num_sort np tfp.nl
            (List.length num_txs + 1 + 1 (*selector*))),
      find_and_update rcs tag_y ~f:(fun _ ->
          gen_params_2d num_sort np tfp.nl
            (List.length num_tys + 1 + 1 (*selector*))),
      find_and_update dcs tag_x ~f:(fun _ ->
          gen_params_2d_flex num_sort np tfp.shp (List.length num_txs + 1)),
      find_and_update dcs tag_y ~f:(fun _ ->
          gen_params_2d_flex num_sort np tfp.shp (List.length num_tys + 1)),
      find_and_update qds tag_x ~f:(fun _ ->
          (* qualifier keys are integer-sorted whatever [num_sort] is:
             [gen_from_qualifiers] compares each key with the integer 0, and
             [gen_params_1d] gives the first parameter [num_sort] when it is
             a bit-vector sort, which made a key a word that the instantiated
             template compared with an integer *)
          gen_params_1d T_int.SInt np (List.length quals_x)),
      find_and_update qds tag_y ~f:(fun _ ->
          (* qualifier keys are integer-sorted whatever [num_sort] is:
             [gen_from_qualifiers] compares each key with the integer 0, and
             [gen_params_1d] gives the first parameter [num_sort] when it is
             a bit-vector sort, which made a key a word that the instantiated
             template compared with an integer *)
          gen_params_1d T_int.SInt np (List.length quals_y)) )
  in
  let t =
    mk_decrease ~print ~strict:true tfp tsfp np params num_sort
      (rc_x, dc_x, qd_x, tag_x, quals_x, num_txs, sel_terms_x)
      (rc_y, dc_y, qd_y, tag_y, quals_y, num_tys, sel_terms_y)
  in
  (* the certificate's parameter split is the family's, not half and half *)
  {
    t with
    cert =
      {
        t.cert with
        cert_params_shared = params_shared;
        cert_params_x = params_x;
        cert_params_y = params_y;
      };
  }

let merge_list op ts =
  List.fold ~init:(List.hd_exn ts) (List.tl_exn ts) ~f:(fun t1 t2 ->
      {
        templ_params = Map.force_merge t1.templ_params t2.templ_params;
        hole_quals_map = t1.hole_quals_map @ t2.hole_quals_map;
        pred = op [ t1.pred; t2.pred ];
        (* a combination of two templates has no single ranking function:
           an empty certificate means "none" *)
        cert = { t1.cert with cert_levels = [] };
        rfun_selectors_bounds =
          Formula.and_of [ t1.rfun_selectors_bounds; t2.rfun_selectors_bounds ];
        rfun_coeffs_bounds =
          Formula.and_of [ t1.rfun_coeffs_bounds; t2.rfun_coeffs_bounds ];
        rfun_const_bounds =
          Formula.and_of [ t1.rfun_const_bounds; t2.rfun_const_bounds ];
        disc_coeffs_bounds =
          Formula.and_of [ t1.disc_coeffs_bounds; t2.disc_coeffs_bounds ];
        disc_const_bounds =
          Formula.and_of [ t1.disc_const_bounds; t2.disc_const_bounds ];
      })

(* [gen_simplified_parity_predicate ?nested_levels ...]: the template of the
   parity relation from a state of [tag_x] to one of [tag_y].  With [L] the
   number of ranking components the left tag's priority compares, the
   relation holds when the measure decreases lexicographically: strictly at
   some level [i < L] and non-strictly at every level below it, and, at an
   accepting priority, also when it decreases non-strictly at all [L] levels.

   By default that is written as the disjunction over the levels,
   [s_0 \/ (s_1 /\ n_0) \/ (s_2 /\ n_0 /\ n_1) \/ ...], which builds [L]
   strict and [L(L-1)/2] non-strict decrease templates ([+ L] more when
   accepting): 15 at [L = 5], each a full piecewise template over both tags.
   With [nested_levels] it is written in the nested form
   [s_0 \/ (n_0 /\ (s_1 \/ (n_1 /\ ... (s_(L-1) [\/ n_(L-1)]))))], which
   builds each [s_i] and each [n_j] once: [2L - 1] templates ([2L]
   accepting).  The two are the same formula up to distributivity, and every
   non-strict template at level [j] is the same formula however many times it
   is built: its ranking, discriminator and qualifier parameters are the
   tag's shared ones ([rcs], [dcs], [qds]), and only the names of its
   qualifier holes are fresh, each hole standing for the same selection over
   the same parameters.  So the relation, its parameters and its bounds are
   unchanged; what changes is the size of every constraint an example of the
   relation produces, and the order in which fresh names are drawn.  The
   certificate is built from the strict templates in both forms. *)
let gen_simplified_parity_predicate ?(nested_levels = false) ~print
    (rcs, dcs, qds) (max_pri, sigma, trunc, acc_set) tfp tsfp
    ((tag_x : Ident.tvar), params_x, (tag_y : Ident.tvar), params_y)
    (quals_x, terms_x) (quals_y, terms_y) : templ_wf_pred =
  let params = params_x @ params_y in
  let extra = tsfp.extra_terms in
  let sel_terms_x = sel_terms_of ~extra quals_x (size_fun_apps params_x @ terms_x) in
  let sel_terms_y = sel_terms_of ~extra quals_y (size_fun_apps params_y @ terms_y) in
  print
  @@ lazy
       (sprintf "[gen_simplified_parity_predicate] sel_terms_x: %s"
          (String.concat_map_list ~sep:", " ~f:Term.str_of sel_terms_x));
  print
  @@ lazy
       (sprintf "[gen_simplified_parity_predicate] sel_terms_y: %s"
          (String.concat_map_list ~sep:", " ~f:Term.str_of sel_terms_y));
  let num_txs, num_tys =
    let txs, tys =
      (ts_of_sort_env_list ~extra params_x tfp, ts_of_sort_env_list ~extra params_y tfp)
    in
    ( List.map txs ~f:(fun t -> (t, Term.sort_of t)),
      List.map tys ~f:(fun t -> (t, Term.sort_of t)) )
  in
  let num_sort = T_irb.num_sort_of (num_txs @ num_tys) in
  let sel_terms_x =
    List.map sel_terms_x ~f:(fun t -> T_irb.cast (Term.sort_of t, num_sort) t)
  in
  let sel_terms_y =
    List.map sel_terms_y ~f:(fun t -> T_irb.cast (Term.sort_of t, num_sort) t)
  in
  let np = List.length tfp.shp in
  let rc_x, rc_y, dc_x, dc_y, qd_x, qd_y =
    ( find_and_update rcs tag_x ~f:(fun _ ->
          Array.init max_pri ~f:(fun _ ->
              gen_params_2d num_sort np tfp.nl
                (List.length num_txs + 1 + 1 (*selector*)))),
      find_and_update rcs tag_y ~f:(fun _ ->
          Array.init max_pri ~f:(fun _ ->
              gen_params_2d num_sort np tfp.nl
                (List.length num_tys + 1 + 1 (*selector*)))),
      find_and_update dcs tag_x ~f:(fun _ ->
          Array.init max_pri ~f:(fun _ ->
              gen_params_2d_flex num_sort np tfp.shp (List.length num_txs + 1))),
      find_and_update dcs tag_y ~f:(fun _ ->
          Array.init max_pri ~f:(fun _ ->
              gen_params_2d_flex num_sort np tfp.shp (List.length num_tys + 1))),
      find_and_update qds tag_x ~f:(fun _ ->
          (* qualifier keys are integer-sorted whatever [num_sort] is:
             [gen_from_qualifiers] compares each key with the integer 0, and
             [gen_params_1d] gives the first parameter [num_sort] when it is
             a bit-vector sort, which made a key a word that the instantiated
             template compared with an integer *)
          gen_params_1d T_int.SInt np (List.length quals_x)),
      find_and_update qds tag_y ~f:(fun _ ->
          (* qualifier keys are integer-sorted whatever [num_sort] is:
             [gen_from_qualifiers] compares each key with the integer 0, and
             [gen_params_1d] gives the first parameter [num_sort] when it is
             a bit-vector sort, which made a key a word that the instantiated
             template compared with an integer *)
          gen_params_1d T_int.SInt np (List.length quals_y)) )
  in
  print
  @@ lazy (Ident.name_of_tvar tag_x ^ ": " ^ Int.to_string (List.length quals_x));
  print
  @@ lazy (Ident.name_of_tvar tag_y ^ ": " ^ Int.to_string (List.length quals_y));
  (* [pri] is the reassigned priority of the left tag and [pril] the number of
     ranking components it compares, which is [pri] itself or, when the
     components are packed in pairs, its half rounded up.  Acceptance is a
     property of [pri] and never of [pril]: packing maps an odd priority and
     the even one above it to the same component count, so testing [pril]
     made a least-fixpoint predicate of priority 3 accept a non-strict
     decrease and a greatest-fixpoint one of priority 2 demand a strict one
     (Kura and Unno, Def. 7.8: strict when the priority is odd, non-strict
     when it is even, at component [ceil (pri/2)]) *)
  let pri = Map.Poly.find_exn sigma tag_x in
  let pril = trunc pri in
  let accepting = Set.mem acc_set pri in
  let decrease ~strict j =
    mk_decrease ~print ~strict tfp tsfp np params num_sort
      (rc_x.(j), dc_x.(j), qd_x, tag_x, quals_x, num_txs, sel_terms_x)
      (rc_y.(j), dc_y.(j), qd_y, tag_y, quals_y, num_tys, sel_terms_y)
  in
  if nested_levels && pril >= 1 then (
    (* built in the default form's order of first use: [n_0 ... n_(i-1)]
       before [s_i], and the accepting chain's last [n_(L-1)] after them *)
    let stricts = Array.create ~len:pril None in
    let nonstricts = Array.create ~len:pril None in
    for i = 0 to pril - 1 do
      if i >= 1 then nonstricts.(i - 1) <- Some (decrease ~strict:false (i - 1));
      stricts.(i) <- Some (decrease ~strict:true i)
    done;
    if accepting then
      nonstricts.(pril - 1) <- Some (decrease ~strict:false (pril - 1));
    let s i = Option.value_exn stricts.(i) in
    let n j = Option.value_exn nonstricts.(j) in
    let innermost =
      if accepting then merge_list Formula.or_of [ s (pril - 1); n (pril - 1) ]
      else s (pril - 1)
    in
    let templ =
      List.fold_right (List.init (pril - 1) ~f:Fn.id) ~init:innermost
        ~f:(fun i acc ->
          merge_list Formula.or_of
            [ s i; merge_list Formula.and_of [ n i; acc ] ])
    in
    let cert =
      {
        cert_params_shared = [];
        cert_params_x = params_x;
        cert_params_y = params_y;
        cert_levels =
          List.init pril ~f:(fun i -> List.hd_exn (s i).cert.cert_levels);
        cert_accepting = accepting;
      }
    in
    { templ with cert })
  else
  (* level [i]: strict decrease at priority [i], non-strict at every lower
     one; the strict template's certificate carries the level's ranking
     pieces (the lower ones are generated first, as the original
     [strict :: lower] did, to keep the fresh names in the same order) *)
  let levels =
    List.init pril ~f:(fun i ->
        let lower =
          List.init i ~f:(fun j ->
              mk_decrease ~print ~strict:false tfp tsfp np params num_sort
                (rc_x.(j), dc_x.(j), qd_x, tag_x, quals_x, num_txs, sel_terms_x)
                (rc_y.(j), dc_y.(j), qd_y, tag_y, quals_y, num_tys, sel_terms_y))
        in
        let strict =
          mk_decrease ~print ~strict:true tfp tsfp np params num_sort
            (rc_x.(i), dc_x.(i), qd_x, tag_x, quals_x, num_txs, sel_terms_x)
            (rc_y.(i), dc_y.(i), qd_y, tag_y, quals_y, num_tys, sel_terms_y)
        in
        (merge_list Formula.and_of (strict :: lower), strict.cert))
  in
  let templ = merge_list Formula.or_of (List.map levels ~f:fst) in
  let cert =
    {
      cert_params_shared = [];
      cert_params_x = params_x;
      cert_params_y = params_y;
      cert_levels = List.map levels ~f:(fun (_, c) -> List.hd_exn c.cert_levels);
      cert_accepting = accepting;
    }
  in
  let templ =
    if accepting then
      merge_list Formula.or_of
      @@ [
           templ;
           merge_list Formula.and_of
           @@ List.init pril ~f:(fun j ->
               mk_decrease ~print ~strict:false tfp tsfp np params num_sort
                 (rc_x.(j), dc_x.(j), qd_x, tag_x, quals_x, num_txs, sel_terms_x)
                 (rc_y.(j), dc_y.(j), qd_y, tag_y, quals_y, num_tys, sel_terms_y));
         ]
    else templ
  in
  { templ with cert }

(** Templates for quantitative predicate variables *)

type templ_quant_pred = {
  templ_params : sort_env_map;
  templ_constrs : Formula.t list;
  quant_pred : Term.t;
}

let mk_affine ?(coeffs = None) terms =
  (* The coefficients are prefixed names, which are not fresh against the
     variables of [terms]; a program variable spelled like one would be
     identified with a coefficient, so draw past the terms' variables. *)
  let taken =
    lazy (Set.Poly.union_list (List.map terms ~f:Term.tvs_of))
  in
  let templ_params_list =
    List.init
      (List.length terms + 1)
      ~f:(fun _ ->
        ( (*Ident.mk_fresh_parameter ()*)
          Ident.mk_fresh_tvar_avoiding ~prefix:"param"
            ~taken:(fun v -> Set.mem (Lazy.force taken) v)
            (),
          T_real.SReal ))
  in
  let cs = Term.of_sort_env templ_params_list in
  (match coeffs with None -> () | Some r -> r := !r @ List.tl_exn cs);
  {
    templ_params = Map.Poly.of_alist_exn templ_params_list;
    templ_constrs = [];
    quant_pred =
      List.fold2_exn ~init:(List.hd_exn cs) (List.tl_exn cs) terms
        ~f:(fun acc c t -> T_real.mk_radd acc (T_real.mk_rmul c t));
  }

let terms_of degree args =
  Set.to_list
  @@ Set.Poly.filter_map
       (Set.subsets_with_duplicates (Term.of_sort_env args) degree)
       ~f:(function [] -> None | t :: ts -> Some (T_real.mk_rprod t ts))

(* [ite_cond_decided path c]: [Some b] when the if-then-else condition [c]
   takes the value [b] at every state where all the formulas of [path] hold,
   as seen by one of two cheap sound tests, and [None] otherwise (also when
   the tests cannot tell).  The tests: [c], or its negation, is one of
   [path]'s formulas; or substituting for each variable [x] that a formula
   [x = t] of [path] pins to a variable-free [t] makes [c] simplify to a
   truth value.  Assumes [path]'s formulas are over the same variables as
   [c] and none binds them.  Why: a body that tests one variable against
   constants as a product or sum of indicator conditionals
   ([(if x = 2 then 1 else 0) * a + (if x != 2 then 1 else 0) * b]) lifts to
   a tree that tests the same condition again under each of its own
   branches, whose leaves double with every test; the decided tests are the
   ones whose other branch no state reaches. *)
let ite_cond_decided path c =
  let same phi psi =
    phys_equal phi psi
    || try Stdlib.(phi = psi) with Invalid_argument _ -> false
  in
  match c with
  | Term.FunApp (T_bool.Formula phi, [], _) -> (
      let nphi = Formula.negate phi in
      if List.exists path ~f:(same phi) then Some true
      else if List.exists path ~f:(same nphi) then Some false
      else
        let pins =
          List.filter_map path ~f:(function
            | Formula.Atom
                (Atom.App (Predicate.Psym T_bool.Eq, [ t1; t2 ], _), _) -> (
                match (t1, t2) with
                | Term.Var (x, _, _), t when Set.is_empty (Term.fvs_of t) ->
                    Some (x, t)
                | t, Term.Var (x, _, _) when Set.is_empty (Term.fvs_of t) ->
                    Some (x, t)
                | _ -> None)
            | _ -> None)
        in
        match Map.Poly.of_alist_reduce pins ~f:(fun t _ -> t) with
        | sub when Map.is_empty sub -> None
        | sub
          when not
                 (Set.exists (Formula.fvs_of phi) ~f:(Map.Poly.mem sub)) ->
            None
        | sub -> (
            match Evaluator.simplify (Formula.subst sub phi) with
            | phi' when Formula.is_true phi' -> Some true
            | phi' when Formula.is_false phi' -> Some false
            | _ -> None
            | exception exn_ when not (Common.Timer.is_async exn_) -> None))
  | _ -> None

(* [path_push path c b]: [path] extended with the fact that the condition
   [c] took the value [b]; unchanged when [c] is not a formula term *)
let path_push path c b =
  match c with
  | Term.FunApp (T_bool.Formula phi, [], _) ->
      (if b then phi else Formula.negate phi) :: path
  | _ -> path

(* [lift_ites_over_arith argvars t]: [t] with every if-then-else whose condition
   mentions only [argvars] and that is an operand of real negation, addition,
   subtraction or multiplication moved above that operation,
   [f (.., if c then a else b, ..) = if c then f (.., a, ..) else f (.., b, ..)],
   until no such operand is left.  Exact: both sides take the same value at
   every state.  Only those four symbols are crossed: none binds a variable,
   so a condition means the same above them.  Every other subterm (a
   function application, an integral, an ite whose condition mentions
   another variable) is left as it is.  An argument-only condition that the
   conditions above it decide ([ite_cond_decided]) is replaced by the branch
   it selects, which is exact on every state reaching it; so the number of
   leaves of the result is at most the product, over each crossed
   operation, of its operands' leaf counts, and a condition is tested at
   most once on a path when the tests above can tell. *)
let lift_ites_over_arith argvars t =
  let liftable c = Set.is_subset (Term.fvs_of c) ~of_:argvars in
  let rec lift path t =
    match t with
    | Term.FunApp (T_bool.IfThenElse, [ c; t1; t2 ], info) -> (
        match if liftable c then ite_cond_decided path c else None with
        | Some true -> lift path t1
        | Some false -> lift path t2
        | None ->
            let p1, p2 =
              if liftable c then (path_push path c true, path_push path c false)
              else (path, path)
            in
            Term.mk_fsym_app ~info T_bool.IfThenElse
              [ c; lift p1 t1; lift p2 t2 ])
    | Term.FunApp
        ( ((T_real.RNeg | T_real.RAdd | T_real.RSub | T_real.RMul) as sym),
          ts,
          info ) ->
        (* [go path pre rest]: [sym] applied to [List.rev pre @ rest], whose
           operands in [pre] are not liftable ites, on the states where
           [path] holds *)
        let rec go path pre = function
          | [] -> Term.mk_fsym_app ~info sym (List.rev pre)
          | Term.FunApp (T_bool.IfThenElse, [ c; a; b ], info') :: rest
            when liftable c -> (
              match ite_cond_decided path c with
              | Some true -> go path pre (a :: rest)
              | Some false -> go path pre (b :: rest)
              | None ->
                  Common.ActCensus.note "templ.lift_arith_ites";
                  Term.mk_fsym_app ~info:info' T_bool.IfThenElse
                    [
                      c;
                      go (path_push path c true) pre (a :: rest);
                      go (path_push path c false) pre (b :: rest);
                    ])
          | t :: rest -> go path (t :: pre) rest
        in
        go path [] (List.map ts ~f:(lift path))
    | _ -> t
  in
  lift [] t

(* With [use_orig_ite], [body]'s if-then-else structure is kept and each leaf
   becomes an affine template; [annot_branches_follow_ite] and
   [cond_branches_follow_ite] say whether the branches an annotation or one of
   the [num_conds] template conditions selects are built that way too or as one
   affine template.  Without [use_orig_ite] both are one affine template, so
   the two flags change nothing.  With [use_orig_ite], a non-ite subterm of
   [body] that [fixed_leaf] accepts is kept as itself (no parameter) instead of
   becoming an affine template; the default accepts none.  Assumes such a leaf
   is a real-sorted term over [args].  With [use_orig_ite] and
   [lift_arith_ites], the structure kept is that of [body] after
   [lift_ites_over_arith], so a condition that is an operand of arithmetic (a
   weight times a conditional) splits the template as a top-level one does;
   off, such a conditional is inside a leaf and the template does not depend
   on its condition. *)
let gen_quant_template ?(coeffs = None) ?(annot_branches_follow_ite = false)
    ?(cond_branches_follow_ite = true) ?(fixed_leaf = fun _ -> false)
    ?(lift_arith_ites = false) ~use_orig_ite ~num_conds ~cond_degree
    ~term_degree args body annots :
    templ_quant_pred =
  (* a body's condition over a variable that is not an argument (a sample
     of an integral, a let-bound name, a universally quantified variable of
     the constraint) is not a condition on the function's arguments: copying
     it would make the template depend on that variable, so the subterm is a
     leaf *)
  let argvars = Set.Poly.of_list (List.map args ~f:fst) in
  let body =
    if use_orig_ite && lift_arith_ites then lift_ites_over_arith argvars body
    else body
  in
  (* [path]: the conditions taken above, true on every state reaching the
     subterm; a condition they decide keeps only the branch it selects
     ([ite_cond_decided]), since no state reaches the other one and its leaf
     would only add parameters that no constraint can use *)
  let rec aux_under path = function
    | Term.FunApp (T_bool.IfThenElse, [ cond; t1; t2 ], _)
      when use_orig_ite && Set.is_subset (Term.fvs_of cond) ~of_:argvars -> (
        match ite_cond_decided path cond with
        | Some true -> aux_under path t1
        | Some false -> aux_under path t2
        | None ->
            let t1' = aux_under (path_push path cond true) t1 in
            let t2' = aux_under (path_push path cond false) t2 in
            {
              templ_params = Map.force_merge t1'.templ_params t2'.templ_params;
              templ_constrs = t1'.templ_constrs @ t2'.templ_constrs;
              quant_pred =
                T_bool.mk_if_then_else cond t1'.quant_pred t2'.quant_pred;
            })
    | t when use_orig_ite && fixed_leaf t ->
        { templ_params = Map.Poly.empty; templ_constrs = []; quant_pred = t }
    | _ -> mk_affine ~coeffs @@ terms_of term_degree args
  in
  let aux = aux_under [] in
  let init =
    List.fold_right annots ~init:(aux body) ~f:(fun cond t ->
        let t' =
          if annot_branches_follow_ite then aux body
          else mk_affine ~coeffs @@ terms_of term_degree args
        in
        {
          templ_params =
            Map.force_merge_list [ t'.templ_params; t.templ_params ];
          templ_constrs = t'.templ_constrs @ t.templ_constrs;
          quant_pred =
            T_bool.mk_if_then_else (T_bool.of_formula cond) t'.quant_pred
              t.quant_pred;
        })
  in
  List.fold_right (List.init num_conds ~f:Fn.id) ~init ~f:(fun _ t ->
      let cond = mk_affine @@ terms_of cond_degree args in
      let t' =
        if cond_branches_follow_ite then aux body
        else mk_affine ~coeffs @@ terms_of term_degree args
      in
      {
        templ_params =
          Map.force_merge_list
            [ cond.templ_params; t'.templ_params; t.templ_params ];
        templ_constrs = cond.templ_constrs @ t'.templ_constrs @ t.templ_constrs;
        quant_pred =
          T_bool.mk_if_then_else
            (T_bool.of_formula @@ Formula.geq cond.quant_pred (T_real.rzero ()))
            t'.quant_pred t.quant_pred;
      })

let gen_quant_pc_template conds terms =
  let rest, last = List.rest_last terms in
  snd
  @@ List.fold_right rest
       ~init:(List.rev conds, last)
       ~f:(fun t1 (conds, t2) ->
         ( List.tl_exn conds,
           T_bool.mk_if_then_else
             (T_bool.of_formula
             @@ Formula.geq (List.hd_exn conds) (T_real.rzero ()))
             t1 t2 ))

let underapprox_of ~cond_degree ~term_degree args t =
  let res =
    match term_degree with
    | None ->
        { templ_params = Map.Poly.empty; templ_constrs = []; quant_pred = t }
    | Some term_degree ->
        let rec aux = function
          | Term.FunApp (T_bool.IfThenElse, [ cond; t1; t2 ], _) ->
              let t1' = aux t1 in
              let t2' = aux t2 in
              {
                templ_params = Map.force_merge t1'.templ_params t2'.templ_params;
                templ_constrs = t1'.templ_constrs @ t2'.templ_constrs;
                quant_pred =
                  T_bool.mk_if_then_else cond t1'.quant_pred t2'.quant_pred;
              }
          | Term.FunApp (T_real.RAdd, [ t1; t2 ], _) ->
              let t1' = aux t1 in
              let t2' = aux t2 in
              {
                templ_params = Map.force_merge t1'.templ_params t2'.templ_params;
                templ_constrs = t1'.templ_constrs @ t2'.templ_constrs;
                quant_pred = T_real.mk_radd t1'.quant_pred t2'.quant_pred;
              }
          | Term.FunApp
              (FVar ((Ident.Tvar ("min" | "max") as fvar), sargs, sret), args, _)
            ->
              let args = List.map args ~f:aux in
              {
                templ_params =
                  Map.force_merge_list
                    (List.map args ~f:(fun a -> a.templ_params));
                templ_constrs =
                  List.concat_map args ~f:(fun a -> a.templ_constrs);
                quant_pred =
                  Term.mk_fvar_app fvar sargs sret
                    (List.map args ~f:(fun a -> a.quant_pred));
              }
          | t ->
              let c =
                mk_affine (* ToDo: support conditional expressions *)
                @@ terms_of term_degree args
              in
              {
                templ_params = c.templ_params;
                templ_constrs =
                  c.templ_constrs
                  @ Formula.mk_range_real c.quant_pred Q.zero Q.one;
                quant_pred = T_real.mk_rmul c.quant_pred t;
              }
        in
        aux t
  in
  match cond_degree with
  | None -> (None, res)
  | Some cond_degree ->
      let cond = mk_affine @@ terms_of cond_degree args in
      ( Some cond.quant_pred,
        {
          templ_params = Map.force_merge res.templ_params cond.templ_params;
          templ_constrs = res.templ_constrs @ cond.templ_constrs;
          quant_pred =
            T_bool.mk_if_then_else
              (T_bool.of_formula
              @@ Formula.geq cond.quant_pred (T_real.rzero ()))
              res.quant_pred (T_real.rzero ());
        } )
