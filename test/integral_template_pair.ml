(* Check that a uniform scalar integral candidate is derived from the same
   integrand template, including its coefficient parameters and bound clauses.
   These checks do not certify the source-to-constraint translation. *)
open Core
open Ast
open Ast.LogicOld

let checks = ref 0

let check name b =
  incr checks;
  if not b then failwith name

let tf : Templ.fun_tfp =
  {
    consts = [];
    terms = [];
    quals = [];
    shp = [ 1 ];
    depth = 0;
    ext = 0;
    ubec = None;
    ubed = None;
    es = Set.Poly.empty;
    ubcc = None;
    ubcd = None;
    cs = Set.Poly.empty;
  }

let x = Ident.Tvar "context"
let y = Ident.Tvar "sample"
let v = Ident.Tvar "result"
let params = [ (x, T_real.SReal); (y, T_real.SReal); (v, T_real.SReal) ]

let generate tf params lhs =
  Templ.gen_scalar_uniform_integ_pair ~print:(fun _ -> ()) ~ignore_bool:true
    ~enable_lhs_param:lhs tf params

let () =
  List.iter [ false; true ] ~f:(fun lhs ->
      List.iter [ [ 1 ]; [ 1; 1 ] ] ~f:(fun shp ->
          let p, q, qparams = Option.value_exn (generate { tf with shp } params lhs) in
          check "integral argument list" Stdlib.(qparams = [ (x, T_real.SReal); (v, T_real.SReal) ]);
          check "coefficient identities shared" (phys_equal p.templ_params q.templ_params);
          check "qualifier selections shared" (phys_equal p.hole_quals_map q.hole_quals_map);
          check "expression bounds shared" (phys_equal p.expr_coeffs_bounds q.expr_coeffs_bounds);
          check "lhs bounds shared" (phys_equal p.expr_selectors_bounds q.expr_selectors_bounds);
          let midpoint = Formula.subst
              (Map.Poly.singleton y (T_real.mk_real Q.(one / of_int 2))) p.pred in
          check "integral is exact symbolic midpoint" Stdlib.(q.pred = midpoint);
          check "sample absent from integral candidate" (not (Set.mem (Formula.tvs_of q.pred) y));
          check "context retained" (Set.mem (Formula.tvs_of q.pred) x);
          check "result retained" (Set.mem (Formula.tvs_of q.pred) v)));
  check "duplicate binder refused" (Option.is_none (generate tf [ (y, T_real.SReal); (y, T_real.SReal) ] false));
  check "integer sample refused" (Option.is_none (generate tf [ (y, T_int.SInt); (v, T_real.SReal) ] false));
  check "integer result refused" (Option.is_none (generate tf [ (y, T_real.SReal); (v, T_int.SInt) ] false));
  check "tuple result refused" (Option.is_none (generate tf [ (y, T_real.SReal); (v, T_tuple.STuple [ T_real.SReal ]) ] false));
  check "missing sample refused" (Option.is_none (generate tf [ (v, T_real.SReal) ] false));
  check "empty params refused" (Option.is_none (generate tf [] false));
  let result_guard =
    Formula.geq (Term.mk_var v T_real.SReal) (T_real.rzero ())
  in
  check "result-dependent piece selection refused"
    (Option.is_none
       (generate { tf with shp = [ 1; 1 ]; quals = [ result_guard ] } params false));
  let context_guard =
    Formula.geq (Term.mk_var x T_real.SReal) (T_real.rzero ())
  in
  let sample_guard =
    Formula.geq (Term.mk_var y T_real.SReal) (T_real.rzero ())
  in
  List.iter [ false; true ] ~f:(fun lhs ->
      let p, q, _ = Option.value_exn
          (generate { tf with shp = [ 1; 1 ]; quals = [ context_guard ] }
             params lhs) in
      check "context qualifier retained"
        (List.exists p.hole_quals_map ~f:(fun (_, quals) ->
             List.exists quals ~f:(fun (_, (_, phi)) ->
                 Stdlib.(phi = context_guard))));
      check "nonempty qualifier selections shared"
        (phys_equal p.hole_quals_map q.hole_quals_map);
      check "selected qualifiers independent of sample and result"
        (List.for_all p.hole_quals_map ~f:(fun (_, quals) ->
             List.for_all quals ~f:(fun (_, (_, phi)) ->
                 let vs = Formula.tvs_of phi in
                 not (Set.mem vs y || Set.mem vs v))));
      let discriminator_count = ref 0 in
      let independent = ref true in
      Formula.iter_term p.pred ~f:(function
          | Term.FunApp (T_bool.IfThenElse, [ cond; _; _ ], _) ->
              incr discriminator_count;
              Formula.iter_atom (Formula.of_bool_term cond) ~f:(fun atom ->
                  (* Hole applications include the formal sample argument,
                     but their selected qualifiers were checked above. *)
                  if not (Atom.is_pvar_app atom) then
                    let vs = Atom.tvs_of atom in
                    if Set.mem vs y || Set.mem vs v then independent := false)
          | _ -> ());
      check "piece discriminator inspected" (!discriminator_count > 0);
      check "numeric piece discriminators independent" !independent;
      let sample_filtered, _, _ = Option.value_exn
          (generate { tf with shp = [ 1; 1 ]; quals = [ sample_guard ] }
             params lhs) in
      check "sample-dependent qualifier excluded before pairing"
        (List.for_all sample_filtered.hole_quals_map ~f:(fun (_, quals) ->
             List.is_empty quals));
      let nonlinear = T_real.mk_rmul
          (Term.mk_var y T_real.SReal) (Term.mk_var y T_real.SReal) in
      let nonlinear_pair, _, _ = Option.value_exn
          (generate { tf with shp = [ 1; 1 ]; terms = [ nonlinear ] }
             params lhs) in
      let nonlinear_seen = ref false in
      Formula.iter_term nonlinear_pair.pred ~f:(fun t ->
          if Stdlib.(t = nonlinear) then nonlinear_seen := true);
      check "nonlinear extra term omitted" (not !nonlinear_seen);
      let baseline, _, _ = Option.value_exn
          (generate { tf with shp = [ 1; 1 ] } params lhs) in
      check "extra terms do not add coefficient parameters"
        (Map.length nonlinear_pair.templ_params = Map.length baseline.templ_params));
  printf "integral template pairing: %d checks passed\n" !checks
