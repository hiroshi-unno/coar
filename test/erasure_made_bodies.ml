(* Property test of the quantifier erasure's [made_bodies = Project_final] choice (the muCLP
   optimizer's [quantifier_erasure]), solver-free apart from Z3 validity checks of
   quantified linear arithmetic.

   For each input, the erasure runs with [Project_final] and its output is checked against
   two properties.
   - Structure: every original keeps its equation, in the original order; every predicate
     the erasure made sits after the original it is made from (its source), has the
     source's fixpoint sign, keeps an order-preserving sublist of the source's parameters,
     and its body is exactly the source's final (erased) body under one binder of the other
     parameters.  So every made body is the one-level projection of its source's final
     body, which is the construction whose solution is the original one for least and
     greatest fixpoints and either binder (the block's operator factors through the
     projection map).
   - One-level reading: read every made atom [Y(s)] as its projection
     [Q w. O(w, s)] of the source [O] (the binder and parameters taken from [Y]'s body).
     Then each original's output body, the query, and each made body must be equivalent
     to the input body, the input query, and the projection of the input body, for every
     interpretation of the originals.  The test samples interpretations (each original a
     random linear inequality over its numeric parameters) and asks Z3 for validity of the
     equivalence; an undecided check is counted, never passed or failed.

   It also checks that the test can fail: three mutants of the output must each be caught
   on at least one input.
   - [Copy_and_erase] (the default construction), which copies a source's body when the
     predicate is made and erases the copy again (which also pushes the copy's binder
     inwards): caught by the structure check.
   - every made body's binder flipped: caught by the one-level reading.
   - every made body built from the source's input (unerased) body: caught by the
     structure check where a source's erasure folds something.

   [Hybrid_miniscoped] is checked as [Hybrid] with its projected bodies miniscoped: the same
   blocks projected, and each projected body equivalent (Z3, predicates uninterpreted) to
   the binder-on-top projection; a mutant flipping the miniscoped body's binders must be
   refuted on some input.

   Usage: erasure_made_bodies.exe FILE.hes...  ; one line per check, a tally, exit 1 on a
   failure or on a mutant no input catches. *)
open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let failed = ref 0
let undecided = ref 0

let check name b =
  if b then incr ok else incr failed;
  if not b then printf "FAIL %s\n%!" name

module O = MuCLP.Optimizer.Make (struct
  let config = MuCLP.Optimizer.Config.{ enable = true; quantifier_erasure = No_erasure; elim_irrelevant_args = false; erase_determined_args = false; inline_cycle_passthrough = No_passthrough; passthrough_growth_bound = None; passthrough_size_cap = None; one_point_quantifiers = false; one_point_split = false; one_point_split_factor = false; one_point_linear_real = false; one_point_linear_real_atomic = false; topbot_exact_qe = false; verbose = false }
end)

(* The erasure alone (the configuration record is not read by it), with its report. *)
let erase_report made_bodies (m : MuCLP.Problem.t) =
  O.EraseQuantifiers.optimize_report ~keep_query_binder:false ~made_bodies m

let erase made_bodies m = fst (erase_report made_bodies m)

let str = Formula.str_of ~priority:Priority.lowest

(* [is_sublist sub l]: [sub] is [l] with some elements removed, in order *)
let rec is_sublist sub l =
  match (sub, l) with
  | [], _ -> true
  | _, [] -> false
  | x :: sub', y :: l' ->
      if Stdlib.(x = y) then is_sublist sub' l' else is_sublist sub l'

(* For each made predicate of [out] (a name [inp] does not define): its source, the nearest
   original before it in [out]'s order. *)
let sources (inp : MuCLP.Problem.t) (out : MuCLP.Problem.t) =
  let originals =
    Set.Poly.of_list (List.map inp.preds ~f:(fun p -> p.MuCLP.Pred.name))
  in
  let _, res =
    List.fold out.preds ~init:(None, []) ~f:(fun (last, acc) p ->
        if Set.mem originals p.name then (Some p, acc)
        else (last, (p, last) :: acc))
  in
  (originals, List.rev res)

(* The structure check; returns whether it held, printing nothing (the caller names it). *)
let structure (inp : MuCLP.Problem.t) (out : MuCLP.Problem.t) =
  let originals, made = sources inp out in
  let out_orig =
    List.filter out.preds ~f:(fun p -> Set.mem originals p.MuCLP.Pred.name)
  in
  let order_kept =
    List.equal
      (fun a b -> Stdlib.(a = b))
      (List.map inp.preds ~f:(fun p -> p.MuCLP.Pred.name))
      (List.map out_orig ~f:(fun p -> p.MuCLP.Pred.name))
  in
  order_kept
  && List.for_all made ~f:(fun ((y : MuCLP.Pred.t), src) ->
         match src with
         | None -> false
         | Some (o : MuCLP.Pred.t) ->
             Stdlib.(y.kind = o.kind)
             && is_sublist y.args o.args
             && Formula.is_bind y.body
             &&
             let binder, bounds, body, _ = Formula.let_bind y.body in
             Stdlib.(binder = Formula.Forall || binder = Formula.Exists)
             && Stdlib.( = ) bounds
                  (List.filter o.args ~f:(fun a ->
                       not (List.mem y.args a ~equal:Stdlib.( = ))))
             && String.equal (str body) (str o.body))

(* The one-level reading of [out]'s made atoms, in terms of the originals: [Y] becomes
   [fun ys -> Q ws. O(args)] with the binder and bound parameters of [Y]'s body. *)
let one_level (inp : MuCLP.Problem.t) (out : MuCLP.Problem.t) =
  let _, made = sources inp out in
  Map.Poly.of_alist_exn
  @@ List.filter_map made ~f:(fun ((y : MuCLP.Pred.t), src) ->
         match src with
         | Some (o : MuCLP.Pred.t) when Formula.is_bind y.body ->
             let binder, bounds, _, _ = Formula.let_bind y.body in
             Some
               ( y.name,
                 ( y.args,
                   Formula.mk_bind binder bounds
                     (Formula.mk_atom (Atom.pvar_app_of_senv o.name o.args)) ) )
         | _ -> None)

let numeric = function T_int.SInt | T_real.SReal -> true | _ -> false

(* A random interpretation of each original: a linear inequality over its numeric
   parameters with coefficients in [-2, 2] and a bound in [-3, 3] (a constant truth value
   when it has none). *)
let interpretation rnd (inp : MuCLP.Problem.t) =
  Map.Poly.of_alist_exn
  @@ List.map inp.preds ~f:(fun (p : MuCLP.Pred.t) ->
         let nums = List.filter p.args ~f:(fun (_, s) -> numeric s) in
         let phi =
           if List.is_empty nums then
             if Random.State.bool rnd then Formula.mk_true ()
             else Formula.mk_false ()
           else
             let real = List.exists nums ~f:(fun (_, s) -> Stdlib.(s = T_real.SReal)) in
             let num n =
               if real then T_real.mk_real (Q.of_int n) else T_int.mk_int (Z.of_int n)
             in
             let as_sort (x, s) =
               let v = Term.mk_var x s in
               if real && Stdlib.(s = T_int.SInt) then T_irb.mk_int_to_real v else v
             in
             let terms =
               List.map nums ~f:(fun xs ->
                   let c = Random.State.int rnd 5 - 2 in
                   if real then T_real.mk_rmul (num c) (as_sort xs)
                   else T_int.mk_mul (num c) (as_sort xs))
             in
             let sum =
               List.fold (List.tl_exn terms) ~init:(List.hd_exn terms) ~f:(fun a b ->
                   if real then T_real.mk_radd a b else T_int.mk_add a b)
             in
             let d = num (Random.State.int rnd 7 - 3) in
             Formula.geq sum d
         in
         (p.name, (p.args, phi)))

let equiv_valid phi psi =
  let phi = Formula.mk_iff phi psi in
  match
    Z3Smt.Z3interface.check_valid ~timeout:(Some 4000) ~id:None (get_fenv ()) phi
  with
  | `Valid -> Some true
  | `Invalid _ -> Some false
  | _ -> None
  | exception exn_ when not (Common.Timer.is_async exn_) -> None

(* The one-level check over [samples] random interpretations: [Some false] when a sampled
   interpretation refutes an equivalence, [Some true] when every one was proved, [None]
   when none was refuted and some was undecided. *)
let one_level_check ~samples (inp : MuCLP.Problem.t) (out : MuCLP.Problem.t) =
  let rho = one_level inp out in
  let _, made = sources inp out in
  let inp_body = Map.Poly.of_alist_exn (List.map inp.preds ~f:(fun p -> (p.name, p))) in
  let pairs =
    (out.query, inp.query)
    :: List.filter_map out.preds ~f:(fun (p : MuCLP.Pred.t) ->
           Option.map (Map.Poly.find inp_body p.name) ~f:(fun (q : MuCLP.Pred.t) ->
               (p.body, q.body)))
    @ List.filter_map made ~f:(fun ((y : MuCLP.Pred.t), src) ->
          match src with
          | Some (o : MuCLP.Pred.t) when Formula.is_bind y.body ->
              let binder, bounds, _, _ = Formula.let_bind y.body in
              let o_in = Map.Poly.find_exn inp_body o.name in
              Some (y.body, Formula.mk_bind binder bounds o_in.body)
          | _ -> None)
  in
  let rnd = Random.State.make [| 20261025 |] in
  let refuted = ref false and undec = ref false in
  for _ = 1 to samples do
    let interp = interpretation rnd inp in
    List.iter pairs ~f:(fun (o, i) ->
        if not !refuted then
          let o = Formula.subst_preds interp (Formula.subst_preds rho o) in
          let i = Formula.subst_preds interp i in
          match equiv_valid o i with
          | Some true -> ()
          | Some false -> refuted := true
          | None -> undec := true)
  done;
  if !refuted then Some false else if !undec then None else Some true

let flip_binders (inp : MuCLP.Problem.t) (out : MuCLP.Problem.t) =
  let originals, _ = sources inp out in
  {
    out with
    preds =
      List.map out.preds ~f:(fun (p : MuCLP.Pred.t) ->
          if Set.mem originals p.name || not (Formula.is_bind p.body) then p
          else
            let binder, bounds, body, _ = Formula.let_bind p.body in
            let binder =
              match binder with
              | Formula.Forall -> Formula.Exists
              | Exists -> Forall
              | b -> b
            in
            { p with body = Formula.mk_bind binder bounds body });
  }

let unerased_sources (inp : MuCLP.Problem.t) (out : MuCLP.Problem.t) =
  let originals, made = sources inp out in
  let inp_body = Map.Poly.of_alist_exn (List.map inp.preds ~f:(fun p -> (p.name, p))) in
  let made = Map.Poly.of_alist_exn (List.map made ~f:(fun (y, s) -> (y.MuCLP.Pred.name, s))) in
  {
    out with
    preds =
      List.map out.preds ~f:(fun (p : MuCLP.Pred.t) ->
          if Set.mem originals p.name || not (Formula.is_bind p.body) then p
          else
            match Map.Poly.find made p.name with
            | Some (Some (o : MuCLP.Pred.t)) ->
                let binder, bounds, _, _ = Formula.let_bind p.body in
                {
                  p with
                  body =
                    Formula.mk_bind binder bounds (Map.Poly.find_exn inp_body o.name).body;
                }
            | _ -> p);
  }

(* ---- [Hybrid] ---- *)
module E = O.EraseQuantifiers

(* The coverage test of a run's blocks, written apart from [E.classify] (innermost block
   first, positions instead of names): a block with a made predicate is [Exact] when every
   difference set is empty, [Robust] when every difference target is in an outer block or in a
   robustly consistent inner one (every target of its members in a robustly consistent block
   strictly inner to it), [Fusion] when it is a least fixpoint binding only existentially or a
   greatest one (or [MuOrNu]) binding only universally, and [Uncovered] otherwise. *)
let test_classes ~(order : (Ident.pvar * Predicate.fixpoint) list) (made : E.made_record list) =
  let n = List.length order in
  let pos o = fst (List.findi_exn order ~f:(fun _ (p, _) -> Stdlib.(p = o))) in
  let blk name = (List.find_exn made ~f:(fun r -> Stdlib.(r.E.name = name))).E.origin in
  let rc = Array.create ~len:n false in
  let res = Array.create ~len:n None in
  for k = n - 1 downto 0 do
    let o, kind = List.nth_exn order k in
    let ms = List.filter made ~f:(fun r -> Stdlib.(r.E.origin = o)) in
    let ts = List.concat_map ms ~f:(fun r -> List.map r.E.delta ~f:(fun t -> pos (blk t))) in
    rc.(k) <- List.for_all ts ~f:(fun t -> t > k && rc.(t));
    if not (List.is_empty ms) then
      let binders =
        List.dedup_and_sort ~compare:Stdlib.compare (List.map ms ~f:(fun r -> r.E.binder))
      in
      let cls =
        if List.for_all ms ~f:(fun r -> List.is_empty r.E.delta) then E.Exact
        else if List.for_all ts ~f:(fun t -> t <> k && (t < k || rc.(t))) then E.Robust
        else
          match (kind, binders) with
          | Predicate.Mu, [ Formula.Exists ] | (Predicate.Nu | Predicate.MuOrNu), [ Formula.Forall ]
            ->
              E.Fusion
          | _ -> E.Uncovered
      in
      res.(k) <- Some (o, cls)
  done;
  List.filter_opt (Array.to_list res)

let uncovered classes = List.exists classes ~f:(fun (_, c) -> Stdlib.(c = E.Uncovered))

let body_of (out : MuCLP.Problem.t) name =
  (List.find_exn out.preds ~f:(fun p -> Stdlib.(p.MuCLP.Pred.name = name))).body

(* The projected blocks: each member's body is, as text, the binder over its bound parameters
   of its source's final body; a block's members are all projected or none; the projected
   blocks are exactly the report's fallback. *)
let projected_structure ~(src_body : E.made_record -> Formula.t) (out : MuCLP.Problem.t)
    (rep : E.report) =
  List.for_all rep.made ~f:(fun r ->
      (not r.E.projected)
      || String.equal (str (body_of out r.name))
           (str (Formula.mk_bind_if_bounded r.binder r.bounds (src_body r))))
  && List.for_all rep.made ~f:(fun r ->
         Bool.equal r.E.projected (List.mem rep.fallback r.origin ~equal:Stdlib.( = )))

(* Lemma 10.41.16's conclusion, sampled, for every member that is not projected: under a
   random linear interpretation of every predicate of the output, with each difference target
   [Z] (oldest first) re-interpreted as the projection of its source's interpretation, the
   member's body is equivalent to the projection of its source's final body.  [Some false]
   when a sample refutes one, [Some true] when all are proved, [None] otherwise. *)
let delta_check ~samples (out : MuCLP.Problem.t) (made : E.made_record list) =
  let rnd = Random.State.make [| 20261026 |] in
  let refuted = ref false and undec = ref false in
  for _ = 1 to samples do
    let base = interpretation rnd out in
    List.iter made ~f:(fun (r : E.made_record) ->
        if (not !refuted) && not r.projected then (
          let interp =
            List.fold made ~init:base ~f:(fun m (z : E.made_record) ->
                if List.mem r.delta z.name ~equal:Stdlib.( = ) then
                  let src_args, src_phi = Map.Poly.find_exn m z.source in
                  let args =
                    List.filter src_args ~f:(fun a ->
                        not (List.mem z.bounds a ~equal:Stdlib.( = )))
                  in
                  Map.Poly.set m ~key:z.name
                    ~data:(args, Formula.mk_bind_if_bounded z.binder z.bounds src_phi)
                else m)
          in
          let lhs = Formula.subst_preds interp (body_of out r.name) in
          let rhs =
            Formula.subst_preds interp
              (Formula.mk_bind_if_bounded r.binder r.bounds (body_of out r.source))
          in
          match equiv_valid lhs rhs with
          | Some true -> ()
          | Some false -> refuted := true
          | None -> undec := true))
  done;
  if !refuted then Some false else if !undec then None else Some true

let () =
  let files = List.tl_exn (Array.to_list (Sys.get_argv ())) in
  if List.is_empty files then (
    eprintf "usage: erasure_made_bodies.exe FILE.hes...\n";
    exit 2);
  (* some inputs belong to a corpus that is fetched rather than tracked (the POPL 2024 games,
     script/fetch_benchmarks.sh popl2024): an absent one is skipped and named, and the mutant
     checks below then rest on the inputs that are present *)
  let files =
    List.filter files ~f:(fun f ->
        Stdlib.Sys.file_exists f
        || (printf "skip %s (absent)\n%!" f;
            false))
  in
  let caught_copy = ref false
  and caught_flip = ref false
  and caught_unerased = ref false
  and caught_nofallback = ref false
  and caught_nodelta = ref false
  and caught_inputsrc = ref false
  and caught_miniflip = ref false in
  List.iter files ~f:(fun f ->
      let inp =
        MuCLP.Problem.simplify
          (Or_error.ok_exn (MuCLP.Util.from_file ~print:(fun _ -> ()) f))
      in
      let out = erase Project_final inp in
      let made = List.length out.preds - List.length inp.preds in
      check (f ^ ": Project_final output has the projection structure") (structure inp out);
      (match one_level_check ~samples:3 inp out with
      | Some true -> incr ok
      | Some false -> check (f ^ ": one-level reading of the Project_final output") false
      | None -> incr undecided);
      let copy = erase Copy_and_erase inp in
      let s_copy = structure inp copy in
      if not s_copy then caught_copy := true;
      let caught_f =
        made > 0
        && Stdlib.(one_level_check ~samples:3 inp (flip_binders inp out) = Some false)
      in
      if caught_f then caught_flip := true;
      let s_un = structure inp (unerased_sources inp out) in
      if made > 0 && not s_un then caught_unerased := true;
      printf "%s: made %d; Copy_and_erase %s; flipped binders %s; unerased sources %s\n%!" f
        made
        (if s_copy then "passes" else "caught")
        (if caught_f then "caught" else "not caught")
        (if made > 0 && not s_un then "caught" else "not caught");
      (* [Hybrid]: every block of the output accepted by the test's own coverage reading or
         projected, the code's classes equal to the test's, the projected blocks built as
         projections, and every difference set large enough (sampled). *)
      let hout, hrep = erase_report Hybrid inp in
      let tcls = test_classes ~order:hrep.order hrep.made in
      check (f ^ ": Hybrid output: every block accepted or projected") (not (uncovered tcls));
      check (f ^ ": Hybrid classes agree with the test's reading")
        (List.equal (fun (a, c) (b, d) -> Stdlib.(a = b && c = d)) tcls hrep.classes);
      check (f ^ ": Hybrid projected blocks are projections")
        (projected_structure ~src_body:(fun r -> body_of hout r.source) hout hrep);
      (match delta_check ~samples:2 hout hrep.made with
      | Some true -> incr ok
      | Some false -> check (f ^ ": Hybrid difference sets (sampled)") false
      | None -> incr undecided);
      (* mutants: no fallback (the default's run and report); every difference set emptied;
         projected bodies built from the source's input body *)
      let _, crep = erase_report Copy_and_erase inp in
      let m1 = uncovered (test_classes ~order:crep.order crep.made) in
      if m1 then caught_nofallback := true;
      let emptied = List.map hrep.made ~f:(fun r -> { r with E.delta = [] }) in
      let m2 =
        List.exists hrep.made ~f:(fun r -> not (List.is_empty r.E.delta))
        && Stdlib.(delta_check ~samples:2 hout emptied = Some false)
      in
      if m2 then caught_nodelta := true;
      let inp_body name =
        Option.map
          (List.find inp.preds ~f:(fun p -> Stdlib.(p.MuCLP.Pred.name = name)))
          ~f:(fun p -> p.body)
      in
      let m3 =
        not
          (projected_structure
             ~src_body:(fun r ->
               Option.value (inp_body r.source) ~default:(body_of hout r.source))
             hout hrep)
      in
      if m3 then caught_inputsrc := true;
      printf
        "%s: Hybrid rounds %d, blocks %d, fallback %d; no fallback %s; emptied deltas %s; \
         input-body projections %s\n%!"
        f hrep.rounds (List.length hrep.classes) (List.length hrep.fallback)
        (if m1 then "caught" else "not caught")
        (if m2 then "caught" else "not caught")
        (if m3 then "caught" else "not caught");
      (* [Hybrid_miniscoped]: the same blocks projected as under [Hybrid], and every
         projected body equivalent, with the predicates uninterpreted, to its source's final
         body under the binder of its flagged parameters (Z3); the mutant that flips each
         projected body's innermost binders must be refuted on some input *)
      let mout, mrep = erase_report Hybrid_miniscoped inp in
      check (f ^ ": Hybrid_miniscoped projects the blocks Hybrid projects")
        (List.equal Stdlib.( = ) mrep.fallback hrep.fallback);
      let projected = List.filter mrep.made ~f:(fun r -> r.E.projected) in
      let proj r =
        Formula.mk_bind_if_bounded r.E.binder r.bounds (body_of mout r.source)
      in
      let equiv a b =
        match
          Z3Smt.Z3interface.check_valid ~timeout:(Some 3000) ~id:None
            (LogicOld.get_fenv ()) (Formula.mk_iff a b)
        with
        | `Valid -> Some true
        | `Invalid _ -> Some false
        | _ -> None
      in
      List.iter projected ~f:(fun r ->
          match equiv (body_of mout r.name) (proj r) with
          | Some true -> incr ok
          | Some false ->
              check (f ^ ": Hybrid_miniscoped body of " ^ Ident.name_of_pvar r.name
                     ^ " is the projection") false
          | None -> incr undecided);
      let rec flip_inner phi =
        match phi with
        | Formula.Bind (((Formula.Forall | Formula.Exists) as b), xs, psi, _) ->
            Formula.mk_bind (Formula.flip_quantifier b) xs (flip_inner psi)
        | Formula.BinaryOp (op, a, c, _) ->
            Formula.mk_binop op (flip_inner a) (flip_inner c)
        | _ -> phi
      in
      let m4 =
        List.exists projected ~f:(fun r ->
            Stdlib.(equiv (flip_inner (body_of mout r.name)) (proj r) = Some false))
      in
      if m4 then caught_miniflip := true;
      let top_binders o =
        List.count projected ~f:(fun r ->
            match body_of o r.name with Formula.Bind _ -> true | _ -> false)
      in
      printf "%s: Hybrid_miniscoped projected %d, binder on top %d (Hybrid: %d); flipped %s\n%!"
        f (List.length projected) (top_binders mout)
        (List.count hrep.made ~f:(fun r ->
             r.E.projected
             && (match body_of hout r.name with Formula.Bind _ -> true | _ -> false)))
        (if m4 then "caught" else "not caught"));
  check "mutant Copy_and_erase is caught on some input" !caught_copy;
  check "mutant flipped binders is caught on some input" !caught_flip;
  check "mutant unerased sources is caught on some input" !caught_unerased;
  check "mutant Hybrid without fallback is caught on some input" !caught_nofallback;
  check "mutant emptied difference sets is caught on some input" !caught_nodelta;
  check "mutant projections of input bodies is caught on some input" !caught_inputsrc;
  check "mutant Hybrid_miniscoped with flipped binders is caught on some input" !caught_miniflip;
  printf "%d ok, %d failed, %d undecided\n" !ok !failed !undecided;
  if !failed > 0 then exit 1
