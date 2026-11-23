(* Does MuStrat's snapping of argument-free real Skolem keys
   ([select_snap_constant_keys]) keep its contract?

   A refuted side's key that takes no argument (a game's initial position)
   gets a constant from each refinement.  Read off a solver's model or an end
   of the admissible interval, that constant is drawn from a continuum, so the
   key's term set grows without end.  With the field, the constant is an
   existing term of the key where one is admissible, else the simplest
   rational of a strip at the end of the admissible interval nearer the
   model's value.

   Part A: [StratSynth.SimplestRational.simplest] against a brute-force
   search over every rational of bounded denominator, on random intervals
   (open, closed, half-open, unbounded); a mutant that reads every end as
   closed must disagree somewhere.

   Part B: [StratSynth.LRA.select_snapped] on random ground formulas over
   three variables at a model of them, snapping the value of [x] itself or of
   a random affine image [k x + d]: the value returned makes the formula hold
   with the other variables fixed; when an existing value is admissible the
   image of the result is the admissible existing value nearest the model's;
   otherwise it lies in the strip at the end of the (image of the) interval
   nearer the model's value and is no less simple than the image of any grid
   rational of that strip, and every grid point strictly inside the interval
   is admissible (the argument the selection rests on).

   Part C (saturation): over random sequences of intervals inside [-R, R]
   and wider than [w], snapped constants have denominator at most [ceil(1/w)]
   and absolute value at most [R], so a key's term set stays in a finite set;
   the number of distinct constants is printed beside that of the end-point
   choice for comparison.

   Part D (monotone offers): random refinement histories over three keys,
   each refinement proposing for the keys it touches a snapped constant (an
   existing one where admissible), recorded as the solver records them for
   [JointTerms]; the offered vectors only grow, and every vector of the
   proposal is offered.  A mutant that replaces a key's term set by the
   snapped value (a saturation bought by forgetting) must break monotonicity.

   Part E: [SkolemTerms.solve ~snap] end to end on a small refinement problem
   with an argument-free key: the solution is valid (the solver's own check,
   repeated), the key's constant is the existing value when admissible and
   the simplest rational otherwise, and without [snap] or over the integers
   nothing is snapped. *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let fail what =
  incr bad;
  print_endline ("VIOLATION  " ^ what)

let pass what =
  incr ok;
  print_endline ("ok    " ^ what)

module SR = StratSynth.SimplestRational
module L = StratSynth.LRA

let rng = Random.State.make [| 20261017 |]
let rint lo hi = lo + Random.State.int rng (hi - lo + 1)
let rq () = Q.make (Z.of_int (rint (-40) 40)) (Z.of_int (rint 1 9))

(* simpler: least denominator, then least absolute numerator *)
let simpler a b =
  let c = Z.compare (Q.den a) (Q.den b) in
  c < 0 || (c = 0 && Z.compare (Z.abs (Q.num a)) (Z.abs (Q.num b)) < 0)

let in_interval ~lo ~hi q =
  (match lo with
    | None -> true
    | Some (l, lc) -> Q.(q > l) || (lc && Q.(q = l)))
  &&
  match hi with
  | None -> true
  | Some (h, hc) -> Q.(q < h) || (hc && Q.(q = h))

(* the simplest rational of the interval among those of denominator at most
   [dmax], by enumeration over denominators: for each [d] in increasing
   order, the integers [n] with [n/d] in the interval form a range, and the
   first [d] whose range is non-empty gives the least denominator (a smaller
   reduced one would have been found at its own [d]); within it the [n] of
   least absolute value.  [big] stands for an unbounded end. *)
let brute ~lo ~hi ~dmax =
  let big = Z.of_int 1_000_000 in
  let rec go d =
    if d > dmax then None
    else
      let dz = Z.of_int d in
      let nlo =
        match lo with
        | None -> Z.neg big
        | Some (l, lc) ->
            let x = Q.(l * of_int d) in
            let c = Z.cdiv (Q.num x) (Q.den x) in
            if (not lc) && Q.equal (Q.of_bigint c) x then Z.succ c else c
      in
      let nhi =
        match hi with
        | None -> big
        | Some (h, hc) ->
            let x = Q.(h * of_int d) in
            let f = Z.fdiv (Q.num x) (Q.den x) in
            if (not hc) && Q.equal (Q.of_bigint f) x then Z.pred f else f
      in
      if Z.gt nlo nhi then go (d + 1)
      else
        let n =
          if Z.leq nlo Z.zero && Z.geq nhi Z.zero then Z.zero
          else if Z.gt nlo Z.zero then nlo
          else nhi
        in
        Some (Q.make n dz)
  in
  go 1

(* ------------------------------------------------------------------ *)
(* Part A *)

let random_end () =
  if Random.State.int rng 8 = 0 then None
  else Some (rq (), Random.State.bool rng)

let part_a () =
  let checked = ref 0 and wrong = ref 0 and mutant_differs = ref 0 in
  for _ = 1 to 3000 do
    let lo = random_end () and hi = random_end () in
    (* ends of denominator at most 9: a non-empty interval is a point or at
       least 1/81 wide, so it holds a point of denominator at most 81 *)
    let expected = brute ~lo ~hi ~dmax:90 in
    let got = SR.simplest ~lo ~hi in
    incr checked;
    (match (expected, got) with
    | None, None -> ()
    | Some e, Some g when Q.equal e g -> ()
    | _ ->
        incr wrong;
        if !wrong <= 5 then
          fail
            (sprintf "simplest of %s .. %s: %s, brute force %s"
               (Option.value_map lo ~default:"-inf" ~f:(fun (q, c) ->
                    (if c then "[" else "(") ^ Q.to_string q))
               (Option.value_map hi ~default:"+inf" ~f:(fun (q, c) ->
                    Q.to_string q ^ if c then "]" else ")"))
               (Option.value_map got ~default:"none" ~f:Q.to_string)
               (Option.value_map expected ~default:"none" ~f:Q.to_string)));
    (* the mutant: every end read as closed *)
    let close = Option.map ~f:(fun (q, _) -> (q, true)) in
    match (SR.simplest ~lo:(close lo) ~hi:(close hi), expected) with
    | Some m, Some e when not (Q.equal m e) -> incr mutant_differs
    | Some _, None -> incr mutant_differs
    | _ -> ()
  done;
  if !wrong = 0 then
    pass (sprintf "A: simplest equals the brute force on %d intervals" !checked)
  else fail (sprintf "A: %d of %d intervals differ" !wrong !checked);
  if !mutant_differs > 0 then
    pass
      (sprintf "A: the closed-ends mutant differs on %d intervals"
         !mutant_differs)
  else fail "A: the closed-ends mutant is not told apart"

(* ------------------------------------------------------------------ *)
(* Part B *)

let vars = [ Ident.Tvar "x"; Ident.Tvar "y"; Ident.Tvar "z" ]
let x = List.hd_exn vars

let random_rterm () =
  List.fold vars
    ~init:(StratSynth.RTerm.of_q (Q.of_int (rint (-6) 6)))
    ~f:(fun acc v ->
      let c = rint (-2) 2 in
      if c = 0 then acc
      else StratSynth.RTerm.(acc + mul (Q.of_int c) (of_var v)))

let rec random_formula depth =
  let open StratSynth.PreFormula in
  if depth = 0 || Random.State.int rng 3 = 0 then
    if Random.State.int rng 6 = 0 then Atom (L.Eq0 (random_rterm ()))
    else Atom (L.Gt0 (random_rterm ()))
  else
    let l = List.init (rint 2 3) ~f:(fun _ -> random_formula (depth - 1)) in
    if Random.State.bool rng then And l else Or l

let random_model () =
  Map.Poly.of_alist_exn
    (List.map vars ~f:(fun v ->
         (v, Q.make (Z.of_int (rint (-24) 24)) (Z.of_int (rint 1 4)))))

let grid =
  List.concat_map (List.range 1 7) ~f:(fun d ->
      List.map
        (List.range (-30 * d) ((30 * d) + 1))
        ~f:(fun n -> Q.make (Z.of_int n) (Z.of_int d)))

let part_b () =
  let cases = ref 0 and reused = ref 0 and fresh = ref 0 and none = ref 0 in
  let violations = ref 0 in
  let violate what =
    incr violations;
    if !violations <= 5 then fail ("B: " ^ what)
  in
  while !cases < 1500 do
    let f = random_formula 3 in
    (* a model: a random point at which [f] holds *)
    match
      List.find_map (List.init 200 ~f:Fn.id) ~f:(fun _ ->
          let m = random_model () in
          if L.holds m f then Some m else None)
    with
    | None -> ()
    | Some m -> (
        incr cases;
        let existing = List.init (rint 0 3) ~f:(fun _ -> rq ()) in
        let at q = Map.Poly.set m ~key:x ~data:q in
        (* half of the cases snap the value of an affine image [k x + d] *)
        let k, d =
          if Random.State.bool rng then (Q.one, Q.zero)
          else
            ( List.nth_exn
                [
                  Q.of_int 2;
                  Q.of_int (-1);
                  Q.of_int (-3);
                  Q.make Z.one (Z.of_int 2);
                ]
                (rint 0 3),
              rq () )
        in
        let img q = Q.((k * q) + d) in
        let v = img (Map.Poly.find_exn m x) in
        match L.select_snapped ~image:(k, d) m x f ~existing with
        | None ->
            incr none;
            (* only when an equality fixes [x] or no interval point is found *)
            ()
        | Some t -> (
            let c = L.eval_term m t in
            if
              not
                (Map.Poly.for_alli t ~f:(fun ~key ~data:_ -> Option.is_none key))
            then violate "the term is not a constant";
            if not (L.holds (at c) f) then
              violate
                (sprintf "the formula does not hold at %s" (Q.to_string c));
            let admissible =
              List.filter existing ~f:(fun y -> L.holds (at Q.((y - d) / k)) f)
            in
            match admissible with
            | _ :: _ ->
                incr reused;
                let d q = Q.abs Q.(q - v) in
                let c = img c in
                if not (List.mem admissible c ~equal:Q.equal) then
                  violate "an admissible existing value was not taken"
                else if List.exists admissible ~f:(fun q -> Q.(d q < d c)) then
                  violate "a nearer admissible existing value was not taken"
            | [] ->
                incr fresh;
                let ub, lb = L.ub_and_lb m x f in
                let hi = Option.map (L.lub m ub) ~f:(L.eval_term m) in
                let lo = Option.map (L.glb m lb) ~f:(L.eval_term m) in
                let strictly_inside q =
                  Option.value_map lo ~default:true ~f:(fun l -> Q.(q > l))
                  && Option.value_map hi ~default:true ~f:(fun h -> Q.(q < h))
                in
                (* the strip, in the image: an eighth of a bounded interval
                   at the end nearer the model's value, a unit beside a
                   one-sided one's end, everything without a bound *)
                let ylo, yhi =
                  let a = Option.map lo ~f:img and b = Option.map hi ~f:img in
                  if Q.(k > zero) then (a, b) else (b, a)
                in
                let in_strip y =
                  match (ylo, yhi) with
                  | Some l, Some h ->
                      let w = Q.((h - l) / of_int 8) in
                      if Q.(v >= (l + h) / of_int 2) then Q.(y >= h - w)
                      else Q.(y <= l + w)
                  | Some l, None -> Q.(y <= l + one)
                  | None, Some h -> Q.(y >= h - one)
                  | None, None -> true
                in
                if not (in_strip (img c)) then
                  violate
                    (sprintf "%s outside the strip at the nearer end"
                       (Q.to_string (img c)));
                List.iter grid ~f:(fun q ->
                    if strictly_inside q then (
                      if not (L.holds (at q) f) then
                        violate
                          (sprintf
                             "%s strictly inside the interval, not admissible"
                             (Q.to_string q));
                      if in_strip (img q) && simpler (img q) (img c) then
                        violate
                          (sprintf "%s inside the interval is simpler than %s"
                             (Q.to_string (img q))
                             (Q.to_string (img c)))))))
  done;
  if !violations = 0 then
    pass
      (sprintf
         "B: %d cases (%d existing value reused, %d simplest rational, %d no \
          choice), every contract held"
         !cases !reused !fresh !none)
  else fail (sprintf "B: %d violations in %d cases" !violations !cases)

(* ------------------------------------------------------------------ *)
(* Part C *)

let part_c () =
  let w_den = 4 and r = 10 in
  let w = Q.make Z.one (Z.of_int w_den) in
  let violations = ref 0 and total_snap = ref 0 and total_end = ref 0 in
  for _ = 1 to 200 do
    let snapped = ref [] and ends = ref [] in
    for _ = 1 to 60 do
      (* an interval wider than [w] inside [-r, r], open ends *)
      let extra = Q.make (Z.of_int (rint 1 40)) (Z.of_int 37) in
      let width = Q.(w + extra) in
      let two_r = Q.of_int (2 * r) in
      let width = Q.min width two_r in
      let span = Q.(two_r - width) in
      let l =
        let frac = Q.make (Z.of_int (rint 0 997)) (Z.of_int 997) in
        Q.(of_int (Int.neg r) + (span * frac))
      in
      let h = Q.(l + width) in
      let lo = Some (l, false) and hi = Some (h, false) in
      (* reuse first, as [select_snapped] does with [existing] *)
      let c =
        match List.find !snapped ~f:(fun q -> in_interval ~lo ~hi q) with
        | Some q -> q
        | None -> Option.value_exn (SR.simplest ~lo ~hi)
      in
      if Z.compare (Q.den c) (Z.of_int w_den) > 0 || Q.(abs c > of_int r) then (
        incr violations;
        if !violations <= 5 then
          fail
            (sprintf "C: %s chosen in (%s, %s)" (Q.to_string c) (Q.to_string l)
               (Q.to_string h)));
      if not (List.mem !snapped c ~equal:Q.equal) then snapped := c :: !snapped;
      (* the end-point choice the selection makes for a strict bound *)
      let e = Q.(((of_int 7 * l) + h) / of_int 8) in
      if not (List.mem !ends e ~equal:Q.equal) then ends := e :: !ends
    done;
    total_snap := !total_snap + List.length !snapped;
    total_end := !total_end + List.length !ends
  done;
  if !violations = 0 then
    pass
      (sprintf
         "C: 200 sequences of 60 intervals wider than 1/%d in [-%d, %d]: every \
          snapped constant has denominator <= %d (distinct constants per \
          sequence: %.1f snapped, %.1f at an end)"
         w_den r r w_den
         (Float.of_int !total_snap /. 200.)
         (Float.of_int !total_end /. 200.))
  else fail (sprintf "C: %d violations" !violations)

(* ------------------------------------------------------------------ *)
(* Part D *)

module JT = MuStrat.Solver.JointTerms

let keys = List.init 3 ~f:(fun i -> Ident.Tvar (sprintf "K%d" i))
let term q = Logic.RealTerm.mk_real q

type hist = {
  sets : (Ident.tvar, Logic.term Set.Poly.t) Hashtbl.t;
  initial : (Ident.tvar, Logic.term list) Hashtbl.t;
  refs : (Ident.tvar, (int * Logic.term list) list) Hashtbl.t;
}

let value_of t =
  match t with Logic.Con (Logic.RealTerm.Real q, _) -> q | _ -> assert false

(* the offered vectors over [keys], as the solver's [joint_units] computes
   the units, with the rest of the keys offered their whole sets *)
let offered h =
  List.iter keys ~f:(fun k ->
      match Hashtbl.find h.initial k with
      | None -> ()
      | Some initial ->
          Hashtbl.set h.initial ~key:k
            ~data:
              (JT.initial_closed
                 ~term_set:(Hashtbl.find_exn h.sets k)
                 ~initial
                 ~refinements:(Option.value ~default:[] (Hashtbl.find h.refs k))));
  let us =
    JT.units ~min_keys:2 ~distinct:true ~term_set:(Hashtbl.find_exn h.sets)
      ~initial:(Hashtbl.find h.initial)
      ~refinements:(fun k -> Option.value ~default:[] (Hashtbl.find h.refs k))
      keys
  in
  let unit_of k =
    List.find us ~f:(fun (ms, _) -> List.mem ms k ~equal:Ident.tvar_equal)
  in
  let parts =
    List.filter_map keys ~f:(fun k ->
        match unit_of k with
        | None ->
            Some
              (List.map
                 (Set.to_list (Hashtbl.find_exn h.sets k))
                 ~f:(fun t -> [ (k, t) ]))
        | Some (ms, rows) ->
            if Ident.tvar_equal (List.hd_exn ms) k then
              Some (List.map rows ~f:(List.zip_exn ms))
            else None)
  in
  JT.product parts
  |> List.map ~f:(fun choice ->
      let assoc = List.concat choice in
      List.map keys ~f:(fun k ->
          List.Assoc.find_exn assoc k ~equal:Ident.tvar_equal))
  |> Set.Poly.of_list

let random_snapped_history ~mutant =
  let h =
    {
      sets = Hashtbl.Poly.create ();
      initial = Hashtbl.Poly.create ();
      refs = Hashtbl.Poly.create ();
    }
  in
  List.iter keys ~f:(fun k ->
      Hashtbl.set h.sets ~key:k ~data:(Set.Poly.singleton (term Q.zero)));
  let broken = ref false and violations = ref [] in
  let prev = ref (offered h) in
  for r = 1 to 8 do
    let touched = List.filter keys ~f:(fun _ -> Random.State.int rng 3 > 0) in
    let touched =
      if List.is_empty touched then [ List.hd_exn keys ] else touched
    in
    let proposal =
      List.map touched ~f:(fun k ->
          let l = rq () in
          let lo = Some (l, Random.State.bool rng)
          and hi =
            Some (Q.(l + Q.make (Z.of_int (rint 1 9)) (Z.of_int 4)), false)
          in
          let existing =
            List.map (Set.to_list (Hashtbl.find_exn h.sets k)) ~f:value_of
          in
          let c =
            match List.find existing ~f:(in_interval ~lo ~hi) with
            | Some q -> q
            | None -> Option.value_exn (SR.simplest ~lo ~hi)
          in
          (k, term c))
    in
    List.iter proposal ~f:(fun (k, t) ->
        if not (Hashtbl.mem h.initial k) then
          Hashtbl.set h.initial ~key:k
            ~data:(Set.to_list (Hashtbl.find_exn h.sets k));
        Hashtbl.update h.refs k ~f:(fun rs ->
            (r, [ t ]) :: Option.value ~default:[] rs);
        Hashtbl.set h.sets ~key:k
          ~data:
            (if mutant then Set.Poly.singleton t
             else Set.add (Hashtbl.find_exn h.sets k) t));
    let now = offered h in
    if not (Set.is_subset !prev ~of_:now) then (
      broken := true;
      violations :=
        sprintf "refinement %d: an offered vector was lost" r :: !violations);
    (* the proposal's vector, on the touched keys, is offered *)
    let offered_on_touched =
      Set.Poly.map now ~f:(fun v ->
          List.filter_mapi v ~f:(fun i t ->
              if List.mem touched (List.nth_exn keys i) ~equal:Ident.tvar_equal
              then Some t
              else None))
    in
    if not (Set.mem offered_on_touched (List.map proposal ~f:snd)) then (
      broken := true;
      violations :=
        sprintf "refinement %d: the proposal is not offered" r :: !violations);
    prev := now
  done;
  (!broken, List.rev !violations)

let part_d () =
  let failures = ref 0 in
  for _ = 1 to 300 do
    let broken, vs = random_snapped_history ~mutant:false in
    if broken then (
      incr failures;
      if !failures <= 3 then List.iter vs ~f:(fun v -> fail ("D: " ^ v)))
  done;
  if !failures = 0 then
    pass
      "D: on 300 snapped histories the offers only grow and every proposal is \
       offered"
  else fail (sprintf "D: %d of 300 histories broken" !failures);
  let mutant_broken =
    List.count (List.init 300 ~f:Fn.id) ~f:(fun _ ->
        fst (random_snapped_history ~mutant:true))
  in
  if mutant_broken > 0 then
    pass
      (sprintf "D: the replacing mutant loses offers in %d of 300 histories"
         mutant_broken)
  else fail "D: the replacing mutant is not told apart"

(* ------------------------------------------------------------------ *)
(* Part E *)

let tv s = Ident.Tvar s
let pv s = Ident.Pvar s

(* not C_s0(s0) \/ not C_s1(s1) \/ (phi /\ K(res)), every unknown of kind
   FN; [problem] takes [res = s0] *)
let rec problem ~sort ~phi =
  problem_with_result ~sort ~phi
    ~res:(Term.mk_var (tv "s0") (Logic.ExtTerm.to_old_sort sort))

and problem_with_result ~sort ~phi ~res =
  let old_sort = Logic.ExtTerm.to_old_sort sort in
  let vs = [ "s0"; "s1" ] in
  let lits =
    List.map vs ~f:(fun s ->
        Formula.mk_neg @@ Formula.mk_atom
        @@ Atom.mk_pvar_app
             (pv ("C_" ^ s))
             [ old_sort ]
             [ Term.mk_var (tv s) old_sort ])
  in
  let key = Formula.mk_atom @@ Atom.mk_pvar_app (pv "K") [ old_sort ] [ res ] in
  let body = Formula.or_of (lits @ [ Formula.and_of [ phi; key ] ]) in
  let uni_senv =
    Map.Poly.of_alist_exn (List.map vs ~f:(fun s -> (tv s, sort)))
  in
  let senv =
    Map.Poly.of_alist_exn
      (List.map
         ("K" :: List.map vs ~f:(fun s -> "C_" ^ s))
         ~f:(fun u -> (tv u, Logic.Sort.mk_fun [ sort; Logic.BoolTerm.SBool ])))
  in
  let kind_map = Map.Poly.map senv ~f:(fun _ -> Kind.FN) in
  PCSP.Problem.normalize
  @@ PCSP.Problem.of_formulas
       ~params:(PCSP.Params.make ~kind_map senv)
       (Set.Poly.singleton (uni_senv, Logic.ExtTerm.of_old_formula body))

let valid pfwcsp sol =
  Set.for_all (PCSP.Problem.formulas_of pfwcsp) ~f:(fun (uni_senv, phi) ->
      let phi =
        Logic.ExtTerm.to_old_fml Map.Poly.empty uni_senv
        @@ Logic.ExtTerm.subst sol phi
      in
      match
        Z3Smt.Z3interface.check_valid ~timeout:(Some 5000) ~id:None
          (LogicOld.get_fenv ()) phi
      with
      | `Valid -> true
      | _ -> false)

(* [K]'s constant in [sol], when [K] is [fun y -> y = c] *)
let key_constant sol =
  Option.bind
    (Map.Poly.find sol (tv "K"))
    ~f:(fun f ->
      let params, body = Logic.Term.let_lam f in
      MuStrat.Solver.SnapConstants.closed_result params body)

let case name ?snap ~expect pfwcsp =
  match MuStrat.Solver.SkolemTerms.solve ?snap pfwcsp with
  | exception MuStrat.Solver.SkolemTerms.Shape_mismatch reason ->
      fail (sprintf "E: %s: no solution (%s)" name reason)
  | sol, _, _ -> (
      if valid pfwcsp sol then
        pass (sprintf "E: %s: the solution is valid" name)
      else fail (sprintf "E: %s: the solution is not valid" name);
      let got = key_constant sol in
      let shown =
        Option.value_map got ~default:"no constant" ~f:Logic.ExtTerm.str_of
      in
      match expect with
      | `Value q -> (
          match got with
          | Some (Logic.Con (Logic.RealTerm.Real c, _)) when Q.equal c q ->
              pass (sprintf "E: %s: K is %s" name shown)
          | Some (Logic.Con (Logic.IntTerm.Int c, _))
            when Q.equal (Q.of_bigint c) q ->
              pass (sprintf "E: %s: K is %s" name shown)
          | _ ->
              fail
                (sprintf "E: %s: K is %s, expected %s" name shown
                   (Q.to_string q)))
      | `Any -> pass (sprintf "E: %s: K is %s" name shown)
      | `Simple_in (lo, hi, maxden) -> (
          let value =
            match got with
            | Some (Logic.Con (Logic.RealTerm.Real c, _)) -> Some c
            | _ -> None
          in
          match value with
          | Some c
            when Q.(c > lo && c < hi) && Z.leq (Q.den c) (Z.of_int maxden) ->
              pass (sprintf "E: %s: K is %s" name shown)
          | _ ->
              fail
                (sprintf
                   "E: %s: K is %s, expected a rational in (%s, %s) of \
                    denominator at most %d"
                   name shown (Q.to_string lo) (Q.to_string hi) maxden)))

let part_e () =
  let rvar s = Term.mk_var (tv s) T_real.SReal in
  let real q = T_real.mk_real (Q.of_string q) in
  (* 13/100 < s0 < 271/100, s1 >= s0 + 1/3: s0 is the result of K *)
  let phi =
    Formula.and_of
      [
        Formula.gt (rvar "s0") (real "13/100");
        Formula.lt (rvar "s0") (real "271/100");
        Formula.geq (rvar "s1") (T_real.mk_radd (rvar "s0") (real "1/3"));
      ]
  in
  let p = problem ~sort:Logic.RealTerm.SReal ~phi in
  let snap_with qs _ =
    Some (List.map qs ~f:(fun q -> Logic.RealTerm.mk_real (Q.of_string q)))
  in
  (* the strips of (13/100, 271/100) are an eighth (0.3225) wide, so the
     simplest point of either has denominator at most 4 *)
  let in_p = `Simple_in (Q.of_string "13/100", Q.of_string "271/100", 4) in
  case "no existing term: the simplest rational of a strip" ~snap:(snap_with [])
    ~expect:in_p p;
  case "an admissible existing term is taken"
    ~snap:(snap_with [ "5"; "2" ])
    ~expect:(`Value (Q.of_int 2))
    p;
  case "of two admissible existing terms, one is taken"
    ~snap:(snap_with [ "1/2"; "5/2" ])
    ~expect:`Any p;
  case "an inadmissible existing term is not taken" ~snap:(snap_with [ "5" ])
    ~expect:in_p p;
  case "without snap the selection is the old one" ~expect:`Any p;
  (* a key whose result is a linear term: K(1 + s1 - s0), s0 fixed by an
     equation, s1 free in an interval -- the snapped value is that of the
     term, reached by moving s1 *)
  let phi_aff =
    Formula.and_of
      [
        Formula.eq (rvar "s0") (real "7/3");
        Formula.gt (rvar "s1") (real "157/100");
        Formula.lt (rvar "s1") (real "283/100");
      ]
  in
  let p_aff =
    problem_with_result ~sort:Logic.RealTerm.SReal ~phi:phi_aff
      ~res:(T_real.mk_rsub (T_real.mk_radd (real "1") (rvar "s1")) (rvar "s0"))
  in
  (* 1 + s1 - 7/3 ranges over (157/100 - 4/3, 283/100 - 4/3) =
     (71/300, 449/300), whose strips are 0.1575 wide: denominator at most 7 *)
  case "an affine result: the term's value snapped" ~snap:(snap_with [])
    ~expect:(`Simple_in (Q.of_string "71/300", Q.of_string "449/300", 7))
    p_aff;
  case "an affine result: an admissible existing value"
    ~snap:(snap_with [ "1/2" ])
    ~expect:(`Value (Q.make Z.one (Z.of_int 2)))
    p_aff;
  (* over the integers nothing is snapped; the solution is still valid *)
  let ivar s = Term.mk_var (tv s) T_int.SInt in
  let int n = T_int.mk_int (Z.of_int n) in
  let iphi =
    Formula.and_of
      [
        Formula.geq (ivar "s0") (int 3);
        Formula.leq (ivar "s0") (int 9);
        Formula.geq (ivar "s1") (ivar "s0");
      ]
  in
  case "integers: snap is ignored"
    ~snap:(fun _ -> Some [])
    ~expect:`Any
    (problem ~sort:Logic.IntTerm.SInt ~phi:iphi)

let () =
  part_a ();
  part_b ();
  part_c ();
  part_d ();
  part_e ();
  printf "snap_constant_keys: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
