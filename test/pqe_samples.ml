(* Properties of the native PQE back end's finite-instantiation refuter
   ([PolyQEnt.Samples.refute]) on random small systems whose universals range
   over finite sets, where the answer is known by brute force.

   A system: integer unknowns [c1], [c2] under a few plain bounds, and one to
   three entailments [forall x:Int. lo <= x <= hi => c1 + c2 x >= k x + m]
   with [lo..hi] inside [-3..3].  Brute force: the conjunction of the plain
   bounds and every entailment at every [x] of its range, asked of Z3; it is
   unsatisfiable iff the system has no solution.

   (1) Soundness (the finite-refutation fact): [Refuted] only when the brute
       force says unsatisfiable.
   (2) Completeness on finite domains: with bounds larger than the number of
       points, [Refuted] whenever the brute force says unsatisfiable, and
       [Open "no new point"] (a model every entailment passed) whenever it
       says satisfiable -- each round adds a point not in the set before
       (the progress property), so the loop cannot stop otherwise.
   (3) The size bound: with [max_conjuncts] equal to the number of plain
       bounds, no instantiation beyond the first round is asked, so the
       answer is never [Refuted] on a system whose plain bounds are
       satisfiable.
   (4) The oracle can fail: a brute force that forgets the top point of each
       range must disagree with the refuter at least once.
   Both answers occur among the trials (checked).

   Prints [ok=N bad=K refuted=R open=O mutants_caught=M/1]; exits 1 when a
   property fails or the mutant goes uncaught. *)
open Core
open Ast
open Ast.LogicOld
module S = PolyQEnt.Samples

let bad = ref 0
let ok = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

let c1 = Ident.Tvar "c1"
let c2 = Ident.Tvar "c2"
let x = Ident.Tvar "x"
let v t = Term.mk_var t T_int.SInt
let i n = T_int.mk_int (Z.of_int n)

let body (lo, hi, k, m) =
  Formula.mk_imply
    (Formula.mk_and
       (Formula.mk_atom (T_int.mk_leq (i lo) (v x)))
       (Formula.mk_atom (T_int.mk_leq (v x) (i hi))))
    (Formula.mk_atom
       (T_int.mk_geq
          (T_int.mk_add (v c1) (T_int.mk_mul (v c2) (v x)))
          (T_int.mk_add (T_int.mk_mul (i k) (v x)) (i m))))

let at e n = Formula.subst (Map.Poly.singleton x (i n)) (body e)

(* [Some true]: unsatisfiable; [Some false]: satisfiable *)
let unsat phis =
  match Z3Smt.Z3interface.check_sat ~id:None Map.Poly.empty phis with
  | `Unsat -> Some true
  | `Sat _ -> Some false
  | _ -> None

let brute ?(drop_top = false) plain ents =
  unsat
    (plain
    @ List.concat_map ents ~f:(fun ((lo, hi, _, _) as e) ->
        List.map (List.range lo (if drop_top then hi else hi + 1)) ~f:(at e)))

let random_system rnd =
  let r a b = a + Random.State.int rnd (b - a + 1) in
  let plain =
    [
      Formula.mk_atom (T_int.mk_leq (v c1) (i (r (-4) 4)));
      Formula.mk_atom (T_int.mk_leq (v c2) (i (r 0 3)));
      Formula.mk_atom (T_int.mk_geq (v c2) (i (r (-3) 0)));
    ]
  in
  let ents =
    List.init (r 1 3) ~f:(fun _ ->
        let lo = r (-3) 3 in
        (lo, r lo 3, r (-4) 4, r (-4) 4))
  in
  (plain, ents)

let refute ~max_conjuncts plain ents =
  S.refute ~max_rounds:100 ~max_conjuncts ~check_timeout_ms:10_000
    ~print:(fun _ -> ())
    ~fenv:Map.Poly.empty
    ~unknowns:[ (c1, T_int.SInt); (c2, T_int.SInt) ]
    ~plain
    (List.map ents ~f:(fun e ->
         { S.universals = [ (x, T_int.SInt) ]; body = body e }))

let () =
  let rnd = Random.State.make [| 10187 |] in
  let refuted = ref 0 and open_ = ref 0 and caught = ref false in
  for t = 1 to 200 do
    let plain, ents = random_system rnd in
    match brute plain ents with
    | None -> ()
    | Some truth ->
        let name = sprintf "trial %d" t in
        (match refute ~max_conjuncts:1000 plain ents with
        | S.Refuted _ ->
            incr refuted;
            check (name ^ ": refuted a satisfiable system") truth
        | S.Open { reason; _ } ->
            incr open_;
            check (name ^ ": open on an unsatisfiable system") (not truth);
            check
              (name ^ ": open for another reason than no new point: " ^ reason)
              (String.equal reason "no new point"));
        (match unsat plain with
        | Some false -> (
            match refute ~max_conjuncts:(List.length plain) plain ents with
            | S.Refuted _ ->
                check (name ^ ": refuted past the size bound") false
            | S.Open _ -> incr ok)
        | _ -> ());
        if
          Option.equal Bool.equal (brute ~drop_top:true plain ents) (Some truth)
          |> not
        then caught := true
  done;
  check "both answers occur" (!refuted > 0 && !open_ > 0);
  printf "ok=%d bad=%d refuted=%d open=%d mutants_caught=%d/1\n" !ok !bad
    !refuted !open_
    (if !caught then 1 else 0);
  if !bad > 0 || not !caught then exit 1
