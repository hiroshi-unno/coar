(* Do the two ways of turning a floating-point hyperplane into small integers
   ([Common.ContFrac.approximate_bw]) keep their contracts?

   Per coordinate ([best_convergent], [approximate_per_coordinate]), on
   random floats made exact with [Q.of_float] and on random rationals:
     (a) error bound: with [p/r] the result for bound [d], [r <= d] and
         [|x - p/r| <= 1/(r r')] for [r'] the next convergent denominator,
         hence [< 1/(r d)];
     (b) monotone: the error does not increase with [d];
     (c) exact once [d >= den x]; [0] stays [0]; the sign is [x]'s and the
         result for [-x] is the negation of the result for [x];
     (d) [approximate_per_coordinate xs d] is [l * best_convergent x_j] for
         [l] the lcm of the denominators, and at the last bound of
         [per_coordinate_schedule] it is the input vector divided by the
         gcd of its entries (the exact ratio, primitive);
     (e) [approximate_bw ~method_:Per_coordinate ~level:0] returns the
         first candidate along the schedule that [accept] takes, or the exact
         primitive vector, and with an always-false [accept] stops.
   Default unchanged:
     (f) [approximate_bw ~method_:Ratio_recursion] returns what the search
         the SVM qualifier domain and the decision-tree WF classifier ran
         before the option existed returns (a verbatim copy below, the same in
         both files modulo names), at [level = 0] with an [accept] that
         compares the classification of random integer points with the exact
         hyperplane's, as both callers do, and at [level > 0];
     (g) both configuration records default to [Ratio_recursion] when the
         field is absent, and read [["Per_coordinate"]].
   End to end:
     (h) [SVM.svm_half_spaces_of] with each method, on random example sets
         whose points are distinct, returns halfspaces among which every
         positive and negative pair is told apart.
   No SMT solver is run.
     dune build test/rational_approximation.exe &&
     ./_build/default/test/rational_approximation.exe *)
open Core
open Common
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    print_endline ("VIOLATION " ^ name))

(* The search both callers ran before [approximate_bw] existed, verbatim
   except that the halfspace is the signed vector and the test is [accept]. *)
let old_search ~approx_level ~accept exact_bw =
  let abs_exact_bw = List.map ~f:Z.abs exact_bw in
  let sorted_abs_exact_bw = List.sort ~compare:Z.compare abs_exact_bw in
  if approx_level <= 0 then
    let len_params = List.length exact_bw - 1 in
    let rec loop level cut =
      let lb = List.nth_exn sorted_abs_exact_bw cut in
      let abs_exact_bw' =
        List.map
          ~f:(fun n -> if Z.Compare.(n >= lb) then n else Z.zero)
          abs_exact_bw
      in
      let abs_approx_bw' = ContFrac.approximate_ratio abs_exact_bw' level in
      let approx_bw' =
        List.zip_exn abs_approx_bw' exact_bw
        |> List.map ~f:(fun (a, s) ->
            if Z.Compare.(s < Z.zero) then Z.(~-a) else a)
      in
      if accept approx_bw' then approx_bw'
      else if cut <= 0 then loop (level + 1) len_params
      else loop level (cut - 1)
    in
    loop 1 len_params
  else
    let abs_approx_bw = ContFrac.approximate_ratio abs_exact_bw approx_level in
    List.zip_exn abs_approx_bw exact_bw
    |> List.map ~f:(fun (a, s) -> if Z.Compare.(s < Z.zero) then Z.(~-a) else a)

let rand_float () =
  let m = Random.float 2. -. 1. in
  let e = Random.int 12 - 6 in
  m *. (2. ** Float.of_int e)

let rand_q () =
  match Random.int 4 with
  | 0 -> Q.zero
  | 1 -> Q.of_float (rand_float ())
  | _ ->
      Q.make
        (Z.of_int (Random.int 2001 - 1000))
        (Z.of_int (1 + Random.int 1000))

let next_den x d =
  List.find (ContFrac.convergents_of_q x) ~f:(fun (_, r) -> Z.Compare.(r > d))
  |> Option.map ~f:snd

let per_coordinate_checks () =
  for _ = 1 to 3000 do
    let x = rand_q () in
    let ds = List.init 12 ~f:(fun _ -> Z.of_int (1 + Random.int 200)) in
    let ds = List.sort ~compare:Z.compare (Z.one :: Z.of_int 1000000 :: ds) in
    let err d = Q.abs Q.(x - ContFrac.best_convergent ~max_den:d x) in
    List.iter ds ~f:(fun d ->
        let a = ContFrac.best_convergent ~max_den:d x in
        let r = Q.den a in
        check "(a) denominator within the bound" Z.Compare.(r <= d);
        (match next_den x d with
        | Some r' ->
            check "(a) error <= 1/(r r')"
              Q.(err d <= of_bigint Z.one / of_bigint Z.(r * r'));
            check "(a) error < 1/(r d)"
              Q.(err d < of_bigint Z.one / of_bigint Z.(r * d))
        | None -> check "(c) exact past the last convergent" Q.(equal a x));
        if Z.Compare.(d >= Q.den x) then check "(c) exact" Q.(equal a x);
        check "(c) sign kept"
          (Q.sign x = 0 || Q.sign a = 0 || Q.sign a = Q.sign x);
        check "(c) odd"
          Q.(equal (ContFrac.best_convergent ~max_den:d (neg x)) (neg a));
        if Q.(equal x zero) then check "(c) zero stays zero" Q.(equal a zero));
    List.iter
      (List.zip_exn (List.drop_last_exn ds) (List.tl_exn ds))
      ~f:(fun (d, d') -> check "(b) monotone in d" Q.(err d' <= err d))
  done;
  for _ = 1 to 1000 do
    let n = 1 + Random.int 5 in
    let bw =
      List.init n ~f:(fun _ ->
          if Random.int 4 = 0 then Z.zero
          else Z.of_int (Random.int 200001 - 100000))
    in
    match ContFrac.normalized_of_bw bw with
    | None ->
        check "(d) zero vector only"
          (List.for_all bw ~f:(fun z -> Z.Compare.(z = Z.zero)))
    | Some xs ->
        let d = Z.of_int (1 + Random.int 50) in
        let r = ContFrac.approximate_per_coordinate xs d in
        let approx = List.map xs ~f:(ContFrac.best_convergent ~max_den:d) in
        let l =
          List.fold approx ~init:Z.one ~f:(fun l x -> Z.lcm l (Q.den x))
        in
        check "(d) l times the approximations"
          (List.for_all2_exn r approx ~f:(fun z a ->
               Q.(equal (of_bigint z) (a * of_bigint l))));
        check "(d) signs kept (a small entry may round to 0)"
          (List.for_all2_exn r bw ~f:(fun z b ->
               Z.sign z = 0 || Z.sign z = Z.sign b));
        check "(d) zero entries stay zero"
          (List.for_all2_exn r bw ~f:(fun z b ->
               Z.Compare.(b <> Z.zero) || Z.Compare.(z = Z.zero)));
        let sched = ContFrac.per_coordinate_schedule xs in
        let last = List.last_exn sched in
        let g = List.fold bw ~init:Z.zero ~f:Z.gcd in
        check "(d) exact primitive at the last bound"
          (List.equal Z.equal
             (ContFrac.approximate_per_coordinate xs last)
             (List.map bw ~f:(fun b -> Z.divexact b g)));
        check "(e) stops with the exact vector when nothing is accepted"
          (List.equal Z.equal
             (ContFrac.approximate_bw ~method_:ContFrac.Per_coordinate ~level:0
                ~accept:(fun _ -> false)
                bw)
             (List.map bw ~f:(fun b -> Z.divexact b g)));
        let k = Random.int (List.length sched) in
        let target =
          ContFrac.approximate_per_coordinate xs (List.nth_exn sched k)
        in
        let first =
          List.find_map_exn sched ~f:(fun d ->
              let c = ContFrac.approximate_per_coordinate xs d in
              if List.equal Z.equal c target then Some c else None)
        in
        check "(e) first accepted candidate"
          (List.equal Z.equal first
             (ContFrac.approximate_bw ~method_:ContFrac.Per_coordinate ~level:0
                ~accept:(List.equal Z.equal target)
                bw))
  done

let eval_bw bw x =
  Z.Compare.(
    List.fold2_exn (List.tl_exn bw) x ~init:(List.hd_exn bw) ~f:(fun s w x ->
        Z.(s + (w * x)))
    >= Z.zero)

let default_unchanged () =
  for _ = 1 to 2000 do
    let n = 1 + Random.int 4 in
    let bw =
      List.init (n + 1) ~f:(fun _ ->
          if Random.int 5 = 0 then Z.zero
          else Z.of_int (Random.int 2000001 - 1000000))
    in
    let points =
      List.init
        (1 + Random.int 30)
        ~f:(fun _ -> List.init n ~f:(fun _ -> Z.of_int (Random.int 41 - 20)))
    in
    let accept c =
      List.for_all points ~f:(fun x -> Bool.(eval_bw c x = eval_bw bw x))
    in
    if List.exists (List.tl_exn bw) ~f:(fun z -> Z.Compare.(z <> Z.zero)) then begin
      check "(f) level 0 unchanged"
        (List.equal Z.equal
           (old_search ~approx_level:0 ~accept bw)
           (ContFrac.approximate_bw ~method_:ContFrac.Ratio_recursion ~level:0
              ~accept bw));
      let pc =
        ContFrac.approximate_bw ~method_:ContFrac.Per_coordinate ~level:0
          ~accept bw
      in
      check "(e) per-coordinate result classifies as the exact one" (accept pc)
    end;
    let level = 1 + Random.int 6 in
    check "(f) level > 0 unchanged"
      (List.equal Z.equal
         (old_search ~approx_level:level ~accept bw)
         (ContFrac.approximate_bw ~method_:ContFrac.Ratio_recursion ~level
            ~accept:(fun _ -> assert false)
            bw))
  done

let config_defaults () =
  (match Classification.DT_WFClassifier.Config.of_yojson (`Assoc []) with
  | Ok c ->
      check "(g) DT default"
        (Stdlib.( = ) c.rational_approximation ContFrac.Ratio_recursion)
  | Error e -> check ("(g) DT loads: " ^ e) false);
  (match
     Classification.DT_WFClassifier.Config.of_yojson
       (`Assoc
          [ ("rational_approximation", `List [ `String "Per_coordinate" ]) ])
   with
  | Ok c ->
      check "(g) DT reads Per_coordinate"
        (Stdlib.( = ) c.rational_approximation ContFrac.Per_coordinate)
  | Error e -> check ("(g) DT reads: " ^ e) false);
  match Qualifier.Generator.Config.of_yojson (`Assoc []) with
  | Ok c ->
      check "(g) generator default"
        (Stdlib.( = ) c.svm_rational_approximation ContFrac.Ratio_recursion)
  | Error e -> check ("(g) generator loads: " ^ e) false

let svm_end_to_end () =
  let module S = Qualifier.SVM in
  for trial = 1 to 40 do
    let n = 1 + (trial mod 3) in
    let pt () = List.init n ~f:(fun _ -> Random.int 21 - 10) in
    let pts =
      List.init 14 ~f:(fun _ -> pt ())
      |> List.dedup_and_sort ~compare:(List.compare Int.compare)
    in
    let pos, neg = List.partition_tf pts ~f:(fun _ -> Random.bool ()) in
    let to_set l =
      Set.Poly.of_list
        (List.map l ~f:(List.map ~f:(fun i -> T_int.mk_int (Z.of_int i))))
    in
    let sorts = List.init n ~f:(fun _ -> T_int.SInt) in
    List.iter [ ContFrac.Ratio_recursion; ContFrac.Per_coordinate ] ~f:(fun m ->
        let params, hs =
          S.svm_half_spaces_of m 0 10.0 sorts (to_set pos) (to_set neg)
        in
        let eval h x =
          let s =
            List.zip_exn (List.map ~f:fst params)
              (List.map x ~f:(fun i -> T_int.mk_int (Z.of_int i)))
            |> Map.Poly.of_alist_exn
          in
          Evaluator.eval (Formula.subst s h)
        in
        List.iter pos ~f:(fun p ->
            List.iter neg ~f:(fun q ->
                check
                  ("(h) pair told apart, "
                  ^ ContFrac.string_of_rational_approximation m)
                  (Set.exists hs ~f:(fun h -> Bool.(eval h p <> eval h q))))))
  done

let () =
  Random.init 20261016;
  per_coordinate_checks ();
  default_unchanged ();
  config_defaults ();
  svm_end_to_end ();
  Printf.printf "rational_approximation: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
