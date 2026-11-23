(* Is MuStrat's LP ranking candidate exact when its questions without a
   coefficient bound are asked over the rationals
   ([chain_pair_lex_candidate_arith = Rational_unbounded])?

   On random sets of regions between two states -- integer points, and
   regions given by linear constraints (a position that decreases by a
   constant or halves, others moving freely or by a constant, some not
   decreasing at all), over integer and over real states -- the unbounded
   construction [RankingCheck.lex_ranking] is asked in its integer form and
   in its rational form (with and without direct points):
   - the rational form finds a ranking whenever the integer form does, and
     with the same number of components (without a coefficient or constant
     bound every question is satisfiable in one form exactly when in the
     other, since an integer solution is a rational one and a rational one
     scaled by the lcm of its denominators is an integer one, so the greedy
     construction takes the same steps);
   - every component list the rational form returns (scaled to integer
     coefficients) satisfies the conditions it was asked for, each proved
     valid by Z3 over the region: some component [f_i] has [f_i(x) >= 0] and
     [f_i(x) >= f_i(y) + 1] there and every earlier component [f_l] has
     [f_l(x) >= f_l(y)];
   - a mutant that reads the rational model without scaling (each value
     truncated to an integer) is caught: some of its components miss a
     condition.

   No benchmark states this: the regions are what a play's refinement
   reads. *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld
module R = PCSatCommon.RankingCheck

let fails = ref 0
let oks = ref 0

let check name b =
  if b then incr oks
  else (
    incr fails;
    printf "FAIL %s\n%!" name)

let var (v, s) = Term.mk_var v s

let num s k =
  if Term.is_real_sort s then T_real.mk_real (Q.of_int k) else T_int.mk_int (Z.of_int k)

let num_z s z =
  if Term.is_real_sort s then T_real.mk_real (Q.of_bigint z) else T_int.mk_int z

let add s a b = if Term.is_real_sort s then T_real.mk_radd a b else T_int.mk_add a b
let sub s a b = if Term.is_real_sort s then T_real.mk_rsub a b else T_int.mk_sub a b

let mul s k t =
  if Term.is_real_sort s then T_real.mk_rmul (num_z s k) t else T_int.mk_mul (num_z s k) t

let names s pre k = List.init k ~f:(fun j -> (Ident.Tvar (sprintf "%s%d" pre (j + 1)), s))

(* [f(ts)] for the component [(cs, c0)] *)
let apply s (cs, c0) ts =
  List.fold2_exn cs ts ~init:(num_z s c0) ~f:(fun acc c t -> add s acc (mul s c (var t)))

let valid phi =
  match Z3Smt.Z3interface.check_valid ~id:None (get_fenv ()) phi with
  | `Valid -> true
  | _ -> false

(* whether [fs] satisfies, on [region], the conditions [lex_ranking] asks:
   some component ranks the region and every earlier one does not increase *)
let satisfies s xs ys fs region =
  List.existsi fs ~f:(fun i fi ->
      let fx = apply s fi xs and fy = apply s fi ys in
      valid
        (Formula.mk_imply region
           (Formula.and_of
              (Formula.geq fx (num s 0)
              :: Formula.geq (sub s fx fy) (num s 1)
              :: List.map (List.take fs i) ~f:(fun fl ->
                     Formula.geq (apply s fl xs) (apply s fl ys))))))

(* a random region over [n] positions *)
let region st s xs ys =
  let n = List.length xs in
  let x j = var (List.nth_exn xs j) and y j = var (List.nth_exn ys j) in
  let rnd k = Random.State.int st k in
  match rnd 4 with
  | 0 ->
      (* an integer point *)
      Formula.and_of
        (List.map (xs @ ys) ~f:(fun v -> Formula.eq (var v) (num s (rnd 9 - 4))))
  | _ ->
      let p = rnd n in
      let lo = rnd 5 - 2 in
      let main =
        match rnd 4 with
        | 0 ->
            (* y_p <= x_p - d *)
            [ Formula.geq (x p) (num s lo); Formula.leq (y p) (sub s (x p) (num s (1 + rnd 3))) ]
        | 1 ->
            (* halving: 2 y_p <= x_p, x_p >= 1 *)
            [ Formula.geq (x p) (num s (1 + rnd 3)); Formula.leq (mul s (Z.of_int 2) (y p)) (x p) ]
        | 2 ->
            (* y_p = x_p - 1 guarded by a combination with another position *)
            let q = rnd n in
            [
              Formula.geq (add s (x p) (x q)) (num s lo);
              Formula.eq (y p) (sub s (x p) (num s 1));
            ]
        | _ ->
            (* not decreasing: no ranking for this region *)
            [ Formula.geq (x p) (num s lo); Formula.eq (y p) (add s (x p) (num s (rnd 2))) ]
      in
      let others =
        List.concat
          (List.init n ~f:(fun j ->
               if j = p then []
               else
                 match rnd 3 with
                 | 0 -> []
                 | 1 -> [ Formula.eq (y j) (add s (x j) (num s (rnd 5 - 2))) ]
                 | _ -> [ Formula.leq (y j) (mul s (Z.of_int (1 + rnd 3)) (x j)) ]))
      in
      Formula.and_of (main @ others)

let () =
  let st = Random.State.make [| 20261016 |] in
  let truncate (cs, c0) = (List.map cs ~f:Q.to_bigint, Q.to_bigint c0) in
  let fractional = ref 0 in
  let observe (cs, c0) =
    if List.exists (c0 :: cs) ~f:(fun q -> not (Z.equal (Q.den q) Z.one)) then incr fractional;
    R.scale_to_integers (cs, c0)
  in
  let t_int = ref 0. and t_rat = ref 0. in
  let both = ref 0 and neither = ref 0 and rat_only = ref 0 and int_only = ref 0 in
  let caught = ref 0 in
  let now () = Common.PhaseTime.now () in
  let timed r f =
    let t = now () in
    let v = f () in
    r := !r +. (now () -. t);
    v
  in
  for trial = 1 to 80 do
    let s = if trial % 4 = 0 then T_real.SReal else T_int.SInt in
    let n = 1 + Random.State.int st 3 in
    let xs = names s "lx" n and ys = names s "ly" n in
    let m = 1 + Random.State.int st 4 in
    let regions = List.init m ~f:(fun _ -> region st s xs ys) in
    let read =
      List.filter_map regions ~f:(fun phi ->
          Option.map
            (R.region_rows xs ys phi)
            ~f:(fun rows -> (phi, rows)))
    in
    let rows = List.map read ~f:snd in
    let tag = sprintf "trial %d (n=%d, %d region(s), %s)" trial n (List.length rows)
        (if Term.is_real_sort s then "real" else "int") in
    if not (List.is_empty rows) then
      List.iter [ false; true ] ~f:(fun direct_points ->
          let tag = sprintf "%s direct=%b" tag direct_points in
          let ri =
            timed t_int (fun () ->
                R.lex_ranking ~timeout_ms:5000 ~direct_points ~depth:3 ~n rows)
          in
          let rr =
            timed t_rat (fun () ->
                R.lex_ranking ~timeout_ms:5000 ~rational:true ~scale:observe ~direct_points
                  ~depth:3 ~n rows)
          in
          (match (ri, rr) with
          | Some _, Some _ -> incr both
          | None, None -> incr neither
          | None, Some _ -> incr rat_only
          | Some _, None -> incr int_only);
          check (tag ^ ": the rational form finds a ranking whenever the integer form does")
            (Option.is_none ri || Option.is_some rr);
          check (tag ^ ": the two forms find the same number of components")
            (Stdlib.( = ) (Option.map ri ~f:List.length) (Option.map rr ~f:List.length));
          Option.iter rr ~f:(fun fs ->
              check (tag ^ ": the scaled components satisfy every region's conditions")
                (List.for_all read ~f:(fun (phi, _) -> satisfies s xs ys fs phi)));
          (* the mutant: the rational model read without scaling *)
          match
            R.lex_ranking ~timeout_ms:5000 ~rational:true ~scale:truncate ~direct_points ~depth:3
              ~n rows
          with
          | Some fs when not (List.for_all read ~f:(fun (phi, _) -> satisfies s xs ys fs phi)) ->
              incr caught
          | _ -> ())
  done;
  check
    (sprintf "the mutant reading the rational model without scaling is caught (%d trial(s))"
       !caught)
    (!caught > 0);
  printf
    "outcomes: both %d, neither %d, rational only %d, integer only %d; fractional rational \
     models %d; mutant caught %d; integer %.2f s, rational %.2f s\n"
    !both !neither !rat_only !int_only !fractional !caught !t_int !t_rat;
  printf "%d ok, %d violations\n" !oks !fails;
  if !fails > 0 then exit 1
