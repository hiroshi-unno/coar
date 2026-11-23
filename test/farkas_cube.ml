(* Does the one Farkas module of the linear-arithmetic library keep its
   contracts, and did folding the ranking constructions' own copies of the
   affine Farkas statement into it keep their constraints?

   - [Farkas.refute] on random small conjunctions of linear comparisons over
     integer or real columns (strict ones included): a certificate is
     returned only when [Farkas.is_refutation] accepts it in exact rational
     arithmetic, and Z3 independently finds the conjunction unsatisfiable;
     [Feasible] only when Z3 finds it satisfiable over the rationals (the
     columns read as reals).
   - Hand cases from Farkas' lemma and Motzkin's theorem: two parallel
     half-planes, a triangle, a strict pair [x < 0], [x >= 0], and a
     satisfiable pair [x <= 0], [x >= 0].
   - The integer caveat: [2 x = 1] is rationally feasible, so [refute]
     declines ([Feasible]); rounded row by row ([Rows.tighten_integer]) it is
     refuted; [z = 2 x], [z = 2 y + 1] is declined both ways.
   - A mutant certificate (one multiplier perturbed) is rejected by
     [is_refutation] on some refuted cube.
   - [Farkas.combination] builds, for the three statements the ranking
     constructions used to write out themselves (the linear-ranking test of
     a region, the nested-ranking implication, the multi-location
     implication over the reals), the very constraints those copies built
     (fresh names numbered by first occurrence); the copies are reproduced
     verbatim below as references.
   - [Farkas.farkas_rows] against the same reference shape (its rows of
     [Rows.region_rows]), fresh names aside.

   Build and run with
     dune build test/farkas_cube.exe && ./_build/default/test/farkas_cube.exe *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld

let fails = ref 0
let oks = ref 0

let check name b =
  if b then incr oks
  else (
    incr fails;
    printf "FAIL %s\n%!" name)

let var (v, s) = Term.mk_var v s

let num_of s k =
  if Term.is_real_sort s then T_real.mk_real (Q.of_int k)
  else T_int.mk_int (Z.of_int k)

let lin s cs vs k =
  let mul = if Term.is_real_sort s then T_real.mk_rmul else T_int.mk_mul in
  let add = if Term.is_real_sort s then T_real.mk_radd else T_int.mk_add in
  List.fold2_exn cs vs ~init:(num_of s k) ~f:(fun acc c v ->
      add acc (mul (num_of s c) (var v)))

let z3_sat phi =
  match
    Z3Smt.Z3interface.check_sat ~timeout:(Some 10000) ~id:None (get_fenv ())
      [ phi ]
  with
  | `Sat _ -> `Sat
  | `Unsat -> `Unsat
  | _ -> `Unknown

let as_real zs phi =
  (* the same conjunction with every column read as a real *)
  let sub =
    Map.Poly.of_alist_exn
      (List.map zs ~f:(fun (v, _) -> (v, Term.mk_var v T_real.SReal)))
  in
  Formula.subst sub phi

let random_cube rng s zs =
  let n_atoms = 2 + Random.State.int rng 4 in
  Formula.and_of
    (List.init n_atoms ~f:(fun _ ->
         let cs = List.map zs ~f:(fun _ -> Random.State.int rng 5 - 2) in
         let t = lin s cs zs (Random.State.int rng 7 - 3) in
         let zero = num_of s 0 in
         match Random.State.int rng 5 with
         | 0 -> Formula.leq t zero
         | 1 -> Formula.lt t zero
         | 2 -> Formula.geq t zero
         | 3 -> Formula.gt t zero
         | _ -> Formula.eq t zero))

let () =
  let rng = Random.State.make [| 20261030 |] in
  let refuted = ref 0 and feasible = ref 0 and mutant_caught = ref 0 in
  for trial = 1 to 200 do
    let s = if trial % 2 = 0 then T_real.SReal else T_int.SInt in
    let zs =
      List.init
        (1 + Random.State.int rng 3)
        ~f:(fun j -> (Ident.Tvar (sprintf "x%d" j), s))
    in
    let cube = random_cube rng s zs in
    let tag = sprintf "trial %d (%s)" trial (Formula.str_of cube) in
    match Linarith.Rows.cube_rows_over zs cube with
    | None -> check (tag ^ ": a linear cube is read") false
    | Some rows -> (
        match Linarith.Farkas.refute rows with
        | Refuted lambda ->
            incr refuted;
            check
              (tag ^ ": the certificate is exact")
              (Linarith.Farkas.is_refutation rows lambda);
            check
              (tag ^ ": Z3 finds the cube unsatisfiable")
              (Stdlib.( = ) (z3_sat (as_real zs cube)) `Unsat);
            let perturbed =
              List.mapi lambda ~f:(fun j l ->
                  if j = 0 then Q.(l + of_ints 1 3) else l)
            in
            if not (Linarith.Farkas.is_refutation rows perturbed) then
              incr mutant_caught
        | Feasible ->
            incr feasible;
            check
              (tag ^ ": Z3 finds the cube satisfiable over the rationals")
              (Stdlib.( = ) (z3_sat (as_real zs cube)) `Sat)
        | Undecided r -> check (tag ^ ": decided (" ^ r ^ ")") false)
  done;
  check "some certificate was perturbed into a rejected one" (!mutant_caught > 0);
  printf "random cubes: %d refuted, %d feasible, mutant caught %d\n%!" !refuted
    !feasible !mutant_caught

(* hand cases *)
let () =
  let x = (Ident.Tvar "x", T_real.SReal)
  and y = (Ident.Tvar "y", T_real.SReal) in
  let r k = T_real.mk_real (Q.of_int k) in
  let cases =
    [
      ( "parallel half-planes",
        [ x ],
        Formula.and_of [ Formula.leq (var x) (r 0); Formula.geq (var x) (r 1) ],
        true );
      ( "triangle",
        [ x; y ],
        Formula.and_of
          [
            Formula.geq (var x) (r 0);
            Formula.geq (var y) (r 0);
            Formula.leq (T_real.mk_radd (var x) (var y)) (r (-1));
          ],
        true );
      ( "strict pair",
        [ x ],
        Formula.and_of [ Formula.lt (var x) (r 0); Formula.geq (var x) (r 0) ],
        true );
      ( "touching pair",
        [ x ],
        Formula.and_of [ Formula.leq (var x) (r 0); Formula.geq (var x) (r 0) ],
        false );
    ]
  in
  List.iter cases ~f:(fun (name, zs, cube, unsat) ->
      match Linarith.Rows.cube_rows_over zs cube with
      | None -> check (name ^ ": read") false
      | Some rows -> (
          match Linarith.Farkas.refute rows with
          | Refuted lambda ->
              check (name ^ ": refuted as expected") unsat;
              check (name ^ ": exact")
                (Linarith.Farkas.is_refutation rows lambda)
          | Feasible -> check (name ^ ": feasible as expected") (not unsat)
          | Undecided r -> check (name ^ ": decided (" ^ r ^ ")") false))

(* the integer caveat *)
let () =
  let x = (Ident.Tvar "x", T_int.SInt)
  and y = (Ident.Tvar "y", T_int.SInt)
  and z = (Ident.Tvar "z", T_int.SInt) in
  let i k = T_int.mk_int (Z.of_int k) in
  let two v = T_int.mk_mul (i 2) (var v) in
  let outcome ~tighten zs cube =
    match Linarith.Rows.cube_rows_over zs cube with
    | None -> `Unread
    | Some rows -> (
        let rows =
          if tighten then List.map rows ~f:(Linarith.Rows.tighten_integer zs)
          else rows
        in
        match Linarith.Farkas.refute rows with
        | Refuted _ -> `Refuted
        | Feasible -> `Feasible
        | Undecided _ -> `Undecided)
  in
  let half = Formula.eq (two x) (i 1) in
  check "2x = 1: declined over the rationals"
    (Stdlib.( = ) (outcome ~tighten:false [ x ] half) `Feasible);
  check "2x = 1: refuted once rounded over the integers"
    (Stdlib.( = ) (outcome ~tighten:true [ x ] half) `Refuted);
  let parity =
    Formula.and_of
      [
        Formula.eq (var z) (two x);
        Formula.eq (var z) (T_int.mk_add (two y) (i 1));
      ]
  in
  check "z = 2x, z = 2y + 1: declined over the rationals"
    (Stdlib.( = ) (outcome ~tighten:false [ x; y; z ] parity) `Feasible);
  check "z = 2x, z = 2y + 1: still declined once rounded"
    (Stdlib.( = ) (outcome ~tighten:true [ x; y; z ] parity) `Feasible)

(* The three statements the ranking constructions wrote out themselves before
   they were folded into [Farkas.combination], copied verbatim (from
   [region_has_linear_ranking], [region_nested_ranking] and
   [multi_location_llrf] as of the commit before the fold), against the same
   statements built from [Farkas.combination]. *)
let normalise str =
  let tbl = Hashtbl.create (module String) in
  let buf = Buffer.create (String.length str) in
  let len = String.length str in
  let rec go pos =
    if pos >= len then ()
    else
      let prefix =
        List.find [ "RL_"; "RN_"; "RC_"; "LLRF_l" ] ~f:(fun p ->
            String.is_substring_at str ~pos ~substring:p)
      in
      match prefix with
      | Some p ->
          let stop = ref (pos + String.length p) in
          while
            !stop < len
            && not (Char.is_whitespace str.[!stop] || Char.equal str.[!stop] ')')
          do
            incr stop
          done;
          let name = String.sub str ~pos ~len:(!stop - pos) in
          let k =
            Hashtbl.find_or_add tbl name ~default:(fun () -> Hashtbl.length tbl)
          in
          Buffer.add_string buf (sprintf "%s#%d" p k);
          go !stop
      | None ->
          Buffer.add_char buf str.[pos];
          go (pos + 1)
  in
  go 0;
  Buffer.contents buf

let str phis =
  normalise (String.concat ~sep:" & " (List.map phis ~f:Formula.str_of))

(* reference: [region_has_linear_ranking]'s statement *)
let old_linear_ranking n rows =
  let int_var () =
    Term.mk_var (Ident.mk_fresh_tvar ~prefix:(Some "RC_") ()) T_int.SInt
  in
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
      (List.map2_exn ls rows ~f:(fun l (_, b) ->
           T_int.mk_mul (T_int.mk_int b) l))
  in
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
  (Formula.leq (beta l1) (T_int.mk_int Z.minus_one) :: nonneg) @ cols

let new_linear_ranking n rows =
  let int_var () =
    Term.mk_var (Ident.mk_fresh_tvar ~prefix:(Some "RC_") ()) T_int.SInt
  in
  let cs = List.init n ~f:(fun _ -> int_var ()) in
  let l1 = Linarith.Farkas.combination ~prefix:"RC_" rows in
  let l2 = Linarith.Farkas.combination ~prefix:"RC_" rows in
  let nonneg = l1.nonneg @ l2.nonneg in
  let cols =
    List.concat
    @@ List.init n ~f:(fun j ->
        let c = List.nth_exn cs j in
        [
          Formula.eq (l1.column j) (T_int.mk_neg c);
          Formula.eq (l1.column (n + j)) c;
          Formula.eq (l2.column j) (T_int.mk_neg c);
          Formula.eq (l2.column (n + j)) (T_int.zero ());
        ])
  in
  (Formula.leq l1.bound (T_int.mk_int Z.minus_one) :: nonneg) @ cols

(* reference: [region_nested_ranking]'s [farkas] *)
let old_nested n rows a beta =
  let zero = T_int.zero () in
  let int_var () =
    Term.mk_var (Ident.mk_fresh_tvar ~prefix:(Some "RN_") ()) T_int.SInt
  in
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
  (Formula.leq lb beta :: List.map ls ~f:(fun l -> Formula.geq l zero))
  @ List.init (2 * n) ~f:(fun col -> Formula.eq (dot col) (a col))

let new_nested n rows a beta =
  let c = Linarith.Farkas.combination ~prefix:"RN_" rows in
  (Formula.leq c.bound beta :: c.nonneg)
  @ List.init (2 * n) ~f:(fun col -> Formula.eq (c.column col) (a col))

(* reference: [multi_location_llrf]'s [implies], over the reals *)
let old_llrf w rows a beta =
  let num = Linarith.Farkas.Num.real_num in
  let zero = Linarith.Farkas.Num.zero num in
  let ls =
    List.map rows ~f:(fun _ ->
        Term.mk_var (Ident.mk_fresh_tvar ~prefix:(Some "LLRF_l") ()) num.sort)
  in
  let dot col =
    num.sum
      (List.map2_exn ls rows ~f:(fun l (ks, _) ->
           num.mul (List.nth_exn ks col) l))
  in
  Formula.leq
    (num.sum (List.map2_exn ls rows ~f:(fun l (_, b) -> num.mul b l)))
    beta
  :: List.map ls ~f:(fun l -> Formula.geq l zero)
  @ List.init w ~f:(fun col -> Formula.eq (dot col) (a col))

let new_llrf w rows a beta =
  let num = Linarith.Farkas.Num.real_num in
  let c = Linarith.Farkas.combination ~num ~prefix:"LLRF_l" rows in
  (Formula.leq c.bound beta :: c.nonneg)
  @ List.init w ~f:(fun col -> Formula.eq (c.column col) (a col))

(* reference: [farkas_rows] as it stood in [Rows] before the fold *)
let old_farkas_rows ~n rows a beta =
  let num = Linarith.Farkas.Num.int_num in
  let zero = Linarith.Farkas.Num.zero num in
  let width =
    List.fold rows ~init:(2 * n) ~f:(fun w (ks, _) -> max w (List.length ks))
  in
  let a col = if col < 2 * n then a col else zero in
  let ls =
    List.map rows ~f:(fun _ ->
        Term.mk_var (Ident.mk_fresh_tvar ~prefix:(Some "RL_") ()) num.sort)
  in
  let dot col =
    num.sum
      (List.map2_exn ls rows ~f:(fun l (ks, _) ->
           num.mul (List.nth_exn ks col) l))
  in
  let lb = num.sum (List.map2_exn ls rows ~f:(fun l (_, b) -> num.mul b l)) in
  (Formula.leq lb beta :: List.map ls ~f:(fun l -> Formula.geq l zero))
  @ List.init width ~f:(fun col -> Formula.eq (dot col) (a col))

let () =
  let rng = Random.State.make [| 1029 |] in
  for trial = 1 to 40 do
    let n = 1 + Random.State.int rng 3 in
    let rows =
      List.init
        (1 + Random.State.int rng 5)
        ~f:(fun _ ->
          ( List.init (2 * n) ~f:(fun _ -> Z.of_int (Random.State.int rng 7 - 3)),
            Z.of_int (Random.State.int rng 9 - 4) ))
    in
    let tag = sprintf "fold trial %d" trial in
    check
      (tag ^ ": the linear-ranking statement")
      (String.equal
         (str (old_linear_ranking n rows))
         (str (new_linear_ranking n rows)));
    let a col = T_int.mk_int (Z.of_int (col - n)) in
    check
      (tag ^ ": the nested-ranking implication")
      (String.equal
         (str (old_nested n rows a (T_int.mk_int Z.one)))
         (str (new_nested n rows a (T_int.mk_int Z.one))));
    let ar col = T_real.mk_real (Q.of_int (col - n)) in
    check
      (tag ^ ": the multi-location implication")
      (String.equal
         (str (old_llrf (2 * n) rows ar (T_real.mk_real Q.one)))
         (str (new_llrf (2 * n) rows ar (T_real.mk_real Q.one))));
    check (tag ^ ": farkas_rows")
      (String.equal
         (str (old_farkas_rows ~n rows a (T_int.mk_int Z.one)))
         (str (Linarith.Farkas.farkas_rows ~n rows a (T_int.mk_int Z.one))))
  done

(* Agreement at finitely many points does not establish an affine identity. *)
let () =
  List.iter [ T_int.SInt; T_real.SReal ] ~f:(fun sort ->
      let name = Ident.Tvar "affine_adversary" in
      let x = Term.mk_var name sort in
      let k = num_of sort in
      let sub, mul =
        if Term.is_real_sort sort then (T_real.mk_rsub, T_real.mk_rmul)
        else (T_int.mk_sub, T_int.mk_mul)
      in
      let polynomial = mul x (mul (sub x (k 1)) (sub x (k 2))) in
      let zs = [ (name, sort) ] in
      check "a cubic vanishing at every old probe is not affine"
        (Option.is_none (Linarith.Rows.affine_over zs polynomial));
      let cube =
        Formula.and_of [ Formula.gt polynomial (k 0); Formula.eq x (k 3) ]
      in
      let rows = Linarith.Rows.cube_rows_over zs cube in
      check "nonlinear cubes are refused before constructing certificates"
        (Option.is_none rows);
      check "row extraction cannot refute a satisfiable nonlinear cube"
        (match rows with
        | None -> true
        | Some rows -> (
            match Linarith.Farkas.refute rows with
            | Refuted _ -> Stdlib.( = ) (z3_sat cube) `Unsat
            | _ -> true));
      let affine = sub (mul (k 3) x) (k 2) in
      check "ordinary affine coefficients and constant are retained"
        (match Linarith.Rows.affine_over zs affine with
        | Some ([ c ], constant) ->
            Q.equal c (Q.of_int 3) && Q.equal constant (Q.of_int (-2))
        | _ -> false));
  let v = Ident.Tvar "affine_integer" in
  let x = Term.mk_var v T_int.SInt in
  check "integer division hidden by the old probes is refused"
    (Option.is_none
       (Linarith.Rows.affine_over
          [ (v, T_int.SInt) ]
          (T_int.mk_div Value.Euclidean x (T_int.mk_int (Z.of_int 3)))));
  let half =
    T_real.mk_rdiv (T_irb.mk_int_to_real x) (T_real.mk_real (Q.of_int 2))
  in
  check "rational scaling of an integer-to-real cast remains affine"
    (match Linarith.Rows.affine_over [ (v, T_int.SInt) ] half with
    | Some ([ c ], constant) ->
        Q.equal c (Q.of_ints 1 2) && Q.equal constant Q.zero
    | _ -> false)

let () =
  let constant_is expected term =
    match Linarith.Rows.affine_over [] term with
    | Some ([], actual) -> Q.equal actual (Q.of_int expected)
    | _ -> false
  in
  check "constant absolute value is retained"
    (constant_is 3 (T_int.mk_abs (T_int.mk_int (Z.of_int (-3)))));
  check "constant Euclidean division is retained"
    (constant_is (-2)
       (T_int.mk_div Value.Euclidean
          (T_int.mk_int (Z.of_int (-3)))
          (T_int.mk_int (Z.of_int 2))))

let () =
  printf "%d ok, %d violations\n" !oks !fails;
  if !fails > 0 then exit 1
