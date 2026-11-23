(* Does the bound on variable elimination by substitution ([Qelim.max_subst_growth])
   stop the tree blow-up of a definition chain, and leave the constraint the same?

   A clause [x1 <> f x0 \/ x2 <> f x1 \/ ... \/ xn >= 0] with
   [f x = ite (x > 0) x (- x)] uses each variable three times, so eliminating the
   chain by substitution gives [xn] a definition whose tree triples with each
   link while it is shared in memory.  Checked, for a chain of n links:
   (a) with no bound, the result's tree grows with n (at least doubling per link
       past a few links): the mechanism is real;
   (b) with a bound, the result's tree stays within a fixed multiple of the bound
       for every n;
   (c) with or without the bound, the universal closures of the result are
       equivalent (asked of Z3 for small n): declining an elimination keeps the
       disequality, which says the same thing;
   (d) on a clause whose definitions are used once each, the bound changes
       nothing (the result is the same formula, as a string).

   Build and run with
     dune build test/qelim_growth.exe && ./_build/default/test/qelim_growth.exe *)
open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    printf "VIOLATION: %s\n" name)

let x i = Term.mk_var (Ident.Tvar (sprintf "x%d" i)) T_int.SInt

(* [f x] uses [x] [uses] times: three for the ite, one for the plain step *)
let step ~uses t =
  if uses = 1 then T_int.mk_add t (T_int.one ())
  else T_bool.ifte (Formula.mk_atom (T_int.mk_gt t (T_int.zero ()))) t (T_int.mk_neg t)

let chain ~uses n =
  Formula.or_of
    (List.init n ~f:(fun i ->
         Formula.mk_atom (T_bool.mk_neq (x (i + 1)) (step ~uses (x i))))
    @ [ Formula.mk_atom (T_int.mk_geq (x n) (T_int.zero ())) ])

let uni_senv n =
  Map.Poly.of_alist_exn
    (List.init (n + 1) ~f:(fun i -> (Ident.Tvar (sprintf "x%d" i), Logic.IntTerm.SInt)))

let elim ~bound phi n =
  Qelim.with_max_subst_growth bound (fun () ->
      snd
        (Qelim.elim_free_univ_vars_old Map.Poly.empty Map.Poly.empty
           (uni_senv n, phi)))

let cap = 100_000

let size phi =
  Logic.Term.ast_size_up_to cap (Logic.ExtTerm.of_old_formula phi)

let closure phi =
  Formula.mk_forall_if_bounded (Set.to_list (Formula.sort_env_of phi)) phi

let valid phi = Z3Smt.Z3interface.is_valid ~id:None Map.Poly.empty phi

let () =
  assert (Option.is_none (Qelim.max_subst_growth_value ()));
  Qelim.with_max_subst_growth (Some 200) (fun () ->
      assert (Option.equal Int.equal (Qelim.max_subst_growth_value ()) (Some 200));
      Qelim.with_max_subst_growth None (fun () ->
          assert (Option.is_none (Qelim.max_subst_growth_value ())));
      assert (Option.equal Int.equal (Qelim.max_subst_growth_value ()) (Some 200));
      assert
        (Domain.join
           (Domain.spawn (fun () ->
                Option.equal Int.equal (Qelim.max_subst_growth_value ())
                  (Some 200)))));
  assert (Option.is_none (Qelim.max_subst_growth_value ()));
  let bound = Some 200 in
  let sizes =
    List.map [ 4; 5; 6; 7; 8 ] ~f:(fun n ->
        (n, size (elim ~bound:None (chain ~uses:3 n) n),
         size (elim ~bound (chain ~uses:3 n) n)))
  in
  List.iter sizes ~f:(fun (n, s0, s1) -> printf "n=%d unbounded %d bounded %d\n" n s0 s1);
  (* (a) *)
  List.iter (List.zip_exn (List.drop_last_exn sizes) (List.tl_exn sizes))
    ~f:(fun ((n, s, _), (_, s', _)) ->
      check (sprintf "(a) unbounded tree at least doubles from n=%d" n) (s' >= 2 * s || s' > cap));
  (* (b) *)
  List.iter sizes ~f:(fun (n, _, s1) ->
      check (sprintf "(b) bounded tree within 10x the bound at n=%d" n) (s1 <= 10 * 200));
  (* (c) *)
  List.iter [ 2; 3; 4 ] ~f:(fun n ->
      let phi = chain ~uses:3 n in
      let r0 = elim ~bound:None phi n and r1 = elim ~bound:(Some 10) phi n in
      check (sprintf "(c) closures equivalent at n=%d" n)
        (valid (Formula.mk_iff (closure r0) (closure r1)));
      check (sprintf "(c) bounded result equivalent to the input at n=%d" n)
        (valid (Formula.mk_iff (closure r1) (closure phi))));
  (* (d) *)
  List.iter [ 3; 6 ] ~f:(fun n ->
      let phi = chain ~uses:1 n in
      check (sprintf "(d) bound inert on single-use definitions at n=%d" n)
        (String.equal
           (Formula.str_of (elim ~bound:None phi n))
           (Formula.str_of (elim ~bound phi n))));
  printf "qelim_growth: %d ok, %d failed\n" !ok !bad;
  exit (if !bad = 0 then 0 else 1)
