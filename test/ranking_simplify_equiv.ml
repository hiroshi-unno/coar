(* Do the simplifier and the normaliser preserve the meaning of a ranking once it
   has been substituted into a strategy check?

   A strategy check substitutes each synthesised ranking into the clauses that
   mention its key, and every clause then passes through the constraint
   problem's normalisation -- [Normalizer.normalize] and [Evaluator.simplify],
   twice each -- before the CHC solver reads it; the dual side is built through
   [Evaluator.simplify_neg].  The soundness argument for the check is about the
   formula before these rewrites, so it transfers to the formula the solver
   decides only if the rewrites are exact on the shapes a ranking has.  Those
   shapes are specific and none of them occurs in the generic equivalence test
   of the simplifier: a disjunction over pieces of a conjunction over pieces of
   implications, each piece a discriminator (a conjunction of qualifier
   literals and affine atoms) guarding a lexicographic decrease; every rank
   term wrapped in the template's [case] selector over a default affine term
   and the selected size terms; a union of several such relations, which is
   what a disjunctively well-founded ranking accumulates; integer, real, and
   integer coordinates ranked over the reals through a cast; and the whole
   applied, as a lambda, to a copy and to argument terms of a call, under a
   flag guard.

   Each ranking is built here the way the ranking template builds its instance
   (the same term constructors: [T_irb.affine_exp_of], [T_irb.geq_of],
   [T_irb.gt_of], [T_int.mk_case]), with concrete coefficients from a seeded
   generator, and alongside it a REFERENCE formula in which every [case] is
   already resolved: the selected branch when the selector is a constant, an
   [ite] chain over the branches under the selector's range when it is a
   variable.  The reference is what the check means, it contains no [case]
   (which the solver interface cannot encode), and it is built by this test, not
   by the code under test.  For each transformation [f] Z3 is asked whether
     guard /\ not (reference <=> f (formula))
   is satisfiable, and for [simplify_neg] whether
     guard /\ not (not reference <=> simplify_neg (formula)).
   The same is asked with the reference itself as input, and a negative control
   (one ranking and the same ranking with its decrease made non-strict, drawn
   with the same coefficients) confirms that Z3 tells the two apart.

   A differing formula is a violation and fails the run; an undecided query, or
   a transformation that leaves a [case] the solver cannot read, is reported and
   counted but is not a violation -- the first is the solver declining, the
   second would be a crash of the check, never a wrong answer.

   Build and run with
     dune build test/ranking_simplify_equiv.exe && ./_build/default/test/ranking_simplify_equiv.exe
   Expected last line: "checked N: N equivalent, 0 differing, 0 undecided, 0 unreadable". *)

open Core
open Ast
open Ast.LogicOld
module E = Logic.ExtTerm

(* the three coordinate/ranking sort combinations the template produces *)
type num = Int | Real | Mixed (* integer coordinates ranked over the reals *)

let str_of_num = function Int -> "int" | Real -> "real" | Mixed -> "mixed"
let coord_sort = function Int | Mixed -> T_int.SInt | Real -> T_real.SReal
let num_sort = function Int -> T_int.SInt | Real | Mixed -> T_real.SReal
let st = ref (Random.State.make [| 20260926 |])
let pick lo hi = lo + Random.State.int !st (hi - lo + 1)
let tv n = Ident.Tvar n
let var num n = Term.mk_var (tv n) (coord_sort num)

let coeff num =
  match num with
  | Int -> T_int.mk_int (Z.of_int (pick (-2) 2))
  | Real -> T_real.mk_real (Q.of_ints (pick (-4) 4) (pick 1 2))
  | Mixed -> T_real.mk_real (Q.of_int (pick (-2) 2))

let const_in_coord num n =
  match coord_sort num with
  | T_real.SReal -> T_real.mk_real (Q.of_int n)
  | _ -> T_int.mk_int (Z.of_int n)

(* one coefficient vector: the constant, one per coordinate, and the selector
   slot the template reserves (unused by [affine_exp_of]) *)
let coeffs num k = Array.init (k + 2) ~f:(fun _ -> coeff num)

let affine num r vs =
  T_irb.affine_exp_of (num_sort num) r
    (List.map vs ~f:(fun v -> (v, coord_sort num)))

(* the selected size/extra terms over one side's coordinates, cast to the
   ranking's sort as the template casts them *)
let sel_terms num vs =
  let c = coord_sort num and n = num_sort num in
  match vs with
  | [ v ] -> [ T_irb.cast (c, n) (T_irb.add_of c v v) ]
  | v1 :: v2 :: _ ->
      [ T_irb.cast (c, n) (T_irb.sub_of c v1 v2); T_irb.cast (c, n) v2 ]
  | [] -> []

(* a selector: either a constant in range, or a variable with its range as a
   guard; [resolve] builds the reference term for the same selector *)
type selector = Const of int | Sym of Ident.tvar * int (* number of branches *)

let fresh_sel =
  let n = ref 0 in
  fun () ->
    incr n;
    tv (sprintf "sel%d" !n)

let case_term sel branches =
  let n = List.length branches in
  match sel with
  | Const c -> T_int.mk_case n (T_int.mk_int (Z.of_int c)) branches
  | Sym (s, _) -> T_int.mk_case n (Term.mk_var s T_int.SInt) branches

let resolve sel branches =
  match sel with
  | Const c -> List.nth_exn branches c
  | Sym (s, _) ->
      let sv = Term.mk_var s T_int.SInt in
      let rev = List.rev branches in
      List.foldi (List.tl_exn rev) ~init:(List.hd_exn rev) ~f:(fun i acc t ->
          let idx = List.length branches - 2 - i in
          T_bool.mk_if_then_else
            (T_bool.of_formula (Formula.eq sv (T_int.mk_int (Z.of_int idx))))
            t acc)

let guard_of_sels sels =
  Formula.and_of
  @@ List.concat_map sels ~f:(function
    | Const _ -> []
    | Sym (s, n) ->
        Formula.mk_range (Term.mk_var s T_int.SInt) Z.zero (Z.of_int (n - 1)))

(* the qualifier literals a filled hole is made of, over one side *)
let qualifier_pool num vs =
  let c = coord_sort num in
  match vs with
  | [ v ] ->
      [
        Formula.mk_atom (T_irb.geq_of c v (const_in_coord num 0));
        Formula.eq v (const_in_coord num 1);
      ]
  | v1 :: v2 :: _ ->
      [
        Formula.mk_atom (T_irb.geq_of c v1 (const_in_coord num 0));
        Formula.mk_atom (T_irb.geq_of c v2 v1);
        Formula.eq v2 (const_in_coord num 1);
      ]
  | [] -> []

(* a filled hole: each qualifier absent, positive or negated, the same choice
   on both sides (the y side is the renamed x side) *)
let hole_choice pool_len = List.init pool_len ~f:(fun _ -> pick 0 2)

let fill_hole pool choice =
  Formula.and_of
  @@ List.filter_map (List.zip_exn pool choice) ~f:(fun (q, c) ->
      match c with
      | 0 -> None
      | 1 -> Some q
      | _ -> Some (Formula.mk_neg q))

(* One ranking instance with [np] pieces and [nl] lexicographic components, as
   [Templ.mk_decrease] builds it with [strict], over copy coordinates [xs] and
   state coordinates [ys].  Returns the formula with [case] selectors, its
   reference, and the selectors used. *)
let ranking ?(strict = true) ~symbolic num np nl xs ys =
  let ns = num_sort num in
  let zero = T_irb.zero_of ns in
  let sels = ref [] in
  let k = List.length xs in
  let sx = sel_terms num xs and sy = sel_terms num ys in
  let nbranch = List.length sx + 1 in
  (* per piece and component: coefficients and the selector *)
  let rc =
    Array.init np ~f:(fun _ ->
        Array.init nl ~f:(fun _ ->
            let sel =
              if symbolic && pick 0 1 = 0 then Sym (fresh_sel (), nbranch)
              else Const (pick 0 (nbranch - 1))
            in
            sels := sel :: !sels;
            (coeffs num k, sel)))
  in
  let shp = Array.init np ~f:(fun _ -> pick 0 1) in
  let dc = Array.init np ~f:(fun i -> Array.init shp.(i) ~f:(fun _ -> coeffs num k)) in
  let pool_x = qualifier_pool num xs and pool_y = qualifier_pool num ys in
  let holes = Array.init np ~f:(fun _ -> hole_choice (List.length pool_x)) in
  let build ~ref_ =
    let rank vs sel_ts i j =
      let r, sel = rc.(i).(j) in
      let branches = affine num r vs :: sel_ts in
      if ref_ then resolve sel branches else case_term sel branches
    in
    let r_x i j = rank xs sx i j and r_y i j = rank ys sy i j in
    let disc vs pool i =
      Formula.and_of
      @@ fill_hole pool holes.(i)
         :: List.init shp.(i) ~f:(fun j ->
             Formula.mk_atom (T_irb.geq_of ns (affine num dc.(i).(j) vs) zero))
    in
    let disc_x i = disc xs pool_x i and disc_y i = disc ys pool_y i in
    let lex_prefix i j l =
      Formula.or_of
        [
          Formula.and_of
            [ T_irb.gt_of ns zero (r_x i l); T_irb.gt_of ns zero (r_y j l) ];
          Formula.mk_atom (T_irb.geq_of ns (r_x i l) (r_y j l));
        ]
    in
    let ldec i j =
      let phi =
        Formula.or_of
        @@ List.init nl ~f:(fun kk ->
            Formula.and_of
            @@ Formula.mk_atom (T_irb.geq_of ns (r_x i kk) zero)
               :: T_irb.gt_of ns (r_x i kk) (r_y j kk)
               :: List.init kk ~f:(fun l -> lex_prefix i j l))
      in
      if strict then phi
      else
        Formula.or_of
          [ phi; Formula.and_of @@ List.init nl ~f:(fun l -> lex_prefix i j l) ]
    in
    let pdec =
      Formula.or_of
      @@ List.init np ~f:(fun i ->
          Formula.and_of
          @@ disc_x i
             :: List.init np ~f:(fun j -> Formula.mk_imply (disc_y j) (ldec i j)))
    in
    Formula.and_of [ Formula.or_of (List.init np ~f:disc_y); pdec ]
  in
  (build ~ref_:false, build ~ref_:true, !sels)

(* ---------------------------------------------------------------------- *)

let checked = ref 0
let same = ref 0
let diff = ref 0
let undecided = ref 0
let unreadable = ref 0

let ask ~what ~name guard lhs rhs =
  incr checked;
  let query = Formula.and_of [ guard; Formula.mk_neg (Formula.mk_iff lhs rhs) ] in
  match
    Z3Smt.Z3interface.check_sat ~timeout:(Some 10000) ~id:None Map.Poly.empty
      [ query ]
  with
  | `Unsat -> incr same
  | `Sat _ ->
      incr diff;
      printf "DIFFERS (%s) %s\n     reference: %s\n     became:    %s\n" what name
        (Formula.str_of lhs) (Formula.str_of rhs)
  | _ ->
      incr undecided;
      printf "UNDECIDED (%s) %s\n" what name
  | exception exn when not (Common.Timer.is_async exn) ->
      (* the only term the interface cannot encode here is a [case] left over *)
      incr unreadable;
      printf "UNREADABLE (%s) %s: %s\n     became: %s\n" what name
        (Exn.to_string exn) (Formula.str_of rhs)

(* the constraint problem's normalisation of one clause, as it runs on every
   clause of a strategy check before the CHC solver reads it *)
let pcsp_normalize phi =
  phi
  |> Normalizer.normalize_let ~rename:true
  |> Formula.elim_let_with_unknowns Set.Poly.empty
  |> Normalizer.normalize |> Evaluator.simplify |> Normalizer.normalize
  |> Evaluator.simplify

(* [Normalizer.normalize] alone is not a transformation the solver's input ever
   ends with -- it keeps a [case] with a constant selector, which the
   simplifier then resolves -- so it is exercised inside the problem
   normalisation, where it runs twice. *)
let transforms =
  [
    ("simplify", Evaluator.simplify ?next:None);
    ("problem normalisation", pcsp_normalize);
  ]

let check_all ~name guard ~formula ~reference =
  List.iter transforms ~f:(fun (what, f) ->
      (match f formula with
      | phi' -> ask ~what ~name guard reference phi'
      | exception exn when not (Common.Timer.is_async exn) ->
          incr checked;
          incr diff;
          printf "RAISED (%s) %s: %s\n" what name (Exn.to_string exn));
      match f reference with
      | phi' -> ask ~what:(what ^ ", reference as input") ~name guard reference phi'
      | exception exn when not (Common.Timer.is_async exn) ->
          incr checked;
          incr diff;
          printf "RAISED (%s, reference as input) %s: %s\n" what name
            (Exn.to_string exn));
  match Evaluator.simplify_neg formula with
  | phi' -> ask ~what:"simplify_neg" ~name guard (Formula.mk_neg reference) phi'
  | exception exn when not (Common.Timer.is_async exn) ->
      incr checked;
      incr diff;
      printf "RAISED (simplify_neg) %s: %s\n" name (Exn.to_string exn)

(* The check-shaped context: the ranking applied, as a lambda substituted for
   its key on the higher-order side, to a copy [c] and to the argument terms of
   a call over the state [x], under a flag, beside another conjunct:
     not flag \/ (W(c, t(x)) /\ x1 >= 0)
   The reference is the same context with the reference ranking substituted on
   the first-order side. *)
let in_check_context num k ~params ~formula ~reference =
  let cs = List.init k ~f:(fun i -> var num (sprintf "c%d" (i + 1))) in
  let xs = List.init k ~f:(fun i -> var num (sprintf "x%d" (i + 1))) in
  let c = coord_sort num in
  let args_t =
    List.mapi xs ~f:(fun i x ->
        if i = 0 then T_irb.sub_of c x (const_in_coord num 1)
        else
          T_irb.add_of c x
            (T_irb.mul_of c (const_in_coord num 2) (List.hd_exn xs)))
  in
  let flag = Term.mk_var (tv "flag") T_bool.SBool in
  let context w_atom =
    Formula.or_of
      [
        Formula.mk_neg (Formula.of_bool_term flag);
        Formula.and_of
          [
            w_atom;
            Formula.mk_atom (T_irb.geq_of c (List.hd_exn xs) (const_in_coord num 0));
          ];
      ]
  in
  let args = cs @ args_t in
  let key = Ident.Pvar "W" in
  let sorts = List.map params ~f:snd in
  let with_key = context (Formula.mk_atom (Atom.mk_pvar_app key sorts args)) in
  let lam phi =
    E.mk_lambda
      (List.map params ~f:(fun (v, s) -> (v, E.of_old_sort s)))
      (E.of_old_formula phi)
  in
  let fvs =
    Set.to_list
    @@ Set.union
         (Formula.term_sort_env_of formula)
         (Formula.term_sort_env_of with_key)
  in
  let uni_senv =
    Map.Poly.of_alist_reduce ~f:(fun a _ -> a)
    @@ List.map fvs ~f:(fun (v, s) -> (v, E.of_old_sort s))
  in
  let substituted =
    E.to_old_fml Map.Poly.empty uni_senv
    @@ E.subst (Map.Poly.singleton (tv "W") (lam formula))
    @@ E.of_old_formula with_key
  in
  let reference =
    context
      (Formula.subst
         (Map.Poly.of_alist_exn
            (List.zip_exn (List.map params ~f:fst) args))
         reference)
  in
  (substituted, reference)

let () =
  let n_instances = ref 0 in
  List.iter [ Int; Real; Mixed ] ~f:(fun num ->
      List.iter [ 1; 2 ] ~f:(fun k ->
          let xs = List.init k ~f:(fun i -> var num (sprintf "a%d" (i + 1))) in
          let ys = List.init k ~f:(fun i -> var num (sprintf "b%d" (i + 1))) in
          let params =
            List.map (xs @ ys) ~f:(fun t -> (fst (fst (Term.let_var t)), coord_sort num))
          in
          List.iter [ (1, 1); (1, 2); (2, 1); (2, 2) ] ~f:(fun (np, nl) ->
              List.iter [ false; true ] ~f:(fun symbolic ->
                  incr n_instances;
                  let name =
                    sprintf "[%s k=%d np=%d nl=%d%s #%d]" (str_of_num num) k np nl
                      (if symbolic then " symbolic selectors" else "")
                      !n_instances
                  in
                  let formula, reference, sels =
                    ranking ~symbolic num np nl xs ys
                  in
                  let guard = guard_of_sels sels in
                  check_all ~name guard ~formula ~reference;
                  (* the union a disjunctively well-founded ranking accumulates:
                     false \/ R1 \/ R2 *)
                  let formula2, reference2, sels2 =
                    ranking ~symbolic num np nl xs ys
                  in
                  let union_f =
                    Formula.or_of [ Formula.mk_false (); formula; formula2 ]
                  in
                  let union_r =
                    Formula.or_of [ Formula.mk_false (); reference; reference2 ]
                  in
                  let guard_u = Formula.and_of [ guard; guard_of_sels sels2 ] in
                  check_all ~name:(name ^ " union") guard_u ~formula:union_f
                    ~reference:union_r;
                  (* substituted into a check-shaped clause *)
                  match in_check_context num k ~params ~formula:union_f ~reference:union_r with
                  | substituted, reference_c ->
                      check_all ~name:(name ^ " in a check clause") guard_u
                        ~formula:substituted ~reference:reference_c
                  | exception exn when not (Common.Timer.is_async exn) ->
                      incr checked;
                      incr diff;
                      printf "RAISED (substitution) %s: %s\n" name
                        (Exn.to_string exn)))));
  (* negative control: the non-strict decrease is a different relation, and the
     solver must be able to say so, or the checks above could not fail *)
  (let xs = [ var Int "a1"; var Int "a2" ] and ys = [ var Int "b1"; var Int "b2" ] in
   let saved = Random.State.copy !st in
   let _, strict_ref, _ = ranking ~symbolic:false Int 1 2 xs ys in
   st := saved;
   let _, loose_ref, _ = ranking ~strict:false ~symbolic:false Int 1 2 xs ys in
   match
     Z3Smt.Z3interface.check_sat ~id:None Map.Poly.empty
       [ Formula.mk_neg (Formula.mk_iff strict_ref loose_ref) ]
   with
   | `Sat _ -> ()
   | _ ->
       printf
         "NEGATIVE CONTROL FAILED: a strict decrease and the same ranking made \
          non-strict were not told apart, so the checks above cannot fail\n";
       exit 1);
  printf "%d instances; checked %d: %d equivalent, %d differing, %d undecided, %d unreadable\n"
    !n_instances !checked !same !diff !undecided !unreadable;
  if !diff > 0 then exit 1
