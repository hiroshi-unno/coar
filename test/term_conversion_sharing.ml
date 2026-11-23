(* Do the sharing-preserving conversions
 * ([preprocessor.sharing.formulas = Term_conversions]) give what the plain ones
 * give, and do they keep the sharing?
 *
 * Inputs: random sets of clauses made the way the elimination's clausal form
 * makes them -- [Formula.cnf_of] of disjunctions of conjunctions whose pure
 * conjuncts are large, physically shared subformulas -- each clause written
 * back as one disjunction, plus random formulas with negations, implications,
 * quantifiers and lets.
 *
 * Part 1 (first-order to higher-order): each formula converted by
 * [ExtTerm.of_old] outside any scope and inside one scope of
 * [with_shared_term_conversion] must be equal under [Stdlib.compare]; the
 * whole set must take no more heap words in the scope, and fewer on the
 * shared sets (counted).
 *
 * Part 2 (higher-order to first-order): the images converted back by
 * [to_old_fml] with a universal environment of their own per formula (the
 * restriction to the formula's variables, rebuilt per formula as the passes
 * do) must be equal in and out of a scope; a second pass gives every other
 * formula an environment in which one variable has another sort, so that a
 * reuse that ignored the environment would give a wrong sort (the test checks
 * that the two environments give different images out of scope, i.e. that
 * the case is live).
 *
 * Part 3 (normal forms): [nnf_of] and [cnf_of] of every image, in and out of
 * one scope of [with_shared_nnf_cnf], must be equal.
 *
 * Part 4: [PCSP.Problem.elim_triv_fn_predicate] and an identity
 * [map_raw_old_exn] on random problems with a functional unknown, switch off
 * and on: the printed formulas must be the same strings.
 *
 *   dune build test/term_conversion_sharing.exe && ./_build/default/test/term_conversion_sharing.exe *)

open Core
open Ast
open Ast.LogicOld

let int_s = T_int.SInt
let real_s = T_real.SReal
let v n = Term.mk_var (Ident.Tvar n) int_s
let num i = T_int.mk_int (Z.of_int i)
let vars = [| "x"; "y"; "z"; "w" |]
let pick a = a.(Random.int (Array.length a))

let exi_old =
  Map.Poly.of_alist_exn
    [
      (Ident.Tvar "P", Sort.mk_arrow int_s T_bool.SBool);
      (Ident.Tvar "Q", Sort.mk_arrow int_s T_bool.SBool);
      ( Ident.Tvar "F",
        Sort.mk_arrow int_s (Sort.mk_arrow int_s T_bool.SBool) );
    ]

let exi_new = Logic.of_old_sort_env_map exi_old

let papp p args =
  Formula.mk_atom
    (Atom.mk_pvar_app (Ident.Pvar p) (List.map args ~f:(fun _ -> int_s)) args)

let unknown_lit () =
  let a =
    match Random.int 3 with
    | 0 -> papp "P" [ v (pick vars) ]
    | 1 -> papp "Q" [ v (pick vars) ]
    | _ -> papp "F" [ v (pick vars); v (pick vars) ]
  in
  if Random.bool () then a else Formula.mk_neg a

let big_conj i =
  Formula.and_of
    (List.init 12 ~f:(fun j ->
         Formula.leq (T_int.mk_add (v vars.(j mod 4)) (num j)) (num (i + j))))

let rec pure depth =
  match Random.int (if depth > 2 then 4 else 8) with
  | 0 -> Formula.geq (v (pick vars)) (num (Random.int 4))
  | 1 -> Formula.mk_neg (Formula.eq (v (pick vars)) (num (Random.int 4)))
  | 2 -> big_conj (Random.int 4)
  | 3 -> Formula.leq (v (pick vars)) (v (pick vars))
  | 4 -> Formula.mk_or (pure (depth + 1)) (pure (depth + 1))
  | 5 ->
      Formula.forall
        [ (Ident.Tvar "b", int_s) ]
        (Formula.mk_imply (Formula.leq (v "b") (v (pick vars))) (pure (depth + 1)))
  | 6 -> Formula.mk_neg (Formula.mk_and (pure (depth + 1)) (pure (depth + 1)))
  | _ -> Formula.mk_and (pure (depth + 1)) (pure (depth + 1))

(* a disjunction of conjunctions, each a few shared pure conjuncts and one or
   two unknown literals, put in clausal form: the clauses share the pure
   conjuncts physically *)
let product_clauses () =
  let shared = Array.init 4 ~f:(fun _ -> pure 0) in
  let conj () =
    Formula.and_of
      (List.init (1 + Random.int 3) ~f:(fun _ -> shared.(Random.int 4))
      @ List.init (1 + Random.int 2) ~f:(fun _ -> unknown_lit ()))
  in
  let phi = Formula.or_of (List.init (2 + Random.int 3) ~f:(fun _ -> conj ())) in
  Formula.cnf_of exi_old (Formula.nnf_of phi)
  |> Set.to_list
  |> List.map ~f:(fun (ps, ns, pure) ->
      Formula.or_of
        ((pure :: List.map (Set.to_list ps) ~f:Formula.mk_atom)
        @ List.map (Set.to_list ns) ~f:(fun a -> Formula.mk_neg (Formula.mk_atom a))))

let random_formula () =
  match Random.int 4 with
  | 0 -> Formula.mk_imply (pure 0) (unknown_lit ())
  | 1 -> Formula.mk_or (pure 0) (Formula.mk_and (unknown_lit ()) (pure 1))
  | 2 ->
      Formula.mk_let_formula (Ident.Tvar "l") int_s (num 3)
        (Formula.mk_or (Formula.leq (v "l") (v "x")) (unknown_lit ()))
  | _ -> Formula.mk_neg (Formula.mk_and (pure 0) (unknown_lit ()))

let senv_of phi =
  Map.Poly.of_alist_exn
    (List.filter_map (Array.to_list vars) ~f:(fun x ->
         if Set.mem (Formula.tvs_of phi) (Ident.Tvar x) then
           Some (Ident.Tvar x, int_s)
         else None))

let reset_counters () =
  List.iter
    Ident.
      [
        tvar_count;
        dontcare_count;
        dummy_tvar_count;
        svar_count;
        evar_count;
        rvar_count;
        pvar_count;
        parameter_cout;
        head_arg_count;
      ]
    ~f:(fun c -> Atomic.set c 0)

let in_scope f =
  Atomic.set Logic.ExtTerm.share_term_conversion true;
  Exn.protect
    ~f:(fun () -> Logic.ExtTerm.with_shared_term_conversion f)
    ~finally:(fun () -> Atomic.set Logic.ExtTerm.share_term_conversion false)

let same a b = Stdlib.compare a b = 0
let failures = ref 0

let fail fmt =
  incr failures;
  printf fmt

let words x = Obj.reachable_words (Obj.repr x)

let part1_2_3 () =
  let total = 600 in
  let n_formulas = ref 0 and smaller = ref 0 and live_env = ref 0 in
  for i = 1 to total do
    let phis =
      if i % 2 = 0 then product_clauses ()
      else List.init 6 ~f:(fun _ -> random_formula ())
    in
    n_formulas := !n_formulas + List.length phis;
    let inputs = List.map phis ~f:(fun phi -> (senv_of phi, phi)) in
    (* part 1 *)
    let plain = List.map inputs ~f:Logic.ExtTerm.of_old in
    let shared = in_scope (fun () -> List.map inputs ~f:Logic.ExtTerm.of_old) in
    List.iter2_exn plain shared ~f:(fun a b ->
        if not (same a b) then fail "part 1: of_old differs (set %d)\n" i);
    if words shared > words plain then
      fail "part 1: more words in the scope (set %d: %d > %d)\n" i
        (words shared) (words plain);
    if words shared < words plain then incr smaller;
    (* part 2: each formula its own environment (rebuilt, so physically
       distinct), and every other one with x at another sort *)
    let envs alt =
      List.mapi shared ~f:(fun j (uni, _) ->
          let uni = Map.Poly.map uni ~f:Fn.id in
          if alt && j % 2 = 1 && Map.Poly.mem uni (Ident.Tvar "x") then
            Map.Poly.set uni ~key:(Ident.Tvar "x")
              ~data:(Logic.ExtTerm.of_old_sort real_s)
          else uni)
    in
    List.iter [ false; true ] ~f:(fun alt ->
        let unis = envs alt in
        let back_plain =
          List.map2_exn unis shared ~f:(fun uni (_, t) ->
              Logic.ExtTerm.to_old_fml exi_new uni t)
        in
        let back_shared =
          in_scope (fun () ->
              List.map2_exn unis shared ~f:(fun uni (_, t) ->
                  Logic.ExtTerm.to_old_fml exi_new uni t))
        in
        List.iter2_exn back_plain back_shared ~f:(fun a b ->
            if not (same a b) then
              fail "part 2: to_old differs (set %d, alt %b)\n" i alt);
        if alt then
          List.iteri shared ~f:(fun j (uni, t) ->
              if j % 2 = 1 && Map.Poly.mem uni (Ident.Tvar "x") then
                let a = Logic.ExtTerm.to_old_fml exi_new uni t in
                let b =
                  Logic.ExtTerm.to_old_fml exi_new (List.nth_exn unis j) t
                in
                if not (same a b) then incr live_env));
    (* part 3 *)
    let nnf_plain = List.map shared ~f:(fun (_, t) -> Logic.ExtTerm.nnf_of t) in
    let nnf_shared =
      Logic.ExtTerm.with_shared_nnf_cnf (fun () ->
          List.map shared ~f:(fun (_, t) -> Logic.ExtTerm.nnf_of t))
    in
    List.iter2_exn nnf_plain nnf_shared ~f:(fun a b ->
        if not (same a b) then fail "part 3: nnf_of differs (set %d)\n" i);
    reset_counters ();
    let cnf_plain =
      List.map2_exn shared nnf_plain ~f:(fun (uni, _) t ->
          Logic.ExtTerm.cnf_of exi_new uni t)
    in
    reset_counters ();
    let cnf_shared =
      Logic.ExtTerm.with_shared_nnf_cnf (fun () ->
          List.map2_exn shared nnf_plain ~f:(fun (uni, _) t ->
              Logic.ExtTerm.cnf_of exi_new uni t))
    in
    List.iter2_exn cnf_plain cnf_shared ~f:(fun a b ->
        if not (same a b) then (
          fail "part 3: cnf_of differs (set %d)\n" i;
          if Option.is_some (Sys.getenv "TCS_DEBUG") then
            let pr s =
              String.concat ~sep:" ;; "
                (List.map (Set.to_list s) ~f:(fun (ps, ns, phi) ->
                     sprintf "%d %d %s" (Set.length ps) (Set.length ns)
                       (Logic.ExtTerm.str_of phi)))
            in
            printf "  plain:  %s\n  shared: %s\n  eq-as-lists %b\n" (pr a) (pr b)
              (List.equal (fun x y -> Stdlib.compare x y = 0) (Set.to_list a) (Set.to_list b))))
  done;
  printf
    "parts 1-3: %d sets, %d formulas; fewer heap words in the scope on %d \
     sets; an environment with another sort changed %d images\n"
    total !n_formulas !smaller !live_env;
  if !smaller < total / 4 then fail "part 1: the scope shared too rarely\n";
  if !live_env = 0 then fail "part 2: the other-sort case never arose\n"

let part4 () =
  let total = 300 in
  let kind_map = Map.Poly.of_alist_exn [ (Ident.Tvar "F", Kind.FN) ] in
  for i = 1 to total do
    let phis =
      if i % 2 = 0 then product_clauses ()
      else List.init 5 ~f:(fun _ -> random_formula ())
    in
    let make () =
      PCSP.Problem.of_old_formulas
        ~params:(PCSP.Params.make ~kind_map exi_new)
        (Set.Poly.of_list (List.map phis ~f:(fun phi -> (senv_of phi, phi))))
    in
    let run () =
      reset_counters ();
      let p = make () in
      let p1 = PCSP.Problem.elim_triv_fn_predicate p in
      let p2 = PCSP.Problem.map_raw_old_exn p ~f:Fn.id in
      List.map [ p1; p2 ] ~f:(fun p ->
          List.map (Set.to_list (PCSP.Problem.old_formulas_of p))
            ~f:Formula.str_of)
    in
    let off = run () in
    Atomic.set Logic.ExtTerm.share_term_conversion true;
    let on = Exn.protect ~f:run ~finally:(fun () ->
        Atomic.set Logic.ExtTerm.share_term_conversion false) in
    if not (List.equal (List.equal String.equal) off on) then
      fail "part 4: problem %d differs\n" i
  done;
  printf "part 4: %d problems\n" total

let () =
  Random.init 20261008;
  part1_2_3 ();
  part4 ();
  if !failures = 0 then printf "OK\n"
  else (
    printf "FAILED (%d)\n" !failures;
    exit 1)
