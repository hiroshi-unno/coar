(* Is the alpha-canonical key the disjunct dedup uses
 * ([PCSP.Problem.alpha_canonical_key], built on [Formula.aconv_tvar_norm])
 * exact, and does it see through the names of let binders?
 *
 * Random formulas over free integer variables with quantifiers (one or two
 * binders), formula-level and term-level lets, embedded formulas
 * ([T_bool.Formula]) and binder names reused so that binders shadow each
 * other and free variables.
 *  - an alpha-variant (every binder renamed, at random to a fresh name or kept)
 *    must get the same key;
 *  - for pairs of a formula and a mutation of one of its variants (one variable
 *    occurrence replaced by another name, possibly a bound one) and for pairs of
 *    small unrelated formulas, the keys must be equal exactly when an
 *    independent alpha-equivalence test (bound names compared by binding
 *    depth) says the formulas are alpha-equivalent;
 *  - [aconv_tvar_norm]'s result must be equivalent to its input, asked of Z3
 *    on a sample after the lets of both are substituted away;
 *  - a free variable spelled like the key's counter names must not let two
 *    different formulas share a key;
 *  - two mutants must be caught: a key that keeps let binders' names (the
 *    behaviour before let binders were renamed) on the variant check, and one
 *    that renames every let binder to one name (inexact) on the pair check.
 *
 *   dune build test/alpha_key_let.exe && ./_build/default/test/alpha_key_let.exe *)

open Core
open Ast
open Ast.LogicOld

let failures = ref 0
let checks = ref 0

let check name b =
  incr checks;
  if not b then (
    incr failures;
    printf "FAIL %s\n%!" name)

let key = PCSP.Problem.alpha_canonical_key

(* independent alpha-equivalence: bound variables compared by the depth of
   their binder, free ones by name *)
let rec aeq_f d e1 e2 f g =
  match (f, g) with
  | Formula.Atom (a, _), Formula.Atom (b, _) -> aeq_a d e1 e2 a b
  | Formula.UnaryOp (o1, p, _), Formula.UnaryOp (o2, q, _) ->
      Stdlib.( = ) o1 o2 && aeq_f d e1 e2 p q
  | Formula.BinaryOp (o1, p1, p2, _), Formula.BinaryOp (o2, q1, q2, _) ->
      Stdlib.( = ) o1 o2 && aeq_f d e1 e2 p1 q1 && aeq_f d e1 e2 p2 q2
  | Formula.Bind (b1, s1, p, _), Formula.Bind (b2, s2, q, _) ->
      Stdlib.( = ) b1 b2
      && List.length s1 = List.length s2
      && List.for_all2_exn s1 s2 ~f:(fun (_, a) (_, b) -> Stdlib.( = ) a b)
      &&
      let d', e1', e2' =
        List.fold2_exn s1 s2 ~init:(d, e1, e2) ~f:(fun (d, e1, e2) (x, _) (y, _) ->
            (d + 1, Map.Poly.set e1 ~key:x ~data:d, Map.Poly.set e2 ~key:y ~data:d))
      in
      aeq_f d' e1' e2' p q
  | Formula.LetFormula (x, s1, d1, b1, _), Formula.LetFormula (y, s2, d2, b2, _) ->
      Stdlib.( = ) s1 s2
      && aeq_t d e1 e2 d1 d2
      && aeq_f (d + 1)
           (Map.Poly.set e1 ~key:x ~data:d)
           (Map.Poly.set e2 ~key:y ~data:d)
           b1 b2
  | _ -> false

and aeq_a d e1 e2 a b =
  match (a, b) with
  | Atom.True _, Atom.True _ | Atom.False _, Atom.False _ -> true
  | Atom.App (p, ts, _), Atom.App (q, us, _) ->
      Stdlib.( = ) p q
      && List.length ts = List.length us
      && List.for_all2_exn ts us ~f:(aeq_t d e1 e2)
  | _ -> false

and aeq_t d e1 e2 t u =
  match (t, u) with
  | Term.Var (x, s1, _), Term.Var (y, s2, _) -> (
      Stdlib.( = ) s1 s2
      &&
      match (Map.Poly.find e1 x, Map.Poly.find e2 y) with
      | Some i, Some j -> i = j
      | None, None -> Ident.tvar_equal x y
      | _ -> false)
  | ( Term.FunApp (T_bool.Formula p, ts, _),
      Term.FunApp (T_bool.Formula q, us, _) ) ->
      aeq_f d e1 e2 p q
      && List.length ts = List.length us
      && List.for_all2_exn ts us ~f:(aeq_t d e1 e2)
  | Term.FunApp (s1, ts, _), Term.FunApp (s2, us, _) ->
      Stdlib.( = ) s1 s2
      && List.length ts = List.length us
      && List.for_all2_exn ts us ~f:(aeq_t d e1 e2)
  | Term.LetTerm (x, s1, d1, b1, _), Term.LetTerm (y, s2, d2, b2, _) ->
      Stdlib.( = ) s1 s2
      && aeq_t d e1 e2 d1 d2
      && aeq_t (d + 1)
           (Map.Poly.set e1 ~key:x ~data:d)
           (Map.Poly.set e2 ~key:y ~data:d)
           b1 b2
  | _ -> false

let aeq f g = aeq_f 0 Map.Poly.empty Map.Poly.empty f g

(* random formulas *)

let free_names = [| "x0"; "x1"; "x2" |]
let bound_names = [| "a"; "b"; "x0"; "x1" |]
let pick a = a.(Random.int (Array.length a))
let ivar n = Term.mk_var (Ident.Tvar n) T_int.SInt

let rec rand_term depth scope =
  let names = Array.append free_names (Array.of_list scope) in
  match if depth <= 0 then Random.int 2 else Random.int 5 with
  | 0 -> ivar (pick names)
  | 1 -> T_int.mk_int (Z.of_int (Random.int 5 - 2))
  | 2 | 3 ->
      T_int.mk_add (rand_term (depth - 1) scope) (rand_term (depth - 1) scope)
  | _ ->
      let n = pick bound_names in
      Term.mk_let_term (Ident.Tvar n) T_int.SInt
        (rand_term (depth - 1) scope)
        (rand_term (depth - 1) (n :: scope))

let rec rand_fml depth scope =
  let atom () =
    let t1 = rand_term 1 scope and t2 = rand_term 1 scope in
    if Random.bool () then Formula.leq t1 t2 else Formula.eq t1 t2
  in
  if depth <= 0 then atom ()
  else
    match Random.int 9 with
    | 0 -> atom ()
    | 1 -> Formula.mk_neg (rand_fml (depth - 1) scope)
    | 2 ->
        Formula.mk_and (rand_fml (depth - 1) scope) (rand_fml (depth - 1) scope)
    | 3 ->
        Formula.mk_or (rand_fml (depth - 1) scope) (rand_fml (depth - 1) scope)
    | 4 | 5 ->
        let ns =
          if Random.int 3 = 0 then [ pick bound_names; pick bound_names ]
          else [ pick bound_names ]
        in
        let ns = List.dedup_and_sort ns ~compare:String.compare in
        let senv = List.map ns ~f:(fun n -> (Ident.Tvar n, T_int.SInt)) in
        let body = rand_fml (depth - 1) (ns @ scope) in
        if Random.bool () then Formula.forall senv body
        else Formula.exists senv body
    | 6 | 7 ->
        let n = pick bound_names in
        Formula.mk_let_formula (Ident.Tvar n) T_int.SInt
          (rand_term 1 scope)
          (rand_fml (depth - 1) (n :: scope))
    | _ ->
        (* an embedded formula, compared with true *)
        Formula.eq
          (T_bool.of_formula (rand_fml (depth - 1) scope))
          (T_bool.mk_true ())

(* an alpha-variant: every binder renamed to a fresh name or kept *)
let fresh_cnt = ref 0

let fresh_or_keep x =
  if Random.int 4 = 0 then x
  else (
    incr fresh_cnt;
    Ident.Tvar (sprintf "r%d" !fresh_cnt))

let rec var_f env = function
  | Formula.Atom (a, _) -> Formula.mk_atom (var_a env a)
  | Formula.UnaryOp (o, p, _) -> Formula.mk_unop o (var_f env p)
  | Formula.BinaryOp (o, p, q, _) -> Formula.mk_binop o (var_f env p) (var_f env q)
  | Formula.Bind (b, senv, p, _) ->
      let senv' = List.map senv ~f:(fun (x, s) -> (fresh_or_keep x, s)) in
      let env =
        List.fold2_exn senv senv' ~init:env ~f:(fun env (x, _) (y, _) ->
            Map.Poly.set env ~key:x ~data:y)
      in
      Formula.mk_bind b senv' (var_f env p)
  | Formula.LetFormula (x, s, d, b, _) ->
      let d = var_t env d in
      let y = fresh_or_keep x in
      Formula.mk_let_formula y s d (var_f (Map.Poly.set env ~key:x ~data:y) b)
  | phi -> phi

and var_a env = function
  | Atom.App (p, ts, _) -> Atom.mk_app p (List.map ts ~f:(var_t env))
  | a -> a

and var_t env = function
  | Term.Var (x, s, _) ->
      Term.mk_var (Option.value ~default:x (Map.Poly.find env x)) s
  | Term.FunApp (T_bool.Formula p, ts, _) ->
      Term.mk_fsym_app (T_bool.Formula (var_f env p)) (List.map ts ~f:(var_t env))
  | Term.FunApp (s, ts, _) -> Term.mk_fsym_app s (List.map ts ~f:(var_t env))
  | Term.LetTerm (x, s, d, b, _) ->
      let d = var_t env d in
      let y = fresh_or_keep x in
      Term.mk_let_term y s d (var_t (Map.Poly.set env ~key:x ~data:y) b)

(* a mutation: the [k]-th variable occurrence replaced by [n] *)
let rec mut_f k n = function
  | Formula.Atom (a, _) -> Formula.mk_atom (mut_a k n a)
  | Formula.UnaryOp (o, p, _) -> Formula.mk_unop o (mut_f k n p)
  | Formula.BinaryOp (o, p, q, _) ->
      let p = mut_f k n p in
      Formula.mk_binop o p (mut_f k n q)
  | Formula.Bind (b, senv, p, _) -> Formula.mk_bind b senv (mut_f k n p)
  | Formula.LetFormula (x, s, d, b, _) ->
      let d = mut_t k n d in
      Formula.mk_let_formula x s d (mut_f k n b)
  | phi -> phi

and mut_a k n = function
  | Atom.App (p, ts, _) -> Atom.mk_app p (List.map ts ~f:(mut_t k n))
  | a -> a

and mut_t k n = function
  | Term.Var (x, s, _) ->
      decr k;
      Term.mk_var (if !k = -1 then Ident.Tvar n else x) s
  | Term.FunApp (T_bool.Formula p, ts, _) ->
      let p = mut_f k n p in
      Term.mk_fsym_app (T_bool.Formula p) (List.map ts ~f:(mut_t k n))
  | Term.FunApp (s, ts, _) -> Term.mk_fsym_app s (List.map ts ~f:(mut_t k n))
  | Term.LetTerm (x, s, d, b, _) ->
      let d = mut_t k n d in
      Term.mk_let_term x s d (mut_t k n b)

let mutate phi =
  let n =
    pick (Array.append free_names (Array.append bound_names [| "r1"; "r2" |]))
  in
  mut_f (ref (Random.int 12)) n phi

(* mutants of the key *)

(* the names of the let binders in pre-order *)
let rec lets_f = function
  | Formula.Atom (a, _) -> lets_a a
  | Formula.UnaryOp (_, p, _) | Formula.Bind (_, _, p, _) -> lets_f p
  | Formula.BinaryOp (_, p, q, _) -> lets_f p @ lets_f q
  | Formula.LetFormula (x, _, d, b, _) ->
      (Ident.name_of_tvar x :: lets_t d) @ lets_f b
  | _ -> []

and lets_a = function
  | Atom.App (_, ts, _) -> List.concat_map ts ~f:lets_t
  | _ -> []

and lets_t = function
  | Term.FunApp (T_bool.Formula p, ts, _) -> lets_f p @ List.concat_map ts ~f:lets_t
  | Term.FunApp (_, ts, _) -> List.concat_map ts ~f:lets_t
  | Term.LetTerm (x, _, d, b, _) -> (Ident.name_of_tvar x :: lets_t d) @ lets_t b
  | _ -> []

(* keeps the let binders' names, as the key did before let binders were
   renamed *)
let mutant_keep_lets phi = key phi ^ "|" ^ String.concat ~sep:"," (lets_f phi)

(* every let binder renamed to one name, without regard to scope *)
let one = Ident.Tvar "w"

let rec erase_f = function
  | Formula.Atom (a, _) -> Formula.mk_atom (erase_a a)
  | Formula.UnaryOp (o, p, _) -> Formula.mk_unop o (erase_f p)
  | Formula.BinaryOp (o, p, q, _) -> Formula.mk_binop o (erase_f p) (erase_f q)
  | Formula.Bind (b, senv, p, _) -> Formula.mk_bind b senv (erase_f p)
  | Formula.LetFormula (x, s, d, b, _) ->
      Formula.mk_let_formula one s (erase_t d)
        (erase_f (Formula.rename (Map.Poly.singleton x one) b))
  | phi -> phi

and erase_a = function
  | Atom.App (p, ts, _) -> Atom.mk_app p (List.map ts ~f:erase_t)
  | a -> a

and erase_t = function
  | Term.FunApp (T_bool.Formula p, ts, _) ->
      Term.mk_fsym_app (T_bool.Formula (erase_f p)) (List.map ts ~f:erase_t)
  | Term.FunApp (s, ts, _) -> Term.mk_fsym_app s (List.map ts ~f:erase_t)
  | Term.LetTerm (x, s, d, b, _) ->
      Term.mk_let_term one s (erase_t d)
        (erase_t (Term.rename (Map.Poly.singleton x one) b))
  | t -> t

let mutant_erase_lets phi = key (erase_f phi)

(* asked with the lets substituted away ([Formula.elim_let], capture-avoiding),
   since the solver interface's own let elimination expects distinct binder
   names and no let under an equivalence *)
let equivalent phi phi' =
  let phi = Formula.elim_let phi and phi' = Formula.elim_let phi' in
  let query = Formula.mk_neg (Formula.mk_iff phi phi') in
  match
    Z3Smt.Z3interface.check_sat ~timeout:(Some 20000) ~id:None Map.Poly.empty
      [ query ]
  with
  | `Unsat -> `Yes
  | `Sat _ -> `No
  | _ -> `Unknown

let norm phi =
  let c = ref 0 in
  Formula.aconv_tvar_norm
    (fun () ->
      incr c;
      Ident.Tvar (sprintf "#n%d" !c))
    phi

let () =
  Random.init 20261010;
  let n_variants = 3000 and n_pairs = 3000 and n_small = 3000 and n_z3 = 150 in
  let with_lets = ref 0 and mut_keep_caught = ref 0 in
  for i = 1 to n_variants do
    let phi = rand_fml 4 [] in
    let psi = var_f Map.Poly.empty phi in
    if not (List.is_empty (lets_f phi)) then incr with_lets;
    check (sprintf "variant %d: independent test" i) (aeq phi psi);
    let ok = String.equal (key phi) (key psi) in
    check
      (sprintf "variant %d: keys differ\n  %s\n  %s" i (Formula.str_of phi)
         (Formula.str_of psi))
      ok;
    if not (String.equal (mutant_keep_lets phi) (mutant_keep_lets psi)) then
      incr mut_keep_caught
  done;
  let pair_eq = ref 0 and pair_ne = ref 0 and mut_erase_caught = ref 0 in
  let judge name phi psi =
    let a = aeq phi psi and k = String.equal (key phi) (key psi) in
    if a then incr pair_eq else incr pair_ne;
    check
      (sprintf "%s: alpha-equivalent %b, keys equal %b\n  %s\n  %s" name a k
         (Formula.str_of phi) (Formula.str_of psi))
      (Bool.equal a k);
    if (not a) && String.equal (mutant_erase_lets phi) (mutant_erase_lets psi)
    then incr mut_erase_caught
  in
  for i = 1 to n_pairs do
    let phi = rand_fml 4 [] in
    judge (sprintf "mutated pair %d" i) phi (mutate (var_f Map.Poly.empty phi))
  done;
  for i = 1 to n_small do
    judge (sprintf "small pair %d" i) (rand_fml 2 []) (rand_fml 2 [])
  done;
  (* the hand pair: a let binder name is the only difference *)
  let lw n =
    Formula.mk_let_formula (Ident.Tvar n) T_int.SInt (ivar "x0")
      (Formula.leq (ivar n) (ivar "x1"))
  in
  check "hand: let binder only" (String.equal (key (lw "a")) (key (lw "b")));
  check "hand: mutant keeping let names tells them apart"
    (not (String.equal (mutant_keep_lets (lw "a")) (mutant_keep_lets (lw "b"))));
  (* a free variable spelled like a counter name *)
  let ex1 =
    Formula.exists [ (Ident.Tvar "y", T_int.SInt) ] (Formula.eq (ivar "y") (ivar "#dk1"))
  in
  let ex2 =
    Formula.exists [ (Ident.Tvar "y", T_int.SInt) ] (Formula.eq (ivar "y") (ivar "y"))
  in
  check "hand: counter-spelled free variable keeps keys apart"
    (not (String.equal (key ex1) (key ex2)));
  (* sequential let: the definition sees the outer binding *)
  let seq n =
    Formula.mk_let_formula (Ident.Tvar "a") T_int.SInt (ivar "x0")
      (Formula.mk_let_formula (Ident.Tvar n) T_int.SInt
         (T_int.mk_add (ivar "a") (T_int.mk_int Z.one))
         (Formula.leq (ivar n) (ivar "a")))
  in
  check "hand: sequential let, variants" (String.equal (key (seq "b")) (key (seq "c")));
  check "hand: sequential let, shadowing name differs"
    (Bool.equal (aeq (seq "a") (seq "b"))
       (String.equal (key (seq "a")) (key (seq "b"))));
  let z_yes = ref 0 and z_unknown = ref 0 in
  for i = 1 to n_z3 do
    let phi = rand_fml 3 [] in
    match equivalent phi (norm phi) with
    | `Yes -> incr z_yes
    | `Unknown -> incr z_unknown
    | `No ->
        check
          (sprintf "z3 %d: normalised form not equivalent\n  %s\n  %s" i
             (Formula.str_of phi) (Formula.str_of (norm phi)))
          false
  done;
  check "mutant keeping let names caught" (!mut_keep_caught > 0);
  check "mutant erasing let names caught" (!mut_erase_caught > 0);
  printf
    "variants %d (%d with lets), mutant keeping let names caught on %d\n\
     pairs %d alpha-equivalent, %d not; mutant erasing let names caught on %d\n\
     z3: %d equivalent, %d unknown of %d\n"
    n_variants !with_lets !mut_keep_caught !pair_eq !pair_ne !mut_erase_caught
    !z_yes !z_unknown n_z3;
  printf "%d checks, %d failures\n" !checks !failures;
  if !failures > 0 then exit 1
