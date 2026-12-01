(** Finite quorum-system instances of a counterexample question.

    A clause over a set of nodes [N : Array Int Bool] and a set of quorums
    [Q : Array (Array Int Bool) Bool], both free (universally quantified in
    the clause, constrained only by premises the clause itself carries, such
    as the pairwise intersection [forall q1 q2 in Q. exists n. n in q1 /\ n
    in q2]), gives a counterexample question whose quantifier alternation
    over sets the solver may not decide at all.  [instances] fixes [N] and
    [Q] to small literal values -- [N = {1..k}] and [Q] the majorities of
    [N] -- and expands every quantifier guarded by membership in a literal
    set into the conjunction or disjunction over the set's members.

    Contract.  Assumes: [neg_phi] is a formula whose free term variables are
    unconstrained outside it (a model is any assignment to them).
    Guarantees: for each [(psi, binds)] returned, every model [M] of [psi]
    extended with [binds] (the literal values of the substituted variables)
    is a model of [neg_phi], under the extensional theory of arrays.  Only
    that direction holds: an unsatisfiable instance says nothing of
    [neg_phi].  Exact steps only: the substitution of ground literals for
    free variables, negation normal form, and the expansion of a guarded
    quantifier, whose equivalence is stated at [expand].  [instances] never
    calls a solver. *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld

let int_set_sort = T_array.SArray (T_int.SInt, T_bool.SBool)

let is_int_set_sort = function
  | T_array.SArray (s1, s2) -> Term.is_int_sort s1 && Term.is_bool_sort s2
  | _ -> false

let is_quorum_sort = function
  | T_array.SArray (s1, s2) -> is_int_set_sort s1 && Term.is_bool_sort s2
  | _ -> false

(* The canonical value of a ground literal of sort [Int] or of a set sort
   whose literal is a store chain over [const false] with Boolean literal
   values: a numeral, or the sorted list of the members' values.  Two such
   literals denote the same value iff their canonical values are equal: for
   numerals by their integers, for sets by extensionality (a set literal with
   default [false] is determined by its members). *)
type value = I of Z.t | S of value list

let rec compare_value v1 v2 =
  match (v1, v2) with
  | I n1, I n2 -> Z.compare n1 n2
  | I _, S _ -> -1
  | S _, I _ -> 1
  | S l1, S l2 -> List.compare compare_value l1 l2

let rec value_of = function
  | Term.FunApp (T_int.Int n, [], _) -> Some (I n)
  | t -> Option.map (members t) ~f:(fun ms -> S (List.map ms ~f:fst))

(* [members l]: the members of a set literal [l], each with its canonical
   value, sorted by value and without duplicates; [None] when [l] is not a
   store chain over [const false] whose indices are ground literals and whose
   stored values are Boolean literals.  The outermost write at an index
   decides it: a write of [false] removes a member written further in. *)
and members t =
  match t with
  | Term.FunApp (T_array.AConst _, [ d ], _) when T_bool.is_false d -> Some []
  | Term.FunApp (T_array.AStore _, [ a; k; v ], _)
    when T_bool.is_true v || T_bool.is_false v -> (
      match (value_of k, members a) with
      | Some kv, Some ms ->
          let ms =
            List.filter ms ~f:(fun (m, _) -> compare_value m kv <> 0)
          in
          Some
            (if T_bool.is_true v then
               List.sort ((kv, k) :: ms) ~compare:(fun (a, _) (b, _) ->
                   compare_value a b)
             else ms)
      | _ -> None)
  | _ -> None

let lit_int_set xs =
  List.fold xs
    ~init:(T_array.mk_const_array T_int.SInt T_bool.SBool (T_bool.mk_false ()))
    ~f:(fun a x ->
      T_array.mk_store T_int.SInt T_bool.SBool a
        (T_int.mk_int (Z.of_int x))
        (T_bool.mk_true ()))

let lit_set_of_sets sets =
  List.fold sets
    ~init:
      (T_array.mk_const_array int_set_sort T_bool.SBool (T_bool.mk_false ()))
    ~f:(fun a s ->
      T_array.mk_store int_set_sort T_bool.SBool a s (T_bool.mk_true ()))

(* the subsets of [1..k] with more than [k / 2] elements *)
let majorities k =
  let nodes = List.init k ~f:(fun i -> i + 1) in
  let rec subsets = function
    | [] -> [ [] ]
    | x :: xs ->
        let r = subsets xs in
        List.map r ~f:(fun s -> x :: s) @ r
  in
  List.filter (subsets nodes) ~f:(fun s -> 2 * List.length s > k)

(* [guard x f]: [Some (l, positive)] when [f] states that [x] is a member of
   the term [l] ([positive]) or that it is not: [select l x] compared with a
   Boolean literal by [=] or [<>], possibly under a negation. *)
let rec guard x = function
  | Formula.UnaryOp (Formula.Not, f, _) ->
      Option.map (guard x f) ~f:(fun (l, p) -> (l, not p))
  | Formula.Atom
      ( Atom.App
          (Predicate.Psym ((T_bool.Eq | T_bool.Neq) as op), [ t1; t2 ], _),
        _ ) -> (
      let sel, b =
        if T_bool.is_true t2 || T_bool.is_false t2 then (t1, t2) else (t2, t1)
      in
      let eq = match op with T_bool.Eq -> true | _ -> false in
      match sel with
      | Term.FunApp (T_array.ASelect _, [ l; Term.Var (y, _, _) ], _)
        when Ident.tvar_equal x y && (T_bool.is_true b || T_bool.is_false b)
        ->
          Some (l, Bool.equal eq (T_bool.is_true b))
      | _ -> None)
  | _ -> None

exception Too_large

(* [expand ~budget phi], for [phi] in negation normal form, is equivalent to
   [phi].  A quantifier [forall x. psi] whose body, read as a disjunction,
   has a disjunct stating [x] NOT a member of a set literal [l] with members
   [m1 .. mr] (see [members]) becomes [psi[x := m1] /\ .. /\ psi[x := mr]];
   dually [exists x. psi] with a conjunct stating [x] a member becomes the
   disjunction.  Exact under the extensional theory of arrays: [select l x]
   is true iff [x] equals some member (the default is [false] and the
   outermost write at an index decides it), so at any other [x] the guard
   disjunct is true (the guard conjunct false), and the members are ground
   terms, so the substitution captures nothing.  A binder of several
   variables is read as nested binders.  Each instance is expanded again, so
   a quantifier guarded by membership in a variable that the instance has
   made a literal is expanded too.  [budget] counts the instances built;
   [Too_large] when it runs out, which declines the whole instance. *)
let rec expand ~budget phi =
  match phi with
  | Formula.Atom _ -> phi
  | Formula.UnaryOp (op, f, _) -> Formula.mk_unop op (expand ~budget f)
  | Formula.BinaryOp (op, f1, f2, _) ->
      Formula.mk_binop op (expand ~budget f1) (expand ~budget f2)
  | Formula.LetFormula (v, s, d, body, _) ->
      Formula.mk_let_formula v s d (expand ~budget body)
  | Formula.Bind (_, [], body, _) -> expand ~budget body
  | Formula.Bind (((Formula.Forall | Formula.Exists) as b), (x, s) :: rest, body, _)
    -> (
      let inner =
        if List.is_empty rest then body else Formula.mk_bind b rest body
      in
      let inner' = expand ~budget inner in
      let is_forall = match b with Formula.Forall -> true | _ -> false in
      let parts =
        if is_forall then Formula.disjuncts_list_of inner'
        else Formula.conjuncts_list_of inner'
      in
      let ms =
        List.find_map parts ~f:(fun p ->
            match guard x p with
            | Some (l, positive) when Bool.equal positive (not is_forall) ->
                members l
            | _ -> None)
      in
      match ms with
      | None -> Formula.mk_bind b [ (x, s) ] inner'
      | Some ms ->
          budget := !budget - List.length ms;
          if !budget < 0 then raise Too_large;
          let insts =
            List.map ms ~f:(fun (_, m) ->
                expand ~budget
                  (Formula.subst (Map.Poly.singleton x m) inner))
          in
          if is_forall then Formula.and_of insts else Formula.or_of insts)
  | _ -> phi

(* The largest number of quantifier instances one instance question may
   build: a bound on its size.  With sizes up to 3 one quantifier has at most
   4 instances (the majorities of three nodes), so only deep nesting of
   guarded quantifiers reaches it. *)
let max_instances = 4096

(* How many node-set variables are tried as [N] for one quorum variable: a
   question over a protocol's state may hold other free sets of nodes (a set
   of voters, say), and each candidate costs one question per size. *)
let max_node_candidates = 2

(* [instances ~sizes neg_phi]: the instance questions of [neg_phi], lazily,
   in the order sizes first, then node candidates, each with the bindings of
   the variables it fixed.  Empty unless [neg_phi] has quantifiers, exactly
   one free variable of sort [Array (Array Int Bool) Bool] and at least one
   of sort [Array Int Bool]; node candidates applied as an index of the
   quorum variable come first.  An instance whose normal form or expansion
   fails, or which exceeds [max_instances], is left out. *)
let instances ~sizes neg_phi =
  if Formula.is_quantifier_free neg_phi then []
  else
    let senv = Set.to_list (Formula.term_sort_env_of neg_phi) in
    match List.filter senv ~f:(fun (_, s) -> is_quorum_sort s) with
    | [ (q, qs) ] -> (
        let sets = List.filter senv ~f:(fun (_, s) -> is_int_set_sort s) in
        let indexed =
          Formula.filtered_terms_of neg_phi ~f:(function
            | Term.FunApp
                (T_array.ASelect _, [ Term.Var (q', _, _); Term.Var _ ], _) ->
                Ident.tvar_equal q q'
            | _ -> false)
        in
        let is_index (n, _) =
          Set.exists indexed ~f:(function
            | Term.FunApp (_, [ _; Term.Var (n', _, _) ], _) ->
                Ident.tvar_equal n n'
            | _ -> false)
        in
        let first, others = List.partition_tf sets ~f:is_index in
        match List.take (first @ others) max_node_candidates with
        | [] -> []
        | cands ->
            List.concat_map sizes ~f:(fun k ->
                List.map cands ~f:(fun (n, ns) ->
                    lazy
                      (let nlit = lit_int_set (List.init k ~f:(fun i -> i + 1)) in
                       let qlit =
                         lit_set_of_sets (List.map (majorities k) ~f:lit_int_set)
                       in
                       let binds = [ ((n, ns), Some nlit); ((q, qs), Some qlit) ] in
                       try
                         let psi =
                           Formula.subst
                             (Map.Poly.of_alist_exn [ (n, nlit); (q, qlit) ])
                             neg_phi
                         in
                         let psi =
                           expand ~budget:(ref max_instances) (Formula.nnf_of psi)
                         in
                         Some (k, psi, binds)
                       with exn_ when not (Common.Timer.is_async exn_) -> None))))
    | _ -> []
