(* The relaxation of a QFL problem over integer-sorted states to one over the
   reals, shared by every solver that reasons over real states (MuVal's bound
   checker, the stochastic Horn clause search).  The contract, including the
   one direction in which it is sound, is the comment below. *)
open Core
open Common.Ext
open Common.Combinator
open Ast.LogicOld

(* Relaxing a QFL problem over integer-sorted states to one over the reals.

   The bound checker builds its certificates (pre- and post-fixpoint
   templates, ranking supermartingales) as polynomials over real-valued
   states, and the constraints it generates quantify over real states.  A
   problem whose functions take integer arguments (a pGCL [nat] variable, an
   SGCL variable that only ever holds integers) is therefore relaxed by
   [relax_to_reals] below: every integer variable
   becomes a real one, and every integer operation its real counterpart.  This is sound in one direction only.

   - A certificate checked for every real state holds in particular for every
     integer state, so it proves the bound for the integer problem PROVIDED
     every operation maps integers to integers exactly as it does over the
     reals: addition, subtraction, negation, multiplication, absolute value, a
     power with a literal natural exponent, the comparisons and equality.
     Integer division and remainder do not ([x div 2] is not [x / 2]: a
     halving loop terminates on the integers and not on the reals), nor does a
     conversion from real to integer; a problem using one is not relaxed, and
     its query is answered [unknown] with the reason in the verbose trace.
   - A failure to find a certificate over the reals, or a real state violating
     the bound, says nothing about the integer problem, whose states are
     fewer.  A consumer of the relaxed problem may therefore draw a proof of an
     upper bound from it and never a refutation: MuVal's bound checker answers
     [valid] or nothing; a procedure that also refutes (a PDR that returns a
     violating witness) must answer [unknown] where the relaxed problem is
     refuted.

   A strict integer comparison [a < b] is rewritten to [a + 1 <= b] (and
   [a > b] to [a >= b + 1]) on the way: the two agree on every integer state,
   so the integer problem is unchanged, while the relaxed one no longer has
   to be certified on the real states strictly between [a] and [a + 1], which
   no integer state reaches.  A problem with no integer sort is returned
   unchanged. *)
exception Not_relaxable of string

let rec relax_sort = function
  | T_int.SInt -> T_real.SReal
  | T_array.SArray (s1, s2) -> T_array.SArray (relax_sort s1, relax_sort s2)
  | s -> s
let relax_senv = List.map ~f:(fun (x, s) -> (x, relax_sort s))

(* [relaxers ~binders]: the relaxation of terms, atoms and formulas.  Without
   [binders] an array lambda (and so any binder [unif], [draw], [sup] or
   [rnd]) is not relaxed but refused; with it, the relaxation goes through
   such a binder into its body, which is sound because the binder's variable
   is real already, so the body agrees on the integer states exactly when its
   operations do.  Both MuVal's bound checker and the stochastic Horn clause
   search relax through binders.

   With [widen], a comparison of integers is read as the strict real
   comparison that agrees with it on the integers and holds on the largest
   region of the reals: [a <= b] as [a < b + 1], [a >= b] as [a + 1 > b],
   [a < b] as [a < b], [a > b] as [a > b].  Without it [a < b] becomes
   [a + 1 <= b] (and [a > b] [a >= b + 1]) and non-strict ones stay.  Both
   readings agree with the input on every integer state, so either keeps the
   contract stated at the top of this file; they differ only between neighbouring integers.  A loop
   guarded by [n < M] (which a frontend may have normalised to
   [M - n - 1 >= 0]) runs [ceil (M - n)] times from a real [n] under the wide
   reading and [floor (M - n)] times under the narrow one, so a lower bound
   linear in [M - n] holds at every real state only under the wide one. *)
let relaxers ?(widen = false) ~binders () =
  let rec relax_term = function
    | Term.Var (x, s, info) -> Term.mk_var ~info x (relax_sort s)
    | FunApp (T_int.Int n, [], info) -> T_real.mk_real ~info (Q.of_bigint n)
    | FunApp (T_int.Neg, [ t ], info) -> T_real.mk_rneg ~info (relax_term t)
    | FunApp (T_int.Abs, [ t ], info) -> T_real.mk_rabs ~info (relax_term t)
    | FunApp (T_int.Add, [ t1; t2 ], info) ->
        T_real.mk_radd ~info (relax_term t1) (relax_term t2)
    | FunApp (T_int.Sub, [ t1; t2 ], info) ->
        T_real.mk_rsub ~info (relax_term t1) (relax_term t2)
    | FunApp (T_int.Mul, [ t1; t2 ], info) ->
        T_real.mk_rmul ~info (relax_term t1) (relax_term t2)
    | FunApp (T_int.Power, [ t; FunApp (T_int.Int n, [], _) ], _)
      when Z.(geq n zero) && Z.fits_int n ->
        let t = relax_term t in
        List.fold
          (List.init (Z.to_int n) ~f:(fun _ -> t))
          ~init:(T_real.rone ()) ~f:T_real.mk_rmul
    | FunApp (T_int.Div _, _, _) ->
        raise (Not_relaxable "integer division is not real division")
    | FunApp (T_int.Rem _, _, _) ->
        raise (Not_relaxable "integer remainder has no real counterpart")
    | FunApp (T_irb.IntToReal, [ t ], _) -> relax_term t
    | FunApp
        ( (( T_real.(Real _ | RNeg | RAbs | RAdd | RSub | RMul | RDiv | RPower)
           | T_bool.IfThenElse ) as sym),
          ts,
          info ) ->
        Term.mk_fsym_app ~info sym (List.map ts ~f:relax_term)
    | FunApp (FVar (f, sargs, sret), ts, info) ->
        Term.mk_fsym_app ~info
          (FVar (f, List.map sargs ~f:relax_sort, relax_sort sret))
          (List.map ts ~f:relax_term)
    | FunApp (T_bool.Formula phi, [], info) ->
        Term.mk_fsym_app ~info (T_bool.Formula (relax_formula phi)) []
    | LetTerm (x, s, t1, t2, info) ->
        Term.mk_let_term ~info x (relax_sort s) (relax_term t1) (relax_term t2)
    (* with [binders], through the array lambda that represents a binder of
       a real variable ([unif], [sup], [rnd]): the bound variable is real
       already and the body is relaxed like any other term *)
    | FunApp (T_array.ALambda ((x, sx), sret), [ body ], info) when binders ->
        Term.mk_fsym_app ~info
          (T_array.ALambda ((x, relax_sort sx), relax_sort sret))
          [ relax_term body ]
    | FunApp (sym, _, _) ->
        raise
          (Not_relaxable
             (sprintf
                "the operation %s is not known to agree on the integers and \
                 the reals"
                (Term.str_of_funsym sym)))
  and relax_atom = function
    | (Atom.True _ | Atom.False _) as atom -> atom
    | Atom.App (Predicate.Psym T_int.Lt, [ t1; t2 ], info) when widen ->
        Atom.mk_app ~info (Predicate.Psym T_real.RLt)
          [ relax_term t1; relax_term t2 ]
    | Atom.App (Predicate.Psym T_int.Gt, [ t1; t2 ], info) when widen ->
        Atom.mk_app ~info (Predicate.Psym T_real.RGt)
          [ relax_term t1; relax_term t2 ]
    | Atom.App (Predicate.Psym T_int.Leq, [ t1; t2 ], info) when widen ->
        Atom.mk_app ~info (Predicate.Psym T_real.RLt)
          [ relax_term t1; T_real.mk_radd (relax_term t2) (T_real.rone ()) ]
    | Atom.App (Predicate.Psym T_int.Geq, [ t1; t2 ], info) when widen ->
        Atom.mk_app ~info (Predicate.Psym T_real.RGt)
          [ T_real.mk_radd (relax_term t1) (T_real.rone ()); relax_term t2 ]
    | Atom.App (Predicate.Psym T_int.Lt, [ t1; t2 ], info) ->
        Atom.mk_app ~info (Predicate.Psym T_real.RLeq)
          [ T_real.mk_radd (relax_term t1) (T_real.rone ()); relax_term t2 ]
    | Atom.App (Predicate.Psym T_int.Gt, [ t1; t2 ], info) ->
        Atom.mk_app ~info (Predicate.Psym T_real.RGeq)
          [ relax_term t1; T_real.mk_radd (relax_term t2) (T_real.rone ()) ]
    | Atom.App (Predicate.Psym T_int.Leq, ts, info) ->
        Atom.mk_app ~info (Predicate.Psym T_real.RLeq)
          (List.map ts ~f:relax_term)
    | Atom.App (Predicate.Psym T_int.Geq, ts, info) ->
        Atom.mk_app ~info (Predicate.Psym T_real.RGeq)
          (List.map ts ~f:relax_term)
    | Atom.App
        ( (Predicate.Psym
             (T_bool.Eq | T_bool.Neq | T_real.(RLeq | RGeq | RLt | RGt)) as pred),
          ts,
          info ) ->
        Atom.mk_app ~info pred (List.map ts ~f:relax_term)
    | Atom.App (Predicate.Var (p, sorts), ts, info) ->
        Atom.mk_app ~info
          (Predicate.Var (p, List.map sorts ~f:relax_sort))
          (List.map ts ~f:relax_term)
    | Atom.App (pred, _, _) ->
        raise
          (Not_relaxable
             (sprintf
                "the predicate %s is not known to agree on the integers and \
                 the reals"
                (Predicate.str_of pred)))
  and relax_formula = function
    | Formula.Atom (atom, info) -> Formula.mk_atom ~info (relax_atom atom)
    | UnaryOp (op, phi, info) -> Formula.mk_unop ~info op (relax_formula phi)
    | BinaryOp (op, phi1, phi2, info) ->
        Formula.mk_binop ~info op (relax_formula phi1) (relax_formula phi2)
    | Bind (binder, senv, phi, info) ->
        Formula.mk_bind ~info binder (relax_senv senv) (relax_formula phi)
    | LetFormula (x, s, t, phi, info) ->
        Formula.mk_let_formula ~info x (relax_sort s) (relax_term t)
          (relax_formula phi)
    | LetRec _ -> raise (Not_relaxable "a fixpoint formula inside a QFL body")
  in
  (relax_term, relax_formula)

(* whether an integer sort occurs anywhere: a variable, a binder, a function's
   signature, an integer operation or comparison, or a conversion *)
let rec int_in_term = function
  | Term.Var (_, s, _) -> Term.is_int_sort s
  | FunApp (sym, ts, _) -> int_in_fun_sym sym || List.exists ts ~f:int_in_term
  | LetTerm (_, s, t1, t2, _) ->
      Term.is_int_sort s || int_in_term t1 || int_in_term t2

and int_in_fun_sym = function
  | T_int.(Int _ | Neg | Nop | Abs | Add | Sub | Mul | Div _ | Rem _ | Power)
  | T_int.Case _
  | T_irb.(IntToReal | RealToInt | IntToBV _ | BVToInt _) ->
      true
  | FVar (_, sargs, sret) -> List.exists (sret :: sargs) ~f:Term.is_int_sort
  | T_bool.Formula phi -> int_in_formula phi
  | _ -> false

and int_in_formula = function
  | Formula.Atom (Atom.App (Predicate.Psym T_int.(Leq | Geq | Lt | Gt), _, _), _)
  | Formula.Atom (Atom.App (Predicate.Psym T_int.(PDiv | NotPDiv), _, _), _) ->
      true
  | Formula.Atom (Atom.App (Predicate.Var (_, sorts), ts, _), _) ->
      List.exists sorts ~f:Term.is_int_sort || List.exists ts ~f:int_in_term
  | Formula.Atom (Atom.App (_, ts, _), _) -> List.exists ts ~f:int_in_term
  | Formula.Atom ((Atom.True _ | Atom.False _), _) -> false
  | UnaryOp (_, phi, _) -> int_in_formula phi
  | BinaryOp (_, phi1, phi2, _) -> int_in_formula phi1 || int_in_formula phi2
  | Bind (_, senv, phi, _) ->
      List.exists senv ~f:(snd >> Term.is_int_sort) || int_in_formula phi
  | LetFormula (_, s, t, phi, _) ->
      Term.is_int_sort s || int_in_term t || int_in_formula phi
  | LetRec _ -> true

let mentions_int (qfl : Problem.t) =
  let is_int (_, s) = Term.is_int_sort s in
  let in_term = int_in_term in
  let in_formula = int_in_formula in
  List.exists qfl.preds ~f:(fun (pred : Pred.t) ->
      List.exists pred.args ~f:is_int
      || in_term pred.body
      || List.exists (pred.annots @ pred.arg_constrs) ~f:in_formula)
  ||
  match qfl.query with
  | Check q ->
      List.exists (q.params @ q.eparams) ~f:is_int
      || in_formula q.econstr
      || List.exists (q.bound :: q.args) ~f:in_term
      || Option.exists q.left ~f:in_formula
  | DistCheck q ->
      List.exists q.params ~f:is_int
      || List.exists q.args ~f:in_term
      || in_formula q.bound
  | Finite q ->
      List.exists q.params ~f:is_int
      || List.exists q.args ~f:in_term
      || Option.exists q.left ~f:in_formula

(* the variables of the integer comparisons ([<=], [>=], [<], [>] over
   integers) in a term or formula, through every term former; a binder's
   variable is not removed (an over-approximation, used only to choose a
   reading below) *)
let rec int_cmp_vars_of_term = function
  | Term.Var _ -> Set.Poly.empty
  | FunApp (T_bool.Formula phi, _, _) -> int_cmp_vars_of_formula phi
  | FunApp (_, ts, _) -> Set.Poly.union_list (List.map ts ~f:int_cmp_vars_of_term)
  | LetTerm (_, _, t1, t2, _) ->
      Set.union (int_cmp_vars_of_term t1) (int_cmp_vars_of_term t2)

and int_cmp_vars_of_formula = function
  | Formula.Atom (Atom.App (Predicate.Psym T_int.(Leq | Geq | Lt | Gt), ts, _), _)
    ->
      Set.Poly.union_list (List.map ts ~f:Term.tvs_of)
  | Formula.Atom (Atom.App (_, ts, _), _) ->
      Set.Poly.union_list (List.map ts ~f:int_cmp_vars_of_term)
  | Formula.Atom ((Atom.True _ | Atom.False _), _) | LetRec _ -> Set.Poly.empty
  | UnaryOp (_, phi, _) | Bind (_, _, phi, _) -> int_cmp_vars_of_formula phi
  | BinaryOp (_, phi1, phi2, _) ->
      Set.union (int_cmp_vars_of_formula phi1) (int_cmp_vars_of_formula phi2)
  | LetFormula (_, _, t, phi, _) ->
      Set.union (int_cmp_vars_of_term t) (int_cmp_vars_of_formula phi)

(* [has_int_comparison qfl query]: some body, query argument or query bound
   compares integers over a variable, so the narrow and the wide readings of
   [relaxers] give different relaxed problems (a guess by shape: [true] when
   the two may differ, [false] only when they cannot) *)
let has_int_comparison (qfl : Problem.t) (query : Problem.check) =
  let compares t = not (Set.is_empty (int_cmp_vars_of_term t)) in
  List.exists qfl.preds ~f:(fun (pred : Pred.t) -> compares pred.body)
  || List.exists (query.bound :: query.args) ~f:compares

(* [relax_to_reals qfl query] is [Ok] of the relaxed problem and query, the
   input itself when it has no integer sort, or [Error] of the reason the
   relaxation would not be sound; see the comment above [Not_relaxable].

   [widen_guards] reads the comparisons of the bodies and of the query's
   bound with [relaxers ~widen:true].  A declared domain ([requires]) item is
   read wide too when every variable it mentions occurs in an integer
   comparison of some body (by name: the functions a frontend generates for
   one program share their argument names, and the exit function, whose body
   compares nothing, must keep the domain of the loop that calls it): a guard
   read wide may let a step leave
   the narrow domain of the variables it tests (from [x] in [(0, 1)] the loop
   [x > 0] steps to [x - 1] in [(-1, 0)], outside [x >= 0]), and the checker
   uses a domain only if it is closed, so such a domain would be dropped.  A
   domain item about another variable stays narrow: read wide, [z >= 0] would
   admit states where a body returning [z] is negative.  Either reading of a
   domain is safe, since the checker proves a domain closed before using it.
   The template hints and the query's antecedent keep the narrow reading, so
   the query is asked at the states of the default. *)
let relax_to_reals ?(through_binders = false) ?(widen_guards = false)
    (qfl : Problem.t) (query : Problem.check) =
  if not (mentions_int qfl) then Ok (qfl, query)
  else
    let _, relax_formula = relaxers ~binders:through_binders () in
    let relax_body, relax_wide_formula =
      relaxers ~widen:widen_guards ~binders:through_binders ()
    in
    (* a certificate is read at the states, like the template hints: the
       narrow reading *)
    let relax_cert, _ = relaxers ~binders:through_binders () in
    let guard_vars =
      Set.Poly.union_list
      @@ List.map qfl.preds ~f:(fun (pred : Pred.t) ->
          int_cmp_vars_of_term pred.body)
    in
    let relax_domain phi =
      if widen_guards && Set.is_subset (Formula.tvs_of phi) ~of_:guard_vars
      then relax_wide_formula phi
      else relax_formula phi
    in
    try
      let preds =
        List.map qfl.preds ~f:(fun (pred : Pred.t) ->
            {
              pred with
              args = relax_senv pred.args;
              body = relax_body pred.body;
              annots = List.map pred.annots ~f:relax_formula;
              arg_constrs = List.map pred.arg_constrs ~f:relax_domain;
              cert = Option.map pred.cert ~f:relax_cert;
            })
      in
      let query =
        Problem.
          {
            query with
            eparams = relax_senv query.eparams;
            econstr = relax_formula query.econstr;
            params = relax_senv query.params;
            left = Option.map query.left ~f:relax_formula;
            args = List.map query.args ~f:relax_body;
            bound = relax_body query.bound;
          }
      in
      let qfl = Problem.{ preds; query = Check query } in
      Ok (qfl, query)
    with Not_relaxable reason -> Error reason
