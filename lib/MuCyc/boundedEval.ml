(* Exact bounded evaluation of a stochastic Horn clause system: the
   finite-horizon values V_n(s0) = G^n(0)(s0) of the least fixpoint, each
   computed exactly by the bottom-up elimination of Lin, Su, Jiang and Unno
   (SAT 2026) in [SsmtCad], and a refutation of the bound P(s0) <= p as soon
   as some V_n(s0) exceeds p.  Since V_n increases to the least fixpoint, a
   V_n(s0) > p proves the least fixpoint's value at s0 exceeds p; no V_n
   ever proves the bound, so the procedure answers either a refutation or
   nothing (unknown at its depth cap).

   A system: one equation per predicate, a body built from constants in
   [0, 1], conditionals on polynomial constraints, convex combinations with
   constant weights (non-negative, summing to at most 1), maxima, minima,
   uniform draws on [lo, hi] (polynomial bounds), suprema over a real, and
   predicate applications to polynomial arguments.  Variables of a body are
   numbered: the predicate's parameters 0 .. arity - 1, then one per
   enclosing binder, outermost first.

   The encoding of V_n(s0) as a closed stochastic SMT formula whose value is
   V_n(s0): unfold the body n times (an application in the n-th copy is the
   constant 0, so the formula's value is G^n(0)(s0)), and give every node a Boolean matrix whose probability, under
   the quantifiers the node introduces, is the node's value:
   - a constant c in (0, 1) is the event u <= c for a fresh uniform u on
     [0, 1]; 0 and 1 are false and true;
   - a conditional is (c /\ A) \/ (not c /\ B);
   - a convex combination sum_i w_i A_i is a fresh uniform u on [0, 1] with
     A_i taken on the interval (w_1 + .. + w_{i-1}, w_1 + .. + w_i] and
     false beyond the last;
   - max(A, B) is a fresh existential b with A where b <= 0 and B where
     b > 0 (sup over b of the expectation is the larger of the two); min is
     the same with a universal b;
   - a draw or a supremum is a fresh random or existential variable.
   Every fresh variable is quantified in the order the nodes are visited (a
   node's own variable before its children's), which gives a prenex formula
   with the same value: a quantifier whose variable a subformula does not
   mention leaves that subformula's value unchanged (an expectation over a
   non-empty support of a constant, a supremum or infimum over all reals of
   a constant), so each branch sees exactly its own quantifiers, in its own
   order.  The formula grows with the unfolding (a body with k applications
   gives k^n copies), which is what makes this a baseline. *)

module P = Cad.Poly
module F = Cad.Formula
module L = Ast.LogicOld

exception Declined of string

let decline fmt = Printf.ksprintf (fun s -> raise (Declined s)) fmt

type term =
  | Const of Q.t  (** a constant in [0, 1] *)
  | Ite of F.t * term * term  (** a condition over the body's variables *)
  | Sum of (Q.t * term) list
      (** weights non-negative with sum at most 1; the remainder is 0 *)
  | Max of term * term
  | Min of term * term
  | Rnd of P.t * P.t * term  (** a uniform draw on [lo, hi], binding *)
  | Sup of term  (** a supremum over all reals, binding *)
  | Call of string * P.t list

type pred = { name : string; arity : int; body : term }
type system = pred list

(* [subst sigma p]: [p] with variable [v] replaced by [sigma.(v)],
   simultaneously; every variable of [p] is below [Array.length sigma]. *)
let rec subst sigma p =
  match p with
  | P.C _ -> p
  | P.P (v, cs) ->
      if v >= Array.length sigma then
        decline "internal: variable %d out of scope" v;
      let x = sigma.(v) in
      let acc = ref P.zero in
      for i = Array.length cs - 1 downto 0 do
        acc := P.add (P.mul !acc x) (subst sigma cs.(i))
      done;
      !acc

let rec subst_f sigma = function
  | F.True -> F.True
  | F.False -> F.False
  | F.Atom (p, rel) -> F.atom (subst sigma p) rel
  | F.And fs -> F.and_ (List.map (subst_f sigma) fs)
  | F.Or fs -> F.or_ (List.map (subst_f sigma) fs)
  | F.Not f -> F.not_ (subst_f sigma f)

(* The quantifier prefix under construction, in visiting order. *)
type ctx = { mutable quants : SsmtCad.quant list; mutable n : int }

let fresh g q =
  let i = g.n in
  g.n <- i + 1;
  g.quants <- q :: g.quants;
  i

let uniform01 = SsmtCad.Random (P.zero, P.one)

(* [gen g sys depth sigma t]: the matrix of node [t], whose variables are
   mapped by [sigma] to polynomials over the prefix built so far; fresh
   variables are appended to [g] in visiting order. *)
let rec gen g sys depth sigma t =
  match t with
  | Const c ->
      if Q.geq c Q.one then F.True
      else if Q.leq c Q.zero then F.False
      else
        let u = fresh g uniform01 in
        F.atom (P.sub (P.var u) (P.const c)) F.Le
  | Ite (c, a, b) ->
      let c = subst_f sigma c in
      let ga = gen g sys depth sigma a in
      let gb = gen g sys depth sigma b in
      F.or_ [ F.and_ [ c; ga ]; F.and_ [ F.not_ c; gb ] ]
  | Sum ws ->
      let u = fresh g uniform01 in
      let _, parts =
        List.fold_left
          (fun (lo, acc) (w, a) ->
            let hi = Q.add lo w in
            let part =
              F.and_
                [
                  F.atom (P.sub (P.var u) (P.const lo)) F.Gt;
                  F.atom (P.sub (P.var u) (P.const hi)) F.Le;
                  gen g sys depth sigma a;
                ]
            in
            (hi, part :: acc))
          (Q.zero, []) ws
      in
      F.or_ (List.rev parts)
  | Max (a, b) | Min (a, b) ->
      let sel =
        fresh g (match t with Max _ -> SsmtCad.Exists | _ -> SsmtCad.Forall)
      in
      let ga = gen g sys depth sigma a in
      let gb = gen g sys depth sigma b in
      F.or_
        [
          F.and_ [ F.atom (P.var sel) F.Le; ga ];
          F.and_ [ F.atom (P.var sel) F.Gt; gb ];
        ]
  | Rnd (lo, hi, a) ->
      let r = fresh g (SsmtCad.Random (subst sigma lo, subst sigma hi)) in
      gen g sys depth (Array.append sigma [| P.var r |]) a
  | Sup a ->
      let z = fresh g SsmtCad.Exists in
      gen g sys depth (Array.append sigma [| P.var z |]) a
  | Call (name, args) -> (
      if
        (* [depth] counts the applications of the one-step operator still to
         unfold, the current one included: V_n = G^n(0) is the body at
         depth n, whose applications are bodies at depth n - 1, and an
         application at depth 1 is the 0 of G^0 *)
        depth <= 1
      then F.False
      else
        match
          List.find_opt (fun (p : pred) -> String.equal p.name name) sys
        with
        | None -> decline "no equation for %s" name
        | Some pred ->
            if List.length args <> pred.arity then
              decline "%s applied to %d arguments, arity %d" name
                (List.length args) pred.arity;
            let sigma' = Array.of_list (List.map (subst sigma) args) in
            gen g sys (depth - 1) sigma' pred.body)

(* [value_at sys init s0 n]: V_n(s0) exactly, as a rational or a root term of
   the engine, by encoding and eliminating; [`Low] and [`High] readings of
   draws from empty supports must agree for the value to be returned (with
   supports [0, 1] and well-ordered polynomial bounds the question does not
   arise). *)
let value_at (sys : system) (init : pred) (s0 : Q.t array) n =
  let g = { quants = []; n = 0 } in
  let sigma = Array.map P.const s0 in
  let matrix = gen g sys n sigma init.body in
  if g.n = 0 then
    (* no quantifier: the matrix is ground and already decided *)
    match matrix with
    | F.True -> `Rat Q.one
    | F.False -> `Rat Q.zero
    | _ -> decline "internal: a ground matrix left undecided"
  else
    let p = { SsmtCad.quants = Array.of_list (List.rev g.quants); matrix } in
    let t = SsmtCad.value p in
    if !(SsmtCad.ambiguous ()) then
      let u = SsmtCad.value ~empty:SsmtCad.High p in
      `Interval (g.n, t, u)
    else `Term (g.n, t)

(* [exceeds v p ~strict]: whether the value [v] refutes the bound
   (strictly above [p]; at least [p] when the bound itself is strict). *)
let exceeds v p ~strict =
  let above n t =
    let c = SsmtCad.compare_value n t p in
    if strict then c >= 0 else c > 0
  in
  match v with
  | `Rat q -> if strict then Q.geq q p else Q.gt q p
  | `Term (n, t) -> above n t
  | `Interval (n, t, u) -> above n t && above n u

let string_of_value = function
  | `Rat q -> Q.to_string q
  | `Term (n, t) -> SsmtCad.exact_string n t
  | `Interval (n, t, u) ->
      Printf.sprintf "between %s and %s" (SsmtCad.exact_string n t)
        (SsmtCad.exact_string n u)

type outcome = Refuted of int | Unknown of string

(* [evaluate ~report ~max_depth sys init s0 p ~strict]: [Refuted n] for the
   least n <= max_depth with V_n(s0) exceeding the bound, [Unknown reason]
   otherwise (the cap reached, or an unfolding the engine declines).  Each
   depth's value is reported. *)
let evaluate ~report ~max_depth sys init s0 p ~strict =
  let rec loop n =
    if n > max_depth then
      Unknown
        (Printf.sprintf
           "no V_n(s0) up to n = %d exceeds the bound (a bounded evaluation \
            proves no bound)"
           max_depth)
    else
      let t0 = Unix.gettimeofday () in
      match value_at sys init s0 n with
      | exception Declined r -> Unknown r
      | exception SsmtCad.Declined r -> Unknown r
      | exception Cad.Decomp.Degenerate_lift ->
          Unknown "a degenerate lifting step"
      | exception Cad.RootTerm.Outside_cell ->
          Unknown "internal: a root atom read outside its cell"
      | v ->
          report
            (Printf.sprintf "depth %d: V_n(s0) = %s (%.2fs)" n
               (string_of_value v)
               (Unix.gettimeofday () -. t0));
          if exceeds v p ~strict then Refuted n else loop (n + 1)
  in
  loop 1

(* ---------- reading a QFL problem ---------- *)

let rec poly_of env t =
  match SsmtCad.rational_of_ground t with
  | Some q -> P.const q
  | None -> (
      match t with
      | L.Term.Var (x, _, _) -> (
          match List.assoc_opt x env with
          | Some i -> P.var i
          | None -> decline "free variable %s" (Ast.Ident.name_of_tvar x))
      | L.Term.FunApp ((L.T_real.RNeg | L.T_num.NNeg _ | L.T_int.Neg), [ a ], _)
        ->
          P.neg (poly_of env a)
      | L.Term.FunApp
          ((L.T_real.RAdd | L.T_num.NAdd _ | L.T_int.Add), [ a; b ], _) ->
          P.add (poly_of env a) (poly_of env b)
      | L.Term.FunApp
          ((L.T_real.RSub | L.T_num.NSub _ | L.T_int.Sub), [ a; b ], _) ->
          P.sub (poly_of env a) (poly_of env b)
      | L.Term.FunApp
          ((L.T_real.RMul | L.T_num.NMul _ | L.T_int.Mul), [ a; b ], _) ->
          P.mul (poly_of env a) (poly_of env b)
      | L.Term.FunApp ((L.T_real.RDiv | L.T_num.NDiv _), [ a; b ], _) -> (
          match SsmtCad.rational_of_ground b with
          | Some q when not (Q.equal q Q.zero) ->
              P.scale (Q.inv q) (poly_of env a)
          | _ -> decline "division by a non-constant term")
      | L.Term.FunApp (L.T_irb.IntToReal, [ a ], _) -> poly_of env a
      | _ -> decline "non-polynomial argument %s" (L.Term.str_of t))

let rel_of_sym = function
  | L.T_bool.Eq -> F.Eq
  | L.T_bool.Neq -> F.Ne
  | L.T_real.RLeq | L.T_num.NLeq _ | L.T_int.Leq -> F.Le
  | L.T_real.RGeq | L.T_num.NGeq _ | L.T_int.Geq -> F.Ge
  | L.T_real.RLt | L.T_num.NLt _ | L.T_int.Lt -> F.Lt
  | L.T_real.RGt | L.T_num.NGt _ | L.T_int.Gt -> F.Gt
  | _ -> decline "unsupported comparison"

let rec cond_of env phi =
  match phi with
  | L.Formula.Atom (L.Atom.True _, _) -> F.True
  | L.Formula.Atom (L.Atom.False _, _) -> F.False
  | L.Formula.Atom (L.Atom.App (L.Predicate.Psym sym, [ a; b ], _), _) ->
      F.atom (P.sub (poly_of env a) (poly_of env b)) (rel_of_sym sym)
  | L.Formula.UnaryOp (L.Formula.Not, p, _) -> F.not_ (cond_of env p)
  | L.Formula.BinaryOp (op, p, q, _) -> (
      let p = cond_of env p and q = cond_of env q in
      match op with
      | L.Formula.And -> F.and_ [ p; q ]
      | L.Formula.Or -> F.or_ [ p; q ]
      | L.Formula.Imply -> F.imply p q
      | L.Formula.Iff -> F.and_ [ F.imply p q; F.imply q p ]
      | L.Formula.Xor ->
          F.or_ [ F.and_ [ p; F.not_ q ]; F.and_ [ F.not_ p; q ] ])
  | _ -> decline "unsupported condition %s" (L.Formula.str_of phi)

(* [term_of preds env scope t]: the body term [t] over the variables [env]
   (name to index; [scope] variables bound so far). *)
let rec term_of preds env scope t =
  match SsmtCad.rational_of_ground t with
  | Some q ->
      if Q.lt q Q.zero || Q.gt q Q.one then
        decline "a constant %s outside [0, 1]" (Q.to_string q);
      Const q
  | None -> (
      match QFL.Unif.let_unif t with
      | Some (r, body) ->
          Rnd (P.zero, P.one, term_of preds ((r, scope) :: env) (scope + 1) body)
      | None -> (
          match QFL.StochBinders.let_sup t with
          | Some (z, body) ->
              Sup (term_of preds ((z, scope) :: env) (scope + 1) body)
          | None -> (
              match QFL.StochBinders.let_rnd t with
              | Some (z, lo, hi, density, body) ->
                  (* the engine draws from uniform distributions only: the density
             must be the constant 1 / (hi - lo), with [lo] and [hi] ground *)
                  let lo_q = SsmtCad.rational_of_ground lo
                  and hi_q = SsmtCad.rational_of_ground hi
                  and d_q = SsmtCad.rational_of_ground density in
                  (match (lo_q, hi_q, d_q) with
                  | Some a, Some b, Some d
                    when Q.lt a b && Q.equal d (Q.inv (Q.sub b a)) ->
                      ()
                  | _ ->
                      decline "a draw that is not uniform with constant bounds");
                  Rnd
                    ( poly_of env lo,
                      poly_of env hi,
                      term_of preds ((z, scope) :: env) (scope + 1) body )
              | None -> (
                  match t with
                  | L.Term.FunApp (L.T_bool.IfThenElse, [ c; a; b ], _) ->
                      Ite
                        ( cond_of env (L.Formula.of_bool_term c),
                          term_of preds env scope a,
                          term_of preds env scope b )
                  | L.Term.FunApp
                      ( L.FVar (Ast.Ident.Tvar (("max" | "min") as op), _, _),
                        (_ :: _ :: _ as args),
                        _ ) ->
                      let ts = List.map (term_of preds env scope) args in
                      let combine a b =
                        if op = "max" then Max (a, b) else Min (a, b)
                      in
                      List.fold_left combine (List.hd ts) (List.tl ts)
                  | L.Term.FunApp (L.FVar (f, _, _), args, _)
                    when List.mem (Ast.Ident.name_of_tvar f) preds ->
                      Call
                        (Ast.Ident.name_of_tvar f, List.map (poly_of env) args)
                  | L.Term.Var (f, _, _)
                    when List.mem (Ast.Ident.name_of_tvar f) preds ->
                      Call (Ast.Ident.name_of_tvar f, [])
                  | _ -> (
                      (* a linear combination with constant weights *)
                      let rec lin c t =
                        match SsmtCad.rational_of_ground t with
                        | Some q -> [ (Q.mul c q, Const Q.one) ]
                        | None -> (
                            match t with
                            | L.Term.FunApp
                                ( (L.T_real.RAdd | L.T_num.NAdd _ | L.T_int.Add),
                                  [ a; b ],
                                  _ ) ->
                                lin c a @ lin c b
                            | L.Term.FunApp
                                ( (L.T_real.RMul | L.T_num.NMul _ | L.T_int.Mul),
                                  [ a; b ],
                                  _ ) -> (
                                match
                                  ( SsmtCad.rational_of_ground a,
                                    SsmtCad.rational_of_ground b )
                                with
                                | Some q, _ -> lin (Q.mul c q) b
                                | _, Some q -> lin (Q.mul c q) a
                                | _ ->
                                    decline
                                      "a product of two non-constant terms")
                            | L.Term.FunApp
                                ((L.T_real.RDiv | L.T_num.NDiv _), [ a; b ], _)
                              -> (
                                match SsmtCad.rational_of_ground b with
                                | Some q when not (Q.equal q Q.zero) ->
                                    lin (Q.div c q) a
                                | _ -> decline "division by a non-constant term"
                                )
                            | _ -> [ (c, term_of preds env scope t) ])
                      in
                      match t with
                      | L.Term.FunApp
                          ( ( L.T_real.RAdd | L.T_num.NAdd _ | L.T_real.RMul
                            | L.T_num.NMul _ | L.T_real.RDiv | L.T_num.NDiv _ ),
                            _,
                            _ ) ->
                          let ws = lin Q.one t in
                          let total =
                            List.fold_left (fun s (w, _) -> Q.add s w) Q.zero ws
                          in
                          if List.exists (fun (w, _) -> Q.lt w Q.zero) ws then
                            decline "a negative weight in %s" (L.Term.str_of t);
                          if Q.gt total Q.one then
                            decline "weights summing to %s > 1 in %s"
                              (Q.to_string total) (L.Term.str_of t);
                          Sum (List.filter (fun (w, _) -> Q.gt w Q.zero) ws)
                      | _ -> decline "unsupported term %s" (L.Term.str_of t)))))
      )

(* [of_qfl qfl]: the system, the initial predicate, s0, p and whether the
   bound is strict, for a problem with least-fixpoint real equations and a
   query P(s0) <= p (or < p) at a ground point. *)
let of_qfl (qfl : QFL.Problem.t) =
  let preds =
    List.map (fun (p : QFL.Pred.t) -> Ast.Ident.name_of_tvar p.name) qfl.preds
  in
  let sys =
    List.map
      (fun (p : QFL.Pred.t) ->
        (match p.kind with
        | L.Predicate.Mu -> ()
        | _ ->
            decline "a greatest fixpoint (%s)" (Ast.Ident.name_of_tvar p.name));
        let env =
          List.mapi
            (fun i (x, s) ->
              (match s with
              | L.T_real.SReal | L.T_int.SInt -> ()
              | _ ->
                  decline "an argument of %s that is neither real nor integer"
                    (Ast.Ident.name_of_tvar p.name));
              (x, i))
            p.args
        in
        let arity = List.length p.args in
        (* an argument domain D is read as 0 off D: the values then lie below
           the least fixpoint's, so a value above the bound still refutes it *)
        let body =
          List.fold_left
            (fun b d -> Ite (cond_of env d, b, Const Q.zero))
            (term_of preds env arity p.body)
            p.arg_constrs
        in
        { name = Ast.Ident.name_of_tvar p.name; arity; body })
      qfl.preds
  in
  (* Integer arguments are evaluated over the reals.  That equals the integer
     evaluation when every state the unfolding reaches from an integer s0 is
     an integer state: every application's argument a polynomial with integer
     coefficients in the caller's parameters only (no variable of a draw, a
     supremum or a selector).  Otherwise the problem is declined. *)
  let has_int =
    List.exists
      (fun (p : QFL.Pred.t) ->
        List.exists
          (fun (_, s) -> match s with L.T_int.SInt -> true | _ -> false)
          p.args)
      qfl.preds
  in
  (if has_int then
     let rec int_coeffs = function
       | P.C q -> Z.equal (Q.den q) Z.one
       | P.P (_, cs) -> Array.for_all int_coeffs cs
     in
     let rec closed arity = function
       | Const _ -> ()
       | Ite (_, a, b) | Max (a, b) | Min (a, b) ->
           closed arity a;
           closed arity b
       | Sum ws -> List.iter (fun (_, a) -> closed arity a) ws
       | Rnd (_, _, a) | Sup a -> closed arity a
       | Call (_, args) ->
           List.iter
             (fun a ->
               if
                 not
                   (int_coeffs a && List.for_all (fun v -> v < arity) (P.vars a))
               then
                 decline
                   "integer arguments whose unfolding may reach a non-integer \
                    state (a non-integer coefficient or a bound variable in an \
                    argument)")
             args
     in
     List.iter (fun p -> closed p.arity p.body) sys);
  match qfl.query with
  | QFL.Problem.Check q ->
      if q.params <> [] || q.left <> None || QFL.Problem.has_eparams q then
        decline "a quantified query";
      (match q.kind with
      | QFL.Problem.UB -> ()
      | LB -> decline "a lower-bound query");
      let name = Ast.Ident.name_of_tvar q.name in
      let init =
        match List.find_opt (fun p -> String.equal p.name name) sys with
        | Some p -> p
        | None -> decline "the query names no equation"
      in
      let s0 =
        Array.of_list
          (List.map
             (fun a ->
               match SsmtCad.rational_of_ground a with
               | Some q -> q
               | None -> decline "a non-ground query argument")
             q.args)
      in
      if has_int && Array.exists (fun q -> not (Z.equal (Q.den q) Z.one)) s0
      then decline "a non-integer query point of an integer problem";
      let p =
        match SsmtCad.rational_of_ground q.bound with
        | Some p -> p
        | None -> decline "a non-ground bound"
      in
      (sys, init, s0, p, q.strict)
  | _ -> decline "not a bound query"
