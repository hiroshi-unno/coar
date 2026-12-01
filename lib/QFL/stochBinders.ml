(* Three binders of QFL terms beyond [unif r. F], for stochastic Horn clauses
   (constrained Horn clauses over real arithmetic whose bodies take
   suprema and infima over choices and expectations over random draws):

   - [sup z. F]: the supremum of [F] over [z] ranging over all reals (an
     adversarial choice; with a domain, write [sup z. if D then F else 0.0]);
   - [inf z in [a, b]. F]: the infimum of [F] over [z] in [a, b] when
     [a <= b], and [0] when the interval is empty ([a > b]).  The empty
     interval is a state where the chooser has no move: the run stops there,
     worth 0 to every expectation, which is also what [sup z. if a <= z /\
     z <= b then F else 0] is worth there, so a program read with either
     binder gives its lower and upper bounds one meaning.  (The lattice
     infimum of the empty set, [+oo], is not a QFL value, and with it one
     blocked state would be worth 0 to an upper bound and [+oo] to a lower
     bound of the same query.)  Unlike [sup] the binder carries its
     interval: with no term for [+oo] the domain cannot be written as a
     guard.  The operator is monotone in [F];
   - [rnd z in [a, b] ~ p. F]: the expectation of [F] for [z] drawn from the
     density [p] on [a, b], i.e. the integral of [F * p] over [z] in [a, b].
     [p] is meant to be a polynomial in [z] alone, non-negative on [a, b]
     with total mass one, and [a < b] rational; [rnd z in [a, b]. F] is the
     uniform density [1 / (b - a)].

   Representation, as for [unif]: an application of a function symbol whose
   name is a reader keyword ([FVar "sup"], [FVar "inf"], [FVar "rnd"]) to an
   array lambda binding [z], so that every traversal that respects an array
   lambda (capture-avoiding substitution, free variables) respects the
   binders.  [inf] carries two more arguments, [a] and [b]; [rnd] three: [a],
   [b] and the density as a second lambda over the same bound variable.  [z]
   is renamed apart when a term is built.

   This module builds, recognises and prints the binders, and rewrites a
   draw over a constant interval into what it denotes ([discretise_term],
   below: a finite weighted sum, or an integral over the unit interval).
   Which conditions a consumer needs of the density (polynomial, mass one,
   non-negative) is the consumer's to check: the reader checks nothing
   beyond the syntax, and a solver that does not know a binder must refuse a
   problem that mentions it ([term_mentions], [formula_mentions]). *)
open Core
open Common.Ext
open Ast
open Ast.LogicOld

let sup_name = Ident.Tvar "sup"
let inf_name = Ident.Tvar "inf"
let rnd_name = Ident.Tvar "rnd"
let lambda_sort = T_array.SArray (T_real.SReal, T_real.SReal)

(* [fresh x body]: a variable not occurring in [body], named after [x] *)
let fresh ~prefix x terms =
  Ident.mk_fresh_tvar_avoiding
    ~prefix:(prefix ^ Ident.name_of_tvar x ^ "_")
    ~taken:(fun v -> List.exists terms ~f:(fun t -> Set.mem (Term.tvs_of t) v))
    ()

let rename x x' t =
  Term.subst (Map.Poly.singleton x (Term.mk_var x' T_real.SReal)) t

let lambda x body = T_array.mk_lambda (x, T_real.SReal) T_real.SReal body

(* [mk_sup z body] is [sup z. body], [z] renamed apart from [body]'s
   variables. *)
let mk_sup z body =
  let z' = fresh ~prefix:"sup_" z [ body ] in
  Term.mk_fvar_app sup_name [ lambda_sort ] T_real.SReal
    [ lambda z' (rename z z' body) ]

(* [mk_inf z lo hi body] is [inf z in [lo, hi]. body], [z] renamed apart
   from the variables of all three terms; [lo] and [hi] are outside the
   binder's scope. *)
let mk_inf z lo hi body =
  let z' = fresh ~prefix:"inf_" z [ body; lo; hi ] in
  Term.mk_fvar_app inf_name
    [ lambda_sort; T_real.SReal; T_real.SReal ]
    T_real.SReal
    [ lambda z' (rename z z' body); lo; hi ]

(* [mk_rnd z lo hi density body] is [rnd z in [lo, hi] ~ density. body];
   [density] defaults to the uniform [1 / (hi - lo)].  [z] is renamed apart
   from the variables of all four terms; [lo] and [hi] are outside the
   binder's scope. *)
let mk_rnd ?density z lo hi body =
  let density =
    match density with
    | Some d -> d
    | None -> T_real.mk_rdiv (T_real.mk_real Q.one) (T_real.mk_rsub hi lo)
  in
  let z' = fresh ~prefix:"rnd_" z [ body; density; lo; hi ] in
  Term.mk_fvar_app rnd_name
    [ lambda_sort; T_real.SReal; T_real.SReal; lambda_sort ]
    T_real.SReal
    [ lambda z' (rename z z' body); lo; hi; lambda z' (rename z z' density) ]

(* [let_sup t] is [Some (z, F)] when [t] is [sup z. F] *)
let let_sup = function
  | Term.FunApp
      ( FVar (Ident.Tvar "sup", _, _),
        [ FunApp (T_array.ALambda ((z, _), _), [ body ], _) ],
        _ ) ->
      Some (z, body)
  | _ -> None

(* [let_inf t] is [Some (z, lo, hi, F)] when [t] is [inf z in [lo, hi]. F] *)
let let_inf = function
  | Term.FunApp
      ( FVar (Ident.Tvar "inf", _, _),
        [ FunApp (T_array.ALambda ((z, _), _), [ body ], _); lo; hi ],
        _ ) ->
      Some (z, lo, hi, body)
  | _ -> None

(* [let_rnd t] is [Some (z, lo, hi, density, F)] when [t] is
   [rnd z in [lo, hi] ~ density. F]; the density is returned over the same
   bound variable as the body. *)
let let_rnd = function
  | Term.FunApp
      ( FVar (Ident.Tvar "rnd", _, _),
        [
          FunApp (T_array.ALambda ((z, _), _), [ body ], _);
          lo;
          hi;
          FunApp (T_array.ALambda ((z2, _), _), [ density ], _);
        ],
        _ ) ->
      let density =
        if Ident.tvar_equal z z2 then density else rename z2 z density
      in
      Some (z, lo, hi, density, body)
  | _ -> None

let is_binder t =
  Option.is_some (let_sup t)
  || Option.is_some (let_inf t)
  || Option.is_some (let_rnd t)

let rec term_mentions t =
  match t with
  | Term.Var _ -> false
  | FunApp (_, _, _) when is_binder t -> true
  | FunApp (T_bool.Formula phi, [], _) -> formula_mentions phi
  | FunApp (_, ts, _) -> List.exists ts ~f:term_mentions
  | LetTerm (_, _, t1, t2, _) -> term_mentions t1 || term_mentions t2

and formula_mentions phi =
  let found = (* global-ok: local to one call *) ref false in
  ignore
    (Formula.map_term phi ~f:(fun t ->
         if is_binder t then found := true;
         t));
  !found

(* ---- Reading a discrete draw as the finite weighted sum it denotes ----

   [rnd u in [lo, hi] ~ p. F] denotes the integral of [F * p] over [u] in
   [lo, hi].  When [lo] and [hi] are constants with [lo < hi], the density
   [p] is a constant, and [u] occurs in [F] only in comparisons [u op c] (or
   [c op u]) with constants [c] (op one of [<=], [<], [>=], [>], [=], [!=]),
   the constants [c] inside [(lo, hi)] cut [[lo, hi]] into intervals
   [(a_{i-1}, a_i)] on whose interior every such comparison has one truth
   value; as [u] occurs nowhere else, [F] is, on that interior, the term
   [F_i] obtained by deciding each comparison at any interior point (the
   midpoint is used).  The cut points form a null set, so the integral is
   exactly [sum_i p * (a_i - a_{i-1}) * F_i], whatever the interpretation of
   the function symbols [F] calls: the rewrite replaces each equation's
   right-hand side by the same function of the function variables, so the
   equations define the same monotone operator, the same least and greatest
   fixpoints, and every query keeps its truth value.  This is the k-way
   probabilistic choice [p_1 : C_1 + ... + p_k : C_k] that generators write
   as [rnd u in [0, 1]. if u <= a_1 then C_1 else if u <= a_2 then ...].

   A draw of any other shape (a density that depends on [u], an interval
   with a non-constant end, [u] used as a value or compared with a
   non-constant) has no finite form and is left as it is; [discretise_term]
   returns, beside the rewritten term, one reason per binder it left, for
   the caller's refusal.  [sup] and [inf] are never rewritten: an extremum
   over a continuum of choices has no finite form either. *)

(* [const_q t]: the value of a ground arithmetic constant term, if [t] is one
   built from numerals and the field operations (a zero divisor: [None]) *)
let rec const_q t =
  let bin f a b =
    match (const_q a, const_q b) with Some a, Some b -> f a b | _ -> None
  in
  match t with
  | Term.FunApp (T_real.Real q, [], _) -> Some q
  | FunApp (T_int.Int n, [], _) -> Some (Q.of_bigint n)
  | FunApp ((T_real.RNeg | T_int.Neg | T_num.NNeg _), [ a ], _) ->
      Option.map (const_q a) ~f:Q.neg
  | FunApp (T_irb.IntToReal, [ a ], _) -> const_q a
  | FunApp ((T_real.RAdd | T_int.Add | T_num.NAdd _), [ a; b ], _) ->
      bin (fun a b -> Some (Q.add a b)) a b
  | FunApp ((T_real.RSub | T_int.Sub | T_num.NSub _), [ a; b ], _) ->
      bin (fun a b -> Some (Q.sub a b)) a b
  | FunApp ((T_real.RMul | T_int.Mul | T_num.NMul _), [ a; b ], _) ->
      bin (fun a b -> Some (Q.mul a b)) a b
  | FunApp ((T_real.RDiv | T_num.NDiv _), [ a; b ], _) ->
      (* an integer division ([T_int.Div]) rounds and is not read here *)
      bin (fun a b -> if Q.equal b Q.zero then None else Some (Q.div a b)) a b
  | _ -> None

(* the order relation an arithmetic comparison symbol denotes *)
let compare_of_psym = function
  | T_real.RLeq | T_int.Leq | T_num.NLeq _ -> Some Q.leq
  | T_real.RLt | T_int.Lt | T_num.NLt _ -> Some Q.lt
  | T_real.RGeq | T_int.Geq | T_num.NGeq _ -> Some Q.geq
  | T_real.RGt | T_int.Gt | T_num.NGt _ -> Some Q.gt
  | T_bool.Eq -> Some Q.equal
  | T_bool.Neq -> Some (fun a b -> not (Q.equal a b))
  | _ -> None

exception Not_discrete of string

let is_the_var u = function
  | Term.Var (x, _, _) -> Ident.tvar_equal x u
  | _ -> false

(* [threshold u atom]: for an atom [u op c] or [c op u] with [c] constant,
   [Some (c, decide)] where [decide v] is the atom's truth at [u = v];
   [None] when [atom] does not mention [u]; [Not_discrete] otherwise *)
let threshold u atom =
  if not (Set.mem (Atom.tvs_of atom) u) then None
  else
    let fail () =
      raise
        (Not_discrete
           (sprintf
              "the draw %s is compared other than with a constant, in %s (a \
               state-dependent or continuous draw)"
              (Ident.name_of_tvar u) (Atom.str_of atom)))
    in
    match atom with
    | Atom.App (Predicate.Psym psym, [ l; r ], _) -> (
        match compare_of_psym psym with
        | None -> fail ()
        | Some cmp ->
            if is_the_var u l then
              match const_q r with
              | Some c -> Some (c, fun v -> cmp v c)
              | None -> fail ()
            else if is_the_var u r then
              match const_q l with
              | Some c -> Some (c, fun v -> cmp c v)
              | None -> fail ()
            else fail ())
    | _ -> fail ()

let atoms_of_term t =
  let acc = (* global-ok: local to one call *) ref [] in
  let rec go = function
    | Term.Var _ -> ()
    | FunApp (T_bool.Formula phi, [], _) ->
        ignore
          (Formula.map_atom phi ~f:(fun atom ->
               acc := atom :: !acc;
               (match atom with
               | Atom.App (_, args, _) -> List.iter args ~f:go
               | _ -> ());
               Formula.mk_atom atom))
    | FunApp (_, ts, _) -> List.iter ts ~f:go
    | LetTerm (_, _, t1, t2, _) ->
        go t1;
        go t2
  in
  go t;
  !acc

(* [at_point u v body]: [body] with every comparison on [u] decided at
   [u = v] and every [if] whose condition became [true] or [false] reduced;
   [Not_discrete] if [u] occurs other than in such a comparison *)
let at_point u v body =
  let decide_atoms phi =
    Evaluator.simplify
    @@ Formula.map_atom phi ~f:(fun atom ->
        match threshold u atom with
        | None -> Formula.mk_atom atom
        | Some (_, decide) ->
            if decide v then Formula.mk_true () else Formula.mk_false ())
  in
  let rec go t =
    match t with
    | Term.Var (x, _, _) ->
        if Ident.tvar_equal x u then
          raise
            (Not_discrete
               (sprintf "the draw %s is used as a value (a continuous draw)"
                  (Ident.name_of_tvar u)))
        else t
    | FunApp (T_bool.Formula phi, [], info) ->
        if Set.mem (Formula.tvs_of phi) u then
          T_bool.of_formula ~info (decide_atoms phi)
        else t
    | FunApp (T_bool.IfThenElse, [ c; a; b ], info) -> (
        match go c with
        | FunApp (T_bool.Formula phi, [], _) when Formula.is_true phi -> go a
        | FunApp (T_bool.Formula phi, [], _) when Formula.is_false phi -> go b
        | c' -> T_bool.mk_if_then_else ~info c' (go a) (go b))
    | FunApp (sym, ts, info) ->
        if List.exists ts ~f:(fun t -> Set.mem (Term.tvs_of t) u) then
          Term.mk_fsym_app ~info sym (List.map ts ~f:go)
        else t
    | LetTerm (x, s, t1, t2, info) ->
        if Set.mem (Term.tvs_of t) u then
          Term.mk_let_term ~info x s (go t1) (go t2)
        else t
  in
  go body

(* [discretise_rnd t]: [Ok sum] when [t] is a discrete draw (above), [sum]
   its finite weighted sum; [Error why] otherwise *)
let discretise_rnd (u, lo, hi, density, body) =
  try
    let lo_q, hi_q =
      match (const_q lo, const_q hi) with
      | Some l, Some h when Q.lt l h -> (l, h)
      | _ ->
          raise
            (Not_discrete
               (sprintf
                  "the draw %s ranges over [%s, %s], not a constant interval \
                   of positive length"
                  (Ident.name_of_tvar u) (Term.str_of lo) (Term.str_of hi)))
    in
    let dens =
      match const_q density with
      | Some d when not (Set.mem (Term.tvs_of density) u) -> d
      | _ ->
          raise
            (Not_discrete
               (sprintf
                  "the draw %s has the non-constant density %s (a continuous \
                   draw)"
                  (Ident.name_of_tvar u) (Term.str_of density)))
    in
    let cuts =
      List.filter_map (atoms_of_term body) ~f:(threshold u)
      |> List.map ~f:fst
      |> List.filter ~f:(fun c -> Q.lt lo_q c && Q.lt c hi_q)
      |> List.dedup_and_sort ~compare:Q.compare
    in
    let points = (lo_q :: cuts) @ [ hi_q ] in
    let pieces =
      List.filter_map
        (List.zip_exn (List.drop_last_exn points) (List.tl_exn points))
        ~f:(fun (a, b) ->
          let w = Q.mul dens (Q.sub b a) in
          let f = at_point u (Q.div (Q.add a b) (Q.of_int 2)) body in
          match f with
          | FunApp (T_real.Real q, [], _) when Q.equal q Q.zero -> None
          | _ when Q.equal w Q.zero -> None
          | _ when Q.equal w Q.one -> Some f
          | _ -> Some (T_real.mk_rmul (T_real.mk_real w) f))
    in
    Ok
      (match pieces with
      | [] -> T_real.mk_real Q.zero
      | p :: ps -> T_real.mk_rsum p ps)
  with Not_discrete why -> Error why

(* [to_unif (z, lo, hi, p, F)]: for constants [lo < hi], the draw
   [rnd z in [lo, hi] ~ p. F] as the integral over the unit interval it
   equals by the change of variables [z = lo + (hi - lo) r] (an affine
   bijection of [0, 1] onto [lo, hi] with Jacobian [hi - lo]):
   [unif r. (hi - lo) * p[z := lo + (hi - lo) r] * F[z := lo + (hi - lo) r]].
   Exact for every integrand.  Whether the integral has a closed form (a
   piecewise polynomial in [r] with guards linear in [r]) is [Unif.integrate]'s
   question, asked after the templates are substituted, and refused there with
   its reason otherwise.  [None] when an end is not a constant or
   [lo >= hi]. *)
let to_unif (z, lo, hi, density, body) =
  match (const_q lo, const_q hi) with
  | Some l, Some h when Q.lt l h ->
      let len = T_real.mk_real (Q.sub h l) in
      let at =
        Map.Poly.singleton z
          (T_real.mk_radd (T_real.mk_real l)
             (T_real.mk_rmul len (Term.mk_var z T_real.SReal)))
      in
      Some
        (Unif.mk z
           (T_real.mk_rmul len
              (T_real.mk_rmul (Term.subst at density) (Term.subst at body))))
  | _ -> None

(* [discretise_term t]: [t] with every draw replaced, innermost first, by its
   finite weighted sum when it is discrete (above), else by the integral over
   the unit interval it equals when its interval is constant ([to_unif]), and
   the reasons for the binders left ([sup], and draws over a non-constant
   interval).  Exact in both cases: each equation keeps its operator. *)
let discretise_term t =
  let why = (* global-ok: local to one call *) ref [] in
  let rec go t =
    match t with
    | Term.Var _ -> t
    | FunApp (_, _, _) when Option.is_some (let_sup t) ->
        let z, body = Option.value_exn (let_sup t) in
        why :=
          sprintf
            "[sup %s. ...] is a supremum over a continuum of choices, read \
             only for an upper bound of a system of least fixpoints whose \
             annotations and domains do not mention it"
            (Ident.name_of_tvar z)
          :: !why;
        mk_sup z (go body)
    | FunApp (_, _, _) when Option.is_some (let_inf t) ->
        let z, lo, hi, body = Option.value_exn (let_inf t) in
        why :=
          sprintf
            "[inf %s in [...]. ...] is an infimum over a continuum of \
             choices, read only for a system of least fixpoints: by a \
             witness against an upper bound, and with the choice opened \
             universally against a lower bound"
            (Ident.name_of_tvar z)
          :: !why;
        mk_inf z lo hi (go body)
    | FunApp (_, _, _) when Option.is_some (let_rnd t) -> (
        let z, lo, hi, density, body = Option.value_exn (let_rnd t) in
        let body = go body in
        match discretise_rnd (z, lo, hi, density, body) with
        | Ok sum -> sum
        | Error reason -> (
            match to_unif (z, lo, hi, density, body) with
            | Some integral -> integral
            | None ->
                why := reason :: !why;
                mk_rnd ~density z lo hi body))
    | FunApp (sym, ts, info) -> Term.mk_fsym_app ~info sym (List.map ts ~f:go)
    | LetTerm (x, s, t1, t2, info) -> Term.mk_let_term ~info x s (go t1) (go t2)
  in
  let t' = go t in
  (t', List.rev !why)
