(* Sampling binders of QFL with distributions given by their moments:
   [draw z ~ D. F] denotes the expected value of [F] for [z] drawn from [D],
   one of
   - [geometric(p)]: on the naturals, [P(z = k) = p (1-p)^k], [0 < p <= 1];
   - [poisson(l)]: on the naturals, mean [l > 0];
   - [normal(m, s)]: the normal distribution of mean [m] and variance [s^2]
     (standard deviation [|s|]; [s = 0] is the point mass at [m]);
   - [normal_var(m, v)]: the normal distribution of mean [m] and variance
     [max(v, 0)] (so a variance that is irrational as a deviation, e.g. 2,
     is written exactly, and a variance that is a term is total);
   - [exponential(l)]: on [0, inf), density [l e^(-l z)], rate [l > 0];
   - [beta(a, b)]: on [0, 1], density proportional to [z^(a-1) (1-z)^(b-1)],
     [a, b > 0];
   - [chi_squared(k)]: on [0, inf), [k > 0] degrees of freedom;
   - [laplace(m, b)]: on the reals, density [e^(-|z-m|/|b|) / (2|b|)]
     ([b = 0] is the point mass at [m]);
   - [rayleigh(s)]: on [0, inf), density [z e^(-z^2/(2 s^2)) / s^2]
     ([s = 0] is the point mass at 0).
   Parameters of [geometric], [poisson], [exponential], [beta] and
   [chi_squared] are rational constants; those of [normal], [normal_var],
   [laplace] and [rayleigh] may be any terms free of [z] (they are outside the
   binder), and every value of them denotes a probability measure, by the
   absolute value and the clamp above.  Values are in [0, inf], as everywhere
   in QFL; an expectation against a probability measure preserves the order
   and the suprema of directed sets, so the fixpoint semantics is unchanged.

   Representation, as for [unif r. F] (module [Unif]): an application of a
   function symbol whose name is reserved by the reader ([draw_] followed by
   the distribution's name) to an array lambda binding [z], followed by the
   distribution's parameters.  [z] is renamed apart when the term is built.

   Nothing downstream of the bound checker knows these symbols: [integrate]
   replaces each by its closed form, exactly, and refuses when it cannot.  The
   closed forms (each is the expectation it replaces, for every state):
   - the integrand is read as a piecewise polynomial in [z] ([Unif.to_pw]);
   - with no guard on [z]: [E[sum c_n z^n] = sum c_n E[z^n]], with the moments
     geometric: [E[z^0] = 1], [E[z^n] = (q/p) sum_{j<n} C(n,j) E[z^j]] for
       [q = 1 - p] (shift the sum: [E[f(z)] = p f(0) + q E[f(z+1)]]);
     Poisson: [E[z^n] = sum_{j<=n} S(n,j) l^j] (Stirling numbers of the second
       kind; Touchard's formula);
     normal of variance [v]: [E[(m + sqrt(v) Z)^n] = sum_j C(n,2j) m^(n-2j)
       v^j (2j-1)!!], a polynomial in [m] and [v], so no square root is taken;
     exponential: [E[z^n] = n! / l^n];
     beta: [E[z^n] = prod_{r<n} (a + r) / (a + b + r)];
     chi-squared: [E[z^n] = prod_{i<n} (k + 2i)];
     Laplace: [E[(m + b L)^n] = sum_j C(n,2j) m^(n-2j) b^(2j) (2j)!];
     Rayleigh, even [n = 2j]: [E[z^n] = 2^j s^(2j) j!]; an odd moment is
       [s^n sqrt(pi/2) n!!], irrational, and a polynomial with an odd
       power of a Rayleigh sample is refused rather than rounded;
   - for the geometric, a guard [alpha + beta z >= 0] with [beta] a non-zero
     rational and [alpha] a rational constant splits the support at an integer;
     the sum over [{k >= a}] is [q^a E[f(z + a)]], over [{a <= k < b}] the
     difference of two such tails;
   - everything else is refused: a parameter that is not a rational constant
     where one is required, a guard on any sample but a geometric one (the
     sum or integral of a piece is then not a rational function of the
     parameters: [e^-l], the normal or beta CDF, ...), a guard of a geometric
     sample whose threshold depends on the state (its tail is then
     [q^(c - x)], exponential in the state), and whatever [Unif.to_pw]
     refuses.
   Every moment of these distributions is finite (each has a bounded support
   or tails decaying exponentially or faster), so each sum converges. *)
open Core
open Common.Ext
open Ast
open Ast.LogicOld

type dist =
  | Geometric of Q.t
  | Poisson of Q.t
  | Normal of Term.t * Term.t
      (** mean and variance; the variance term is non-negative wherever this
          constructor is built ([s * s], a non-negative constant, or the
          clamped branch of [normal_var]) *)
  | Exponential of Q.t
  | Beta of Q.t * Q.t
  | ChiSquared of Q.t
  | Laplace of Term.t * Term.t
  | Rayleigh of Term.t

let names =
  [
    "geometric";
    "poisson";
    "normal";
    "normal_var";
    "exponential";
    "beta";
    "chi_squared";
    "laplace";
    "rayleigh";
  ]

let arity = function
  | "normal" | "normal_var" | "beta" | "laplace" -> 2
  | _ -> 1

(* the distributions whose samples are naturals, and may be assigned to an
   integer variable *)
let is_discrete = function "geometric" | "poisson" -> true | _ -> false
let symbol name = Ident.Tvar ("draw_" ^ name)

(* the distribution's name in a message, as it is written in prose *)
let display = function
  | "poisson" -> "Poisson"
  | "normal" | "normal_var" -> "normal"
  | "laplace" -> "Laplace"
  | "rayleigh" -> "Rayleigh"
  | "chi_squared" -> "chi-squared"
  | name -> name
let lambda_sort = T_array.SArray (T_real.SReal, T_real.SReal)
let refuse fmt = Printf.ksprintf (fun s -> Common.Refusal.refuse "%s" s) fmt

(* [range name zt]: formulas that hold of every value a sample of [name] takes
   ([zt] the sample); a superset of the support, so a condition asked for
   every [z] satisfying them is asked for every sample, and more.  This is the
   one place that says what a draw ranges over. *)
let range name zt =
  let zero =
    if Term.is_int_sort (Term.sort_of zt) then T_int.zero () else T_real.rzero ()
  in
  match name with
  | "geometric" | "poisson" | "exponential" | "chi_squared" | "rayleigh" ->
      [ Formula.geq zt zero ]
  | "beta" -> [ Formula.geq zt zero; Formula.leq zt (T_real.rone ()) ]
  | _ -> []

(* [mk ?sort dist_name params z body]: [draw z ~ dist_name(params). body],
   [z] renamed apart from every variable of [body] and of sort [sort] (real
   by default).  Refuses an unknown distribution, a wrong number of
   parameters, and a sort other than real, or int for a discrete distribution
   (the geometric and the Poisson): a continuous sample is not an integer. *)
let mk ?(sort = T_real.SReal) dist_name params z body =
  if not (List.mem names dist_name ~equal:String.equal) then
    refuse "unknown distribution %s (known: %s)" dist_name
      (String.concat ~sep:", " names);
  if
    not
      (Term.is_real_sort sort
      || (Term.is_int_sort sort && is_discrete dist_name))
  then
    refuse "a sample of %s cannot be of sort %s" dist_name
      (Term.str_of_sort sort);
  let arity = arity dist_name in
  if List.length params <> arity then
    refuse "the distribution %s takes %d parameter(s), %d given" dist_name arity
      (List.length params);
  let z' =
    Ident.mk_fresh_tvar_avoiding
      ~prefix:("draw_" ^ Ident.name_of_tvar z ^ "_")
      ~taken:(fun v -> Set.mem (Term.tvs_of body) v)
      ()
  in
  let body =
    Term.subst (Map.Poly.singleton z (Term.mk_var z' sort)) body
  in
  Term.mk_fvar_app (symbol dist_name)
    (T_array.SArray (sort, T_real.SReal)
    :: List.map params ~f:(fun _ -> T_real.SReal))
    T_real.SReal
    (T_array.mk_lambda (z', sort) T_real.SReal body :: params)

(* [let_draw t]: [Some (dist_name, params, z, body)] when [t] is a draw *)
let let_draw = function
  | Term.FunApp (FVar (Ident.Tvar f, _, _), lam :: params, _)
    when String.is_prefix f ~prefix:"draw_"
         && List.mem names
              (String.chop_prefix_exn f ~prefix:"draw_")
              ~equal:String.equal -> (
      match lam with
      | Term.FunApp (T_array.ALambda ((z, _), _), [ body ], _) ->
          Some (String.chop_prefix_exn f ~prefix:"draw_", params, z, body)
      | _ -> None)
  | _ -> None

let is_draw t = Option.is_some (let_draw t)

(* [let_sample t]: [Some (z, range, body)] when [t] is a sampling binder,
   [unif z. body] or [draw z ~ D. body], with [range] formulas that hold of
   every value of [z] the binder can take: [0 <= z <= 1] for [unif], and
   [range D] for a draw.  A walk that follows the successors of a state goes
   through every binder this way. *)
let let_sample t =
  match Unif.let_unif t with
  | Some (r, body) ->
      let rt = Term.mk_var r T_real.SReal in
      Some
        ( r,
          [ Formula.geq rt (T_real.rzero ()); Formula.leq rt (T_real.rone ()) ],
          body )
  | None -> (
      match (let_draw t, t) with
      | ( Some (name, _, z, body),
          Term.FunApp (_, FunApp (T_array.ALambda ((_, sz), _), _, _) :: _, _) )
        ->
          Some (z, range name (Term.mk_var z sz), body)
      | _ -> None)

(* [map_sample_body t ~f]: the sampling binder [t] with its body replaced by
   [f body], everything else (the distribution, its parameters, the bound
   variable) kept; [t] itself when it is not a sampling binder *)
let map_sample_body t ~f =
  match t with
  | Term.FunApp (sym, FunApp (lam, [ body ], linfo) :: params, info)
    when Option.is_some (let_sample t) ->
      Term.mk_fsym_app ~info sym
        (Term.mk_fsym_app ~info:linfo lam [ f body ] :: params)
  | _ -> t

let str_of dist_name params z body =
  sprintf "draw %s ~ %s(%s). %s" (Ident.name_of_tvar z) dist_name
    (String.concat_map_list ~sep:", " params ~f:Term.str_of)
    (Term.str_of body)

let rational what t =
  match Unif.constant_of t with
  | Some q -> q
  | None -> refuse "the %s %s is not a rational constant" what (Term.str_of t)

let positive what name q =
  if Q.(q <= zero) then
    refuse "%s: the %s %s must be positive" name what (Q.to_string q);
  q

(* [dist_of dist_name params]: the distribution, with [normal_var]'s clamp not
   yet applied (see [expect_poly_of]); refuses a parameter outside the
   distribution's range where it must be a constant *)
type param_dist = Dist of dist | NormalVar of Term.t * Term.t

let dist_of dist_name params =
  match (dist_name, params) with
  | "geometric", [ p ] ->
      let p = rational "parameter p of geometric" p in
      if Q.(p <= zero || p > one) then
        refuse "geometric(%s): p must lie in (0, 1]" (Q.to_string p);
      Dist (Geometric p)
  | "poisson", [ l ] ->
      Dist (Poisson (positive "mean" "poisson" (rational "mean of poisson" l)))
  | "normal", [ m; s ] ->
      let v =
        match Unif.constant_of s with
        | Some q -> T_real.mk_real (Q.mul q q)
        | None -> T_real.mk_rmul s s
      in
      Dist (Normal (m, v))
  | "normal_var", [ m; v ] -> (
      match Unif.constant_of v with
      | Some q when Q.(q < zero) ->
          refuse "normal_var: the variance %s is negative" (Q.to_string q)
      | Some q -> Dist (Normal (m, T_real.mk_real q))
      | None -> NormalVar (m, v))
  | "exponential", [ l ] ->
      Dist
        (Exponential
           (positive "rate" "exponential" (rational "rate of exponential" l)))
  | "beta", [ a; b ] ->
      Dist
        (Beta
           ( positive "parameter a" "beta" (rational "parameter a of beta" a),
             positive "parameter b" "beta" (rational "parameter b of beta" b) ))
  | "chi_squared", [ k ] ->
      Dist
        (ChiSquared
           (positive "degrees of freedom" "chi_squared"
              (rational "degrees of freedom of chi_squared" k)))
  | "laplace", [ m; b ] -> Dist (Laplace (m, b))
  | "rayleigh", [ s ] -> Dist (Rayleigh s)
  | _ -> refuse "malformed distribution %s" dist_name

(* whether [dist_name(params)] is read as a probability distribution with
   constant parameters inside its range (what a fragment that needs total
   mass one and constant parameters asks) *)
let constant_probability dist_name params =
  List.for_all params ~f:(fun t -> Option.is_some (Unif.constant_of t))
  &&
  match dist_of dist_name params with
  | _ -> true
  | exception Common.Refusal.Refused _ -> false

let rec qpow (b : Q.t) n = if n <= 0 then Q.one else Q.mul b (qpow b (n - 1))

let rec binom n k =
  if k < 0 || k > n then Q.zero
  else if k = 0 || k = n then Q.one
  else Q.add (binom (n - 1) (k - 1)) (binom (n - 1) k)

(* the moments E[z^0..z^d] as rationals (geometric, Poisson) *)
let geometric_moments p d =
  let q = Q.(one - p) in
  let m = Array.create ~len:(d + 1) Q.zero in
  m.(0) <- Q.one;
  for n = 1 to d do
    let s = ref Q.zero in
    for j = 0 to n - 1 do
      s := Q.add !s (Q.mul (binom n j) m.(j))
    done;
    m.(n) <- Q.mul (Q.div q p) !s
  done;
  m

let poisson_moments l d =
  (* Stirling numbers of the second kind S(n, j) *)
  let st = Array.make_matrix ~dimx:(d + 1) ~dimy:(d + 1) Q.zero in
  st.(0).(0) <- Q.one;
  for n = 1 to d do
    for j = 1 to n do
      st.(n).(j) <- Q.add (Q.mul (Q.of_int j) st.(n - 1).(j)) st.(n - 1).(j - 1)
    done
  done;
  Array.init (d + 1) ~f:(fun n ->
      let s = ref Q.zero in
      for j = 0 to n do
        s := Q.add !s (Q.mul st.(n).(j) (qpow l j))
      done;
      !s)

let rec dfact n = if n <= 1 then Q.one else Q.mul (Q.of_int n) (dfact (n - 2))
let rec fact n = if n <= 1 then Q.one else Q.mul (Q.of_int n) (fact (n - 1))

(* [rational_moments dist d]: E[z^0..z^d] as rationals, for the distributions
   whose parameters are rational constants *)
let rational_moments dist d =
  match dist with
  | Geometric p -> Some (geometric_moments p d)
  | Poisson l -> Some (poisson_moments l d)
  | Exponential l ->
      (* int_0^inf z^n l e^(-l z) dz = n! / l^n *)
      Some (Array.init (d + 1) ~f:(fun n -> Q.div (fact n) (qpow l n)))
  | Beta (a, b) ->
      (* B(a + n, b) / B(a, b) = prod_{r<n} (a + r) / (a + b + r) *)
      Some
        (Array.init (d + 1) ~f:(fun n ->
             List.fold (List.init n ~f:Fn.id) ~init:Q.one ~f:(fun acc r ->
                 let r = Q.of_int r in
                 Q.mul acc Q.((a + r) / (a + b + r)))))
  | ChiSquared k ->
      (* 2^n Gamma(n + k/2) / Gamma(k/2) = prod_{i<n} (k + 2i) *)
      Some
        (Array.init (d + 1) ~f:(fun n ->
             List.fold (List.init n ~f:Fn.id) ~init:Q.one ~f:(fun acc i ->
                 Q.mul acc (Q.add k (Q.of_int (2 * i))))))
  | Normal _ | Laplace _ | Rayleigh _ -> None

(* [expect_poly dist coeffs]: E[sum_n coeffs.(n) z^n] for a guard-free
   polynomial with coefficients free of [z] *)
let expect_poly dist coeffs =
  let d = List.length coeffs - 1 in
  let sum = List.fold ~init:(T_real.rzero ()) ~f:T_real.mk_radd in
  match rational_moments dist (max d 0) with
  | Some m ->
      List.foldi coeffs ~init:(T_real.rzero ()) ~f:(fun n acc c ->
          T_real.mk_radd acc (T_real.mk_rmul (T_real.mk_real m.(n)) c))
  | None -> (
      match dist with
      | Normal (mu, v) ->
          (* E[(mu + sqrt(v) Z)^n] = sum_j C(n,2j) mu^(n-2j) v^j (2j-1)!! *)
          List.foldi coeffs ~init:(T_real.rzero ()) ~f:(fun n acc c ->
              let mom =
                List.init
                  ((n / 2) + 1)
                  ~f:(fun j ->
                    T_real.mk_rmul
                      (T_real.mk_rmul
                         (T_real.mk_real
                            (Q.mul (binom n (2 * j)) (dfact ((2 * j) - 1))))
                         (Unif.power v j))
                      (Unif.power mu (n - (2 * j))))
                |> sum
              in
              T_real.mk_radd acc (T_real.mk_rmul c mom))
      | Laplace (mu, b) ->
          (* the central moments of Laplace(mu, |b|): E[(z - mu)^(2j)] =
             (2j)! b^(2j), odd ones 0 *)
          List.foldi coeffs ~init:(T_real.rzero ()) ~f:(fun n acc c ->
              let mom =
                List.init
                  ((n / 2) + 1)
                  ~f:(fun j ->
                    T_real.mk_rmul
                      (T_real.mk_rmul
                         (T_real.mk_real
                            (Q.mul (binom n (2 * j)) (fact (2 * j))))
                         (Unif.power b (2 * j)))
                      (Unif.power mu (n - (2 * j))))
                |> sum
              in
              T_real.mk_radd acc (T_real.mk_rmul c mom))
      | Rayleigh s ->
          (* E[z^(2j)] = 2^j s^(2j) j!; an odd moment is s^n sqrt(pi/2) n!!,
             irrational, so a non-zero odd coefficient is refused *)
          List.foldi coeffs ~init:(T_real.rzero ()) ~f:(fun n acc c ->
              if n % 2 = 1 then (
                match Unif.constant_of c with
                | Some q when Q.equal q Q.zero -> acc
                | _ ->
                    refuse
                      "the expectation of z^%d for a Rayleigh sample z is \
                       s^%d sqrt(pi/2) %d!!, irrational; it is not rounded \
                       (coefficient %s)"
                      n n n (Term.str_of c))
              else
                let j = n / 2 in
                T_real.mk_radd acc
                  (T_real.mk_rmul c
                     (T_real.mk_rmul
                        (T_real.mk_real (Q.mul (qpow (Q.of_int 2) j) (fact j)))
                        (Unif.power s n))))
      | Geometric _ | Poisson _ | Exponential _ | Beta _ | ChiSquared _ ->
          assert false (* answered by [rational_moments] *))

(* [shift coeffs a]: the coefficients of [f(z + a)] for an integer [a] *)
let shift coeffs a =
  let d = List.length coeffs - 1 in
  List.init (d + 1) ~f:(fun j ->
      List.foldi coeffs ~init:(T_real.rzero ()) ~f:(fun n acc c ->
          if n < j then acc
          else
            T_real.mk_radd acc
              (T_real.mk_rmul
                 (T_real.mk_real
                    (Q.mul (binom n j) (qpow (Q.of_int a) (n - j))))
                 c)))

(* [geo_tail p coeffs a]: sum over k >= a of p q^k f(k), = q^a E[f(z + a)] *)
let geo_tail p coeffs a =
  let q = Q.(one - p) in
  T_real.mk_rmul
    (T_real.mk_real (qpow q a))
    (expect_poly (Geometric p) (shift coeffs a))

(* [geo_sum z body p pw lo hi]: the sum over the integers k in [lo, hi) (hi =
   None: unbounded) of p q^k pw(k), for [lo >= 0] *)
let rec geo_sum z body p pw lo hi =
  match pw with
  | Unif.Poly c -> (
      match hi with
      | None -> geo_tail p c lo
      | Some h when h <= lo -> T_real.rzero ()
      | Some h -> T_real.mk_rsub (geo_tail p c lo) (geo_tail p c h))
  | Unif.Ite (c, a, b) when not (Set.mem (Formula.tvs_of c) z) ->
      T_bool.mk_if_then_else (T_bool.of_formula c) (geo_sum z body p a lo hi)
        (geo_sum z body p b lo hi)
  | Unif.Ite (c, a, b) -> (
      let open Formula in
      match c with
      | UnaryOp (Not, c, _) -> geo_sum z body p (Unif.Ite (c, b, a)) lo hi
      | BinaryOp (And, c1, c2, _) ->
          geo_sum z body p (Unif.Ite (c1, Unif.Ite (c2, a, b), b)) lo hi
      | BinaryOp (Or, c1, c2, _) ->
          geo_sum z body p (Unif.Ite (c1, a, Unif.Ite (c2, a, b))) lo hi
      | Atom (Atom.App (Predicate.Psym psym, [ t1; t2 ], _), _) ->
          (* the guard as [d >= 0] or [d > 0], [d = alpha + beta z]; over the
             integers [d > 0] is [d >= 1] after scaling, so only the integer
             threshold matters *)
          let d, strict =
            match psym with
            | T_real.RGeq | T_num.NGeq _ -> (T_real.mk_rsub t1 t2, false)
            | T_real.RGt | T_num.NGt _ -> (T_real.mk_rsub t1 t2, true)
            | T_real.RLeq | T_num.NLeq _ -> (T_real.mk_rsub t2 t1, false)
            | T_real.RLt | T_num.NLt _ -> (T_real.mk_rsub t2 t1, true)
            | _ ->
                refuse
                  "the guard %s on the geometric sample %s is not an inequality"
                  (Formula.str_of c) (Ident.name_of_tvar z)
          in
          let alpha, beta = Unif.linear z body c d in
          let alpha =
            match Unif.constant_of alpha with
            | Some a -> a
            | None ->
                refuse
                  "the guard %s on the geometric sample %s has a threshold \
                   that depends on the state (its tail is exponential in the \
                   state)"
                  (Formula.str_of c) (Ident.name_of_tvar z)
          in
          if Q.equal beta Q.zero then
            let holds =
              if strict then Q.(alpha > zero) else Q.(alpha >= zero)
            in
            geo_sum z body p (if holds then a else b) lo hi
          else
            (* alpha + beta k >= 0 (or > 0) for integer k: k >= t (beta > 0) or
               k <= t (beta < 0) *)
            let s = Q.(neg alpha / beta) in
            let up = Q.(beta > zero) in
            let first_true =
              (* the least integer k with the guard true, when up *)
              let f = Z.cdiv (Q.num s) (Q.den s) in
              if strict && Q.equal (Q.of_bigint f) s then Z.(f + one) else f
            in
            let last_true =
              (* the greatest integer k with the guard true, when not up *)
              let f = Z.fdiv (Q.num s) (Q.den s) in
              if strict && Q.equal (Q.of_bigint f) s then Z.(f - one) else f
            in
            let clamp k = Int.max lo (Z.to_int k) in
            let cap k = match hi with None -> k | Some h -> Int.min h k in
            if up then
              let t = clamp first_true in
              T_real.mk_radd
                (geo_sum z body p b lo (Some (cap t)))
                (geo_sum z body p a t hi)
            else
              let t = clamp Z.(last_true + one) in
              T_real.mk_radd
                (geo_sum z body p a lo (Some (cap t)))
                (geo_sum z body p b t hi)
      | Atom (Atom.True _, _) -> geo_sum z body p a lo hi
      | Atom (Atom.False _, _) -> geo_sum z body p b lo hi
      | _ ->
          refuse
            "the guard %s on the geometric sample %s is not a Boolean \
             combination of inequalities"
            (Formula.str_of c) (Ident.name_of_tvar z))

let rec guard_free z = function
  | Unif.Poly _ -> true
  | Unif.Ite (c, a, b) ->
      (not (Set.mem (Formula.tvs_of c) z)) && guard_free z a && guard_free z b

(* [expect name pdist z body]: the closed form of the draw, [body] free of
   draws *)
let expect name pdist z body =
  let pw = Unif.to_pw z body body in
  let rec go dist = function
    | Unif.Poly c -> expect_poly dist c
    | Unif.Ite (c, a, b) ->
        T_bool.mk_if_then_else (T_bool.of_formula c) (go dist a) (go dist b)
  in
  let guard_free_or_refuse () =
    if not (guard_free z pw) then
      refuse
        "a guard on the %s sample %s is not integrated exactly (the sum or \
         integral of a piece is not a rational function of the parameters)"
        (display name) (Ident.name_of_tvar z)
  in
  Evaluator.simplify_term
  @@
  match pdist with
  | Dist (Geometric p) -> geo_sum z body p pw 0 None
  | Dist dist ->
      guard_free_or_refuse ();
      go dist pw
  | NormalVar (m, v) ->
      (* N(m, max(v, 0)): the variance is clamped where [v] is negative, so
         the closed form is split on the sign of [v] (a guard on the state,
         not on [z]) *)
      guard_free_or_refuse ();
      T_bool.mk_if_then_else
        (T_bool.of_formula (Formula.geq v (T_real.rzero ())))
        (go (Normal (m, v)) pw)
        (go (Normal (m, T_real.rzero ())) pw)

(* [integrate t]: every draw of [t], innermost first, replaced by its closed
   form; refuses as the header says *)
let integrate_node t =
  match let_draw t with
  | Some (name, params, z, body) -> expect name (dist_of name params) z body
  | None -> t

let integrate = Term.map_term true ~f:integrate_node

(* the rewrite of one node, as in [Unif.integrate_formula], since
   [Formula.map_term] applies it at every subterm already *)
let integrate_formula = Formula.map_term ~f:integrate_node

let rec term_mentions t =
  is_draw t
  ||
  match t with
  | Term.FunApp (_, ts, _) -> List.exists ts ~f:term_mentions
  | _ -> false

let formula_mentions phi = Set.exists (Formula.terms_of phi) ~f:term_mentions

(* whether a sampling binder ([unif] or [draw]) occurs *)
let sample_term_mentions t = Unif.term_mentions t || term_mentions t
let sample_formula_mentions phi = Unif.formula_mentions phi || formula_mentions phi
