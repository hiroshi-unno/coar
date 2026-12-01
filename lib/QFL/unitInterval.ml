(* QFL systems whose values lie in [0, 1], and their duals.

   The fragment.  A body is a *unit term*:
     U ::= q                          a rational constant with 0 <= q <= 1
         | X(t1, ..., tn)             an application of an equation's function
         | if g then U else U
         | unif r. U                  the integral over r uniform on [0, 1]
         | draw z ~ D. U              the expectation over z drawn from D, a
                                      geometric, Poisson or normal distribution
                                      ([Moments])
         | w1 * U1 + ... + wk * Uk + q
                                      wi > 0 and q >= 0 rational constants,
                                      w1 + ... + wk + q <= 1
         | max(U, ..., U) | min(U, ..., U)
   Every unit term maps functions into [0, 1] to a function into [0, 1], by
   induction: an expectation against a probability measure (the uniform one
   on [0, 1], or one of [Moments]'s distributions, each of total mass 1) of a
   function into [0, 1] is in [0, 1]; a convex-or-less combination of values in [0, 1] plus a constant
   that keeps the total mass at most 1 stays in [0, 1].  Without [max] and
   [min] a unit term is affine in the applied functions (a weighted sum of them
   plus a constant), which is the class for which a solution over measurable
   [0,1]-valued functions exists although those functions do not form a
   complete lattice (nested fixpoints are reached by countable iteration, and
   integration commutes with monotone limits of bounded functions).

   Not in the fragment, and refused with the reason: a weight or reward that
   depends on the state (the bound [0 <= w <= 1] cannot be read off the
   syntax), a subtraction or negation of a term that applies a function (the
   body would be antitone in it, so the equations need not have fixpoints in
   the usual sense), a product of two such terms, and any other symbol.

   The dual.  [x |-> 1 - x] is an order-reversing bijection of [0, 1] that
   commutes with integrals of probability kernels and with conditionals, so
   for an equation system E over [0,1]-valued functions the system E' with
     X' = 1 - X,  every body f replaced by  1 - f(1 - X'),  mu and nu swapped,
   has solution 1 - sol(E), equation by equation (each least fixpoint becomes a
   greatest one of the reflected function and vice versa, along the nesting).
   On unit terms the dual is computed symbolically:
     D(q) = 1 - q,   D(X t) = X t (the same name now denotes 1 - X),
     D(if g then a else b) = if g then D a else D b,
     D(unif r. a) = unif r. D a,   D(draw z ~ D. a) = draw z ~ D. D a
       (an expectation E against a probability measure has E[1 - f] = 1 - E[f]),
     D(sum wi * Ui + q) = sum wi * D(Ui) + (1 - sum wi - q),
     D(max us) = min (map D us),  D(min us) = max (map D us),
   and it is an involution on the fragment (the constants come back as
   1 - (1 - q) and 1 - s - (1 - s - q)).  A lower bound [X t >= b] of the dual
   is the upper bound [X t <= 1 - b] of the original, and conversely. *)
open Core
open Common.Ext
open Ast
open Ast.LogicOld

(* a unit term, with the pieces of the input it was read from kept so that it
   prints back the same way *)
type u =
  | Const of Q.t
  | App of Term.t  (** the application [X t], kept as read *)
  | Ite of Term.t * u * u  (** the Boolean condition term, as read *)
  | Integ of Ident.tvar * u  (** [unif r. u] *)
  | Draw of string * Term.t list * Ident.tvar * Sort.t * u
      (** [draw z ~ dist(params). u]: dist, params, z and its sort, body *)
  | Comb of (Q.t * u) list * Q.t  (** [sum wi * ui + q] *)
  | Opt of Ident.tvar * Sort.t list * u list
      (** [max]/[min] with its symbol's sorts *)

exception Not_unit of string

let not_unit fmt = ksprintf (fun s -> raise (Not_unit s)) fmt

(* the value of a closed arithmetic term made of literals, when it is one *)
let rec const_of = function
  | Term.FunApp (T_real.Real q, [], _) -> Some q
  | FunApp (T_int.Int n, [], _) -> Some (Q.of_bigint n)
  | FunApp (T_irb.IntToReal, [ a ], _) -> const_of a
  | FunApp ((T_real.RAdd | T_int.Add | T_num.NAdd _), [ a; b ], _) ->
      Option.map2 (const_of a) (const_of b) ~f:Q.add
  | FunApp ((T_real.RSub | T_int.Sub | T_num.NSub _), [ a; b ], _) ->
      Option.map2 (const_of a) (const_of b) ~f:Q.sub
  | FunApp ((T_real.RMul | T_int.Mul | T_num.NMul _), [ a; b ], _) ->
      Option.map2 (const_of a) (const_of b) ~f:Q.mul
  | FunApp ((T_real.RDiv | T_num.NDiv _), [ a; b ], _) -> (
      match (const_of a, const_of b) with
      | Some a, Some b when not (Q.equal b Q.zero) -> Some (Q.div a b)
      | _ -> None)
  | FunApp ((T_real.RNeg | T_int.Neg | T_num.NNeg _), [ a ], _) ->
      Option.map (const_of a) ~f:Q.neg
  | _ -> None

let in_unit q = Q.(geq q zero) && Q.(leq q one)

(* [pvars] are the equations' names: an application of anything else is not
   a function of the system *)
let rec of_term pvars t : u =
  match const_of t with
  | Some q ->
      if in_unit q then Const q
      else not_unit "the constant %s is outside [0, 1]" (Q.to_string q)
  | None -> (
      match t with
      | Term.FunApp (T_bool.IfThenElse, [ c; a; b ], _) ->
          Ite (c, of_term pvars a, of_term pvars b)
      | FunApp (FVar (Ident.Tvar "unif", _, _), _, _) -> (
          match Unif.let_unif t with
          | Some (r, body) -> Integ (r, of_term pvars body)
          | None -> not_unit "a malformed integral %s" (Term.str_of t))
      | FunApp
          ( FVar (Ident.Tvar f, _, _),
            FunApp (T_array.ALambda ((z, sz), _), [ body ], _) :: params,
            _ )
        when String.is_prefix f ~prefix:"draw_" && Moments.is_draw t ->
          let dist = String.chop_prefix_exn f ~prefix:"draw_" in
          (* the expectation is a probability measure's (the fragment's
             argument above needs total mass 1) only for constant parameters
             inside the distribution's range ([Moments.dist_of] says which) *)
          let ok = Moments.constant_probability dist params in
          if not ok then
            not_unit
              "the draw %s: its parameters are not constants of a probability \
               distribution"
              (Term.str_of t);
          Draw (dist, params, z, sz, of_term pvars body)
      | FunApp (FVar ((Ident.Tvar ("max" | "min") as op), sorts, _), args, _)
        when not (List.is_empty args) ->
          Opt (op, sorts, List.map args ~f:(of_term pvars))
      | FunApp (FVar (x, _, _), _, _) when Set.mem pvars x -> App t
      (* a nullary equation's function is read as a variable *)
      | Var (x, _, _) when Set.mem pvars x -> App t
      | FunApp (FVar (x, _, _), _, _) ->
          not_unit "%s is not a function of the system" (Ident.name_of_tvar x)
      | FunApp ((T_real.RAdd | T_num.NAdd _ | T_real.RMul | T_num.NMul _), _, _)
        ->
          comb_of pvars t
      | FunApp ((T_real.RSub | T_num.NSub _ | T_real.RNeg | T_num.NNeg _), _, _)
        ->
          not_unit
            "the subtraction or negation %s: a body must be monotone in the \
             functions it applies"
            (Term.str_of t)
      | _ -> not_unit "the term %s is not in the [0,1] fragment" (Term.str_of t)
      )

(* a sum of weighted summands; its total mass is checked here *)
and comb_of pvars t =
  let rec summands = function
    | Term.FunApp ((T_real.RAdd | T_num.NAdd _), [ a; b ], _) ->
        summands a @ summands b
    | t -> [ t ]
  in
  (* a summand: a constant (a product of constants included), or a constant
     weight times a unit term; a summand of weight 0 is dropped, since it
     contributes nothing whatever it multiplies *)
  let weighted s =
    match const_of s with
    | Some q -> `C q
    | None -> (
        match s with
        | Term.FunApp ((T_real.RMul | T_num.NMul _), [ a; b ], _) -> (
            match (const_of a, const_of b) with
            | Some w, _ when Q.equal w Q.zero -> `C Q.zero
            | _, Some w when Q.equal w Q.zero -> `C Q.zero
            | Some w, _ -> `W (w, of_term pvars b)
            | None, Some w -> `W (w, of_term pvars a)
            | None, None ->
                not_unit
                  "the product %s: a weight must be a constant (the fragment \
                   is affine)"
                  (Term.str_of s))
        | s -> `W (Q.one, of_term pvars s))
  in
  let parts = List.map (summands t) ~f:weighted in
  let ws =
    List.filter_map parts ~f:(function `W wu -> Some wu | `C _ -> None)
  in
  let q =
    List.fold parts ~init:Q.zero ~f:(fun acc -> function
      | `C c -> Q.add acc c
      | `W _ -> acc)
  in
  List.iter ws ~f:(fun (w, _) ->
      if Q.(leq w zero) then
        not_unit "the weight %s in %s is not positive" (Q.to_string w)
          (Term.str_of t));
  if Q.(lt q zero) then
    not_unit "the constant part of %s is negative" (Term.str_of t);
  let mass = List.fold ws ~init:q ~f:(fun acc (w, _) -> Q.add acc w) in
  if Q.(gt mass one) then
    not_unit "the weights and constant of %s sum to %s > 1" (Term.str_of t)
      (Q.to_string mass);
  Comb (ws, q)

let rec to_term = function
  | Const q -> T_real.mk_real q
  | App t -> t
  | Ite (c, a, b) -> T_bool.mk_if_then_else c (to_term a) (to_term b)
  | Integ (r, a) ->
      Term.mk_fvar_app Unif.name [ Unif.lambda_sort ] T_real.SReal
        [ T_array.mk_lambda (r, T_real.SReal) T_real.SReal (to_term a) ]
  | Draw (dist, params, z, sz, a) ->
      Term.mk_fvar_app (Moments.symbol dist)
        (T_array.SArray (sz, T_real.SReal)
        :: List.map params ~f:(fun _ -> T_real.SReal))
        T_real.SReal
        (T_array.mk_lambda (z, sz) T_real.SReal (to_term a) :: params)
  | Comb (ws, q) -> (
      let summands =
        List.map ws ~f:(fun (w, u) ->
            if Q.equal w Q.one then to_term u
            else T_real.mk_rmul (T_real.mk_real w) (to_term u))
        @ if Q.equal q Q.zero then [] else [ T_real.mk_real q ]
      in
      match summands with
      | [] -> T_real.rzero ()
      | s :: rest -> List.fold rest ~init:s ~f:T_real.mk_radd)
  | Opt (op, sorts, us) ->
      Term.mk_fvar_app op sorts T_real.SReal (List.map us ~f:to_term)

let rec dual = function
  | Const q -> Const (Q.sub Q.one q)
  | App t -> App t
  | Ite (c, a, b) -> Ite (c, dual a, dual b)
  | Integ (r, a) -> Integ (r, dual a)
  | Draw (dist, params, z, sz, a) -> Draw (dist, params, z, sz, dual a)
  | Comb (ws, q) ->
      let mass = List.fold ws ~init:Q.zero ~f:(fun acc (w, _) -> Q.add acc w) in
      Comb (List.map ws ~f:(fun (w, u) -> (w, dual u)), Q.(one - mass - q))
  | Opt (Ident.Tvar op, sorts, us) ->
      let op' = if String.equal op "max" then "min" else "max" in
      Opt (Ident.Tvar op', sorts, List.map us ~f:dual)

let rec is_affine = function
  | Const _ | App _ -> true
  | Ite (_, a, b) -> is_affine a && is_affine b
  | Integ (_, a) | Draw (_, _, _, _, a) -> is_affine a
  | Comb (ws, _) -> List.for_all ws ~f:(fun (_, u) -> is_affine u)
  | Opt _ -> false

let pvars_of (qfl : Problem.t) =
  Set.Poly.of_list @@ List.map qfl.preds ~f:(fun (p : Pred.t) -> p.name)

(* [check qfl]: [Ok ()] when every body is a unit term, [Error reason] naming
   the first equation that is not *)
let check (qfl : Problem.t) =
  let pvars = pvars_of qfl in
  List.fold_result qfl.preds ~init:() ~f:(fun () (pred : Pred.t) ->
      match of_term pvars pred.body with
      | _ -> Ok ()
      | exception Not_unit reason ->
          Error (sprintf "%s: %s" (Ident.name_of_tvar pred.name) reason))

(* whether every body is affine (no [max]/[min]); assumes [check] passed *)
let is_affine_system (qfl : Problem.t) =
  let pvars = pvars_of qfl in
  List.for_all qfl.preds ~f:(fun (pred : Pred.t) ->
      is_affine (of_term pvars pred.body))

let flip_kind = function
  | Predicate.Mu -> Predicate.Nu
  | Predicate.Nu -> Predicate.Mu
  | Predicate.MuOrNu -> Predicate.MuOrNu

(* [dual_preds qfl]: the dual equations, or [Error reason].  Each function [X]
   of the result denotes [1 - X] of the input; the nesting order is kept and
   every fixpoint flipped. *)
let dual_preds (qfl : Problem.t) : (Pred.t list, string) result =
  let pvars = pvars_of qfl in
  try
    Ok
      (List.map qfl.preds ~f:(fun (pred : Pred.t) ->
           if match pred.kind with Predicate.MuOrNu -> true | _ -> false then
             not_unit "%s: an undecided fixpoint has no dual"
               (Ident.name_of_tvar pred.name);
           let body =
             try to_term @@ dual @@ of_term pvars pred.body
             with Not_unit reason ->
               not_unit "%s: %s" (Ident.name_of_tvar pred.name) reason
           in
           (* a certificate bounds [X] from below, which says nothing of
              [1 - X] from below: it is not carried to the dual *)
           { pred with kind = flip_kind pred.kind; body; cert = None }))
  with Not_unit reason -> Error reason

(* [dual_problem qfl]: [dual_preds] with the query reflected: [X t >= b]
   becomes [X t <= 1 - b] and conversely, with the same strictness and
   antecedent.  Distribution queries have no reflection here and are refused. *)
let dual_problem (qfl : Problem.t) : (Problem.t, string) result =
  match dual_preds qfl with
  | Error reason -> Error reason
  | Ok preds -> (
      match qfl.query with
      | Problem.Check q ->
          let kind = match q.kind with Problem.LB -> Problem.UB | UB -> LB in
          let bound =
            match const_of q.bound with
            | Some b -> T_real.mk_real (Q.sub Q.one b)
            | None -> T_real.mk_rsub (T_real.rone ()) q.bound
          in
          Ok (Problem.make preds (Problem.Check { q with kind; bound }))
      | DistCheck _ -> Error "a distribution query has no dual bound query"
      | Finite _ -> Error "a finiteness query has no dual bound query")

(** {2 Total mass one}

    [to_mass_one qfl] rewrites a system of unit terms so that every body (every argument of a choice) is linear of
    total mass one, the class whose solution is the probability of a parity
    condition of a Markov chain and for which a parity progress measure proves
    the value 1 (the "adjust the total mass" construction of Kura's notes on
    QFL). Two nullary equations are added at the end, each only when a body
    refers to it: [T =nu T] (value 1, a run
    that reaches it stays in an accepting self-loop) and [R =mu R] (value 0, a
    rejecting self-loop). A constant [c] becomes [c * T + (1 - c) * R], and the
    mass a combination lacks ([1 - sum w - q]) goes to [R]. Each equation keeps
    its value: [T] and [R] solve to 1 and 0 whatever surrounds them, and
    substituting them gives back the original body. Why it matters: a ranking
    argument on a body that leaks mass to a constant proves only that the run
    leaves, not that the value is 1 ([X =mu 0.5 * X] has value 0 and the ranking
    [2]). A [max]/[min] is rewritten argument by argument: each argument
    keeps its value as above, so the choice keeps its value too (the system is
    then a game rather than a Markov chain, and the value is that of the
    scheduler the choice stands for). *)
let sink_accept = Ident.Tvar "Sink_accept"

let sink_reject = Ident.Tvar "Sink_reject"

let to_mass_one (qfl : Problem.t) : (Problem.t, string) result =
  let pvars = pvars_of qfl in
  let t_app = Term.mk_fvar_app sink_accept [] T_real.SReal [] in
  let r_app = Term.mk_fvar_app sink_reject [] T_real.SReal [] in
  (* which sinks a rewritten body refers to: only those are added, so a
     system that leaks no mass is returned with its own equations only *)
  let used_t = ref false and used_r = ref false in
  let sink_term (w, (u : u)) =
    (match u with
    | App t when phys_equal t t_app -> used_t := true
    | App t when phys_equal t r_app -> used_r := true
    | _ -> ());
    (w, u)
  in
  let consts c =
    List.map ~f:sink_term
    @@ List.filter
      [ (c, App t_app); (Q.sub Q.one c, App r_app) ]
      ~f:(fun (w, _) -> Q.(gt w zero))
  in
  let rec go = function
    | Const q -> Comb (consts q, Q.zero)
    | App t -> App t
    | Ite (c, a, b) -> Ite (c, go a, go b)
    | Integ (r, a) -> Integ (r, go a)
    | Draw (dist, params, z, sz, a) -> Draw (dist, params, z, sz, go a)
    | Comb (ws, q) ->
        let mass =
          List.fold ws ~init:Q.zero ~f:(fun acc (w, _) -> Q.add acc w)
        in
        let leak = Q.(one - mass - q) in
        Comb
          ( List.map ws ~f:(fun (w, u) -> (w, go u))
            @ List.map ~f:sink_term
                (List.filter
                   [ (q, App t_app); (leak, App r_app) ]
                   ~f:(fun (w, _) -> Q.(gt w zero))),
            Q.zero )
    | Opt (f, sorts, us) -> Opt (f, sorts, List.map us ~f:go)
  in
  if Set.mem pvars sink_accept || Set.mem pvars sink_reject then
    Error "the system already defines a sink's name"
  else
    try
      let preds =
        List.map qfl.preds ~f:(fun (p : Pred.t) ->
            { p with body = to_term (go (of_term pvars p.body)) })
      in
      Ok
        (Problem.make
           (preds
           @ (if !used_t then [ Pred.make Predicate.Nu sink_accept [] t_app ]
              else [])
           @ if !used_r then [ Pred.make Predicate.Mu sink_reject [] r_app ]
             else [])
           qfl.query)
    with Not_unit reason -> Error reason

(* [is_mass_one qfl]: every body is linear of total mass one (no constant,
   weights of each combination summing to 1); assumes [check] passed *)
let is_mass_one (qfl : Problem.t) =
  let pvars = pvars_of qfl in
  let rec go = function
    | Const _ | Opt _ -> false
    | App _ -> true
    | Ite (_, a, b) -> go a && go b
    | Integ (_, a) | Draw (_, _, _, _, a) -> go a
    | Comb (ws, q) ->
        Q.equal q Q.zero
        && Q.equal
             (List.fold ws ~init:Q.zero ~f:(fun acc (w, _) -> Q.add acc w))
             Q.one
        && List.for_all ws ~f:(fun (_, u) -> go u)
  in
  List.for_all qfl.preds ~f:(fun (p : Pred.t) -> go (of_term pvars p.body))

(* [diff_body pvars body]: the body with every constant replaced by 0, the
   difference function of an affine body (Kura's notes on QFL): it is linear,
   and a progress measure for the system of difference functions shows that
   the least and greatest solutions of the original coincide.  Refused for a
   body outside the affine fragment. *)
let diff_body pvars body =
  let rec go = function
    | Const _ -> Const Q.zero
    | App t -> App t
    | Ite (c, a, b) -> Ite (c, go a, go b)
    | Integ (r, a) -> Integ (r, go a)
    | Draw (dist, params, z, sz, a) -> Draw (dist, params, z, sz, go a)
    | Comb (ws, _) -> Comb (List.map ws ~f:(fun (w, u) -> (w, go u)), Q.zero)
    | Opt _ -> not_unit "max/min is not affine"
  in
  try Ok (to_term (go (of_term pvars body))) with Not_unit r -> Error r

(** {2 Functions of constant value, and closed forms}

    [eliminate_constant_functions qfl] substitutes, into every body, the
    functions whose solution it can read off the system's shape, and keeps
    every equation (the eliminated ones with their constant or closed body),
    so the query and the names stay as they were.  Three rules, applied until
    none changes a body (each change removes an application, so this ends):

    - a set [S] of [mu] equations such that every body of [S], with each
      application of [S] read as 0, is the constant 0 at every state: the
      subsystem [S] is closed (its bodies apply nothing else), all least
      fixpoints, and 0 is a fixpoint of it; values are non-negative, so its
      least solution is 0 (a rejecting loop of a product with an automaton,
      [R =mu R]);
    - dually, a set of [nu] equations whose bodies read 1 when the set does
      ([T =nu T]): 1 is a fixpoint and the greatest value of [0, 1], so the
      greatest solution is 1;
    - an equation whose body applies no function (after the substitutions so
      far) is its own solution: its applications are replaced by the body,
      with the arguments substituted (a constant body is the case with no
      variable).
    In each case the subsystem of the substituted functions is closed, and a
    closed subsystem has the same solution inside the whole system as alone
    (the nesting of the other equations does not reach it), so substituting
    its solution for its applications leaves every equation's solution
    unchanged.  The greatest sets are found by removing, until none fails,
    the members whose body does not read the constant (a body that applies a
    function outside the set does not).  Taken as is: an equation with a
    declared domain ([requires], read only on that domain) or a supplied
    certificate, and a system outside the fragment (returned unchanged).
    Constants under an integral or a draw stay constants (both are
    expectations against probability measures, of total mass 1). *)

(* the function an application [App t] applies *)
let app_name = function
  | Term.FunApp (FVar (y, _, _), _, _) | Term.Var (y, _, _) -> Some y
  | _ -> None

(* [const_value env u]: [Some c] when [u] is the constant [c] at every state,
   each application of a function of [env] read as its value there; [None]
   when that is not shown (an application outside [env], or two branches or
   arguments of different values) *)
let rec const_value env = function
  | Const q -> Some q
  | App t -> Option.bind (app_name t) ~f:(Map.Poly.find env)
  | Ite (c, a, _) when T_bool.is_true c -> const_value env a
  | Ite (c, _, b) when T_bool.is_false c -> const_value env b
  | Ite (_, a, b) -> (
      match (const_value env a, const_value env b) with
      | Some x, Some y when Q.equal x y -> Some x
      | _ -> None)
  | Integ (_, a) | Draw (_, _, _, _, a) -> const_value env a
  | Comb (ws, q) ->
      List.fold ws ~init:(Some q) ~f:(fun acc (w, u) ->
          Option.map2 acc (const_value env u) ~f:(fun a v -> Q.(a + (w * v))))
  | Opt (Ident.Tvar op, _, us) -> (
      match Option.all (List.map us ~f:(const_value env)) with
      | Some (v :: vs) ->
          Some
            (List.fold vs ~init:v
               ~f:(if String.equal op "max" then Q.max else Q.min))
      | _ -> None)

let rec has_app = function
  | Const _ -> false
  | App _ -> true
  | Ite (_, a, b) -> has_app a || has_app b
  | Integ (_, a) | Draw (_, _, _, _, a) -> has_app a
  | Comb (ws, _) -> List.exists ws ~f:(fun (_, u) -> has_app u)
  | Opt (_, _, us) -> List.exists us ~f:has_app

(* constants folded: a combination's constant summands into its constant, a
   conditional on [true] or [false] into its branch, a conditional with two
   equal constant branches, and an expectation of a
   constant (a probability measure's) into that constant *)
let rec fold_consts u =
  match u with
  | Const _ | App _ -> u
  | Ite (c, a, _) when T_bool.is_true c -> fold_consts a
  | Ite (c, _, b) when T_bool.is_false c -> fold_consts b
  | Ite (c, a, b) -> (
      match (fold_consts a, fold_consts b) with
      | Const x, Const y when Q.equal x y -> Const x
      | a, b -> Ite (c, a, b))
  | Integ (r, a) -> (
      match fold_consts a with Const q -> Const q | a -> Integ (r, a))
  | Draw (dist, params, z, sz, a) -> (
      match fold_consts a with
      | Const q -> Const q
      | a -> Draw (dist, params, z, sz, a))
  | Comb (ws, q) -> (
      let ws, q =
        List.fold ws ~init:([], q) ~f:(fun (ws, q) (w, u) ->
            match fold_consts u with
            | Const c -> (ws, Q.(q + (w * c)))
            | u -> ((w, u) :: ws, q))
      in
      match List.rev ws with
      | [] -> Const q
      | [ (w, u) ] when Q.equal w Q.one && Q.equal q Q.zero -> u
      | ws -> Comb (ws, q))
  | Opt (op, sorts, us) -> (
      let us = List.map us ~f:fold_consts in
      match const_value Map.Poly.empty (Opt (op, sorts, us)) with
      | Some c -> Const c
      | None -> Opt (op, sorts, us))

(* the greatest subset of [cands] whose bodies read [v] when each member
   reads [v] *)
let greatest_const_set bodies cands v =
  let rec go s =
    let env = Map.Poly.of_alist_exn (List.map s ~f:(fun y -> (y, v))) in
    let s' =
      List.filter s ~f:(fun y ->
          match const_value env (Map.Poly.find_exn bodies y) with
          | Some c -> Q.equal c v
          | None -> false)
    in
    if List.length s' = List.length s then s else go s'
  in
  go cands

(* [domains_closed]: the caller has proved that every call a body makes from
   a state of its function's domain lands in the callee's domain; a function
   with a declared domain is then taken too (the system restricted to its
   domains is closed, its solution there is the one the input means, and the
   three rules hold of it: a constant or a closed form substituted at a call
   is read at a state of the callee's domain, and every domain is kept, so
   the closure still holds afterwards).  Default [false]: such a function is
   taken as it is. *)
let eliminate_constant_functions ?(domains_closed = false) (qfl : Problem.t) :
    Problem.t * (Ident.tvar * string) list =
  let pvars = pvars_of qfl in
  let eligible (p : Pred.t) =
    (domains_closed || List.is_empty p.arg_constrs) && Option.is_none p.cert
  in
  let rec round (preds : Pred.t list) elim =
    let bodies =
      Map.Poly.of_alist_exn
        (List.map preds ~f:(fun (p : Pred.t) -> (p.name, of_term pvars p.body)))
    in
    let of_kind k =
      List.filter_map preds ~f:(fun (p : Pred.t) ->
          if eligible p && Stdlib.(p.kind = k) then Some p.name else None)
    in
    let zeros = greatest_const_set bodies (of_kind Predicate.Mu) Q.zero in
    let ones = greatest_const_set bodies (of_kind Predicate.Nu) Q.one in
    let consts =
      Map.Poly.of_alist_exn
        (List.map zeros ~f:(fun y -> (y, Q.zero))
        @ List.map ones ~f:(fun y -> (y, Q.one)))
    in
    (* closed forms: an eligible body with no application left once the
       constants above are read; its function's applications become it *)
    let closed =
      Map.Poly.of_alist_exn
      @@ List.filter_map preds ~f:(fun (p : Pred.t) ->
          if (not (eligible p)) || Map.Poly.mem consts p.name then None
          else
            let u = Map.Poly.find_exn bodies p.name in
            match const_value consts u with
            | Some c -> Some (p.name, (p.args, `Const c))
            | None ->
                if has_app u then None
                else Some (p.name, (p.args, `Body (to_term (fold_consts u)))))
    in
    let changed = ref false in
    let replace y args =
      match Map.Poly.find consts y with
      | Some c -> Some (T_real.mk_real c)
      | None -> (
          match Map.Poly.find closed y with
          | Some (_, `Const c) -> Some (T_real.mk_real c)
          | Some (params, `Body body) ->
              Some
                (Term.subst
                   (Map.Poly.of_alist_exn
                   @@ List.map2_exn params args ~f:(fun (x, _) t -> (x, t)))
                   body)
          | None -> None)
    in
    let rec subst t =
      match t with
      | Term.FunApp (FVar (y, _, _), args, _) when Set.mem pvars y -> (
          match replace y args with
          | Some t' ->
              changed := true;
              t'
          | None -> t)
      | Term.Var (y, _, _) when Set.mem pvars y -> (
          match replace y [] with
          | Some t' ->
              changed := true;
              t'
          | None -> t)
      | Term.FunApp (sym, args, info) ->
          Term.mk_fsym_app ~info sym (List.map args ~f:subst)
      | t -> t
    in
    let any_change = ref false in
    let preds' =
      List.map preds ~f:(fun (p : Pred.t) ->
          changed := false;
          let body = subst p.body in
          if !changed then (
            any_change := true;
            { p with body = to_term (fold_consts (of_term pvars body)) })
          else p)
    in
    if not !any_change then (preds, List.rev elim)
    else
      let note =
        List.map zeros ~f:(fun y -> (y, "0 (a closed least-fixpoint set)"))
        @ List.map ones ~f:(fun y -> (y, "1 (a closed greatest-fixpoint set)"))
        @ List.map (Map.Poly.to_alist closed) ~f:(fun (y, (_, c)) ->
              ( y,
                match c with
                | `Const c -> Q.to_string c
                | `Body _ -> "its closed form" ))
      in
      let fresh =
        List.filter note ~f:(fun (y, _) ->
            not (List.exists elim ~f:(fun (y', _) -> Ident.tvar_equal y y')))
      in
      round preds' (List.rev_append fresh elim)
  in
  match round qfl.preds [] with
  | preds, elim -> ({ qfl with preds }, elim)
  | exception Not_unit _ -> (qfl, [])
