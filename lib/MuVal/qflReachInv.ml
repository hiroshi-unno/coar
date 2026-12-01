open Core
open Common.Ext
open Ast
open Ast.LogicOld

(* An invariant of the states a QFL query reaches: one box (an interval per
   real argument) per recursive function, closed under the equations -- for
   every state in a function's box and every application [Y t] of its body
   whose path condition holds there (the guards of the enclosing conditionals,
   [0 <= r <= 1] for each enclosing [unif r]), [t] lies in [Y]'s box -- and
   containing the query's application points.  For such a family the least
   solution restricted to it is the least solution of the equations restricted
   to it, so a lower-bound check may state its obligations on it only.

   The box is computed by interval abstract interpretation (widening, then
   descending rounds) and is returned only after an SMT solver has proved
   every closure obligation valid; the analysis is a heuristic and soundness
   rests on that check alone.  [None] when no proof was obtained. *)

(* [None] is an infinite bound *)
type itv = { lo : Q.t option; hi : Q.t option }

let top = { lo = None; hi = None }
let point c = { lo = Some c; hi = Some c }

let join a b =
  { lo = Option.map2 a.lo b.lo ~f:Q.min; hi = Option.map2 a.hi b.hi ~f:Q.max }

let tighter f a b =
  match (a, b) with
  | Some x, Some y -> Some (f x y)
  | (Some _ as x), None | None, (Some _ as x) -> x
  | None, None -> None

let is_empty a =
  match (a.lo, a.hi) with Some l, Some h -> Q.(l > h) | _ -> false

let equal_bound = Option.equal Q.equal
let equal_itv a b = equal_bound a.lo b.lo && equal_bound a.hi b.hi

let add a b =
  { lo = Option.map2 a.lo b.lo ~f:Q.add; hi = Option.map2 a.hi b.hi ~f:Q.add }

let neg a = { lo = Option.map a.hi ~f:Q.neg; hi = Option.map a.lo ~f:Q.neg }

let scale c a =
  if Q.(equal c zero) then point Q.zero
  else
    let s =
      { lo = Option.map a.lo ~f:(Q.mul c); hi = Option.map a.hi ~f:(Q.mul c) }
    in
    if Q.(c > zero) then s else { lo = s.hi; hi = s.lo }

let mul a b =
  match (a, b) with
  | { lo = Some l; hi = Some h }, x when Q.equal l h -> scale l x
  | x, { lo = Some l; hi = Some h } when Q.equal l h -> scale l x
  | { lo = Some l1; hi = Some h1 }, { lo = Some l2; hi = Some h2 } ->
      let ps = Q.[ l1 * l2; l1 * h2; h1 * l2; h1 * h2 ] in
      {
        lo = List.min_elt ps ~compare:Q.compare;
        hi = List.max_elt ps ~compare:Q.compare;
      }
  | _ -> top

let find env x = Option.value (Map.Poly.find env x) ~default:top

(* the least integer at least [q], and the greatest at most [q] *)
let ceil_q q = Z.cdiv (Q.num q) (Q.den q)
let floor_q q = Z.fdiv (Q.num q) (Q.den q)

(* [affine t]: [Some (coeffs, c)] with [t = sum_y coeffs(y) * y + c] (no zero
   coefficient in [coeffs]) when [t] is built from variables and constants by
   [+], [-], negation, multiplication with a constant factor and real
   division by a non-zero constant; [None] otherwise. *)
let rec affine t =
  let lin_add (m1, c1) (m2, c2) =
    ( Map.Poly.merge m1 m2 ~f:(fun ~key:_ -> function
        | `Both (a, b) ->
            let s = Q.add a b in
            if Q.equal s Q.zero then None else Some s
        | `Left a | `Right a -> Some a),
      Q.add c1 c2 )
  in
  let lin_scale k (m, c) =
    if Q.equal k Q.zero then (Map.Poly.empty, Q.zero)
    else (Map.Poly.map m ~f:(Q.mul k), Q.mul k c)
  in
  let constant (m, c) = if Map.Poly.is_empty m then Some c else None in
  match t with
  | Term.Var (x, _, _) -> Some (Map.Poly.singleton x Q.one, Q.zero)
  | Term.FunApp ((T_real.RAdd | T_int.Add | T_num.NAdd _), [ a; b ], _) ->
      Option.map2 (affine a) (affine b) ~f:lin_add
  | Term.FunApp ((T_real.RSub | T_int.Sub | T_num.NSub _), [ a; b ], _) ->
      Option.map2 (affine a) (affine b) ~f:(fun a b ->
          lin_add a (lin_scale (Q.of_int (-1)) b))
  | Term.FunApp ((T_real.RNeg | T_int.Neg | T_num.NNeg _), [ a ], _) ->
      Option.map (affine a) ~f:(lin_scale (Q.of_int (-1)))
  | Term.FunApp ((T_real.RMul | T_int.Mul | T_num.NMul _), [ a; b ], _) -> (
      match (affine a, affine b) with
      | Some a, Some b -> (
          match (constant a, constant b) with
          | Some k, _ -> Some (lin_scale k b)
          | _, Some k -> Some (lin_scale k a)
          | None, None -> None)
      | _ -> None)
  | Term.FunApp (T_real.RDiv, [ a; b ], _) -> (
      match Option.bind (affine b) ~f:constant with
      | Some k when not (Q.equal k Q.zero) ->
          Option.map (affine a) ~f:(lin_scale (Q.inv k))
      | _ -> None)
  | _ -> Option.map (QFL.Unif.constant_of t) ~f:(fun c -> (Map.Poly.empty, c))

(* [directions ~neg psym]: the half-planes the comparison [psym] (negated if
   [neg]) states of [lhs - rhs], each as [(geq, strict)]: [(true, false)] for
   [>= 0], [(true, true)] for [> 0], [(false, _)] for [<= 0] and [< 0]; an
   equality gives both non-strict half-planes, and anything else (a
   disequality included) none *)
let directions ~neg psym =
  match (psym, neg) with
  | (T_real.RGeq | T_int.Geq | T_num.NGeq _), false
  | (T_real.RLt | T_int.Lt | T_num.NLt _), true ->
      [ (true, false) ]
  | (T_real.RGt | T_int.Gt | T_num.NGt _), false
  | (T_real.RLeq | T_int.Leq | T_num.NLeq _), true ->
      [ (true, true) ]
  | (T_real.RLeq | T_int.Leq | T_num.NLeq _), false
  | (T_real.RGt | T_int.Gt | T_num.NGt _), true ->
      [ (false, false) ]
  | (T_real.RLt | T_int.Lt | T_num.NLt _), false
  | (T_real.RGeq | T_int.Geq | T_num.NGeq _), true ->
      [ (false, true) ]
  | T_bool.Eq, false | T_bool.Neq, true -> [ (true, false); (false, false) ]
  | _ -> []

(* whether the comparison [psym] (negated if [neg]) is a disequality *)
let is_disequality ~neg psym =
  match (psym, neg) with
  | T_bool.Neq, false | T_bool.Eq, true -> true
  | _ -> false

(* [comparison ~neg atom]: [Some ((coeffs, c), dirs)] when [atom] (negated if
   [neg]) relates two affine terms; [e = sum_y coeffs(y) * y + c] is their
   difference (left minus right) and [dirs] are [directions ~neg] of its
   symbol (empty for a disequality or a symbol that is not a comparison) *)
let comparison ~neg = function
  | Atom.App (Predicate.Psym psym, [ t1; t2 ], _) -> (
      match (affine t1, affine t2) with
      | Some (m1, c1), Some (m2, c2) ->
          let m =
            Map.Poly.merge m1 m2 ~f:(fun ~key:_ -> function
              | `Both (a, b) ->
                  let s = Q.sub a b in
                  if Q.equal s Q.zero then None else Some s
              | `Left a -> Some a
              | `Right b -> Some (Q.neg b))
          in
          Some ((m, Q.sub c1 c2), directions ~neg psym)
      | _ -> None)
  | _ -> None

(* the atoms of [phi]'s top-level conjunction, each with whether it is
   negated *)
let rec conjunct_atoms phi =
  match phi with
  | Formula.BinaryOp (And, p1, p2, _) -> conjunct_atoms p1 @ conjunct_atoms p2
  | Formula.UnaryOp (Not, Formula.Atom (a, _), _) -> [ (a, true) ]
  | Formula.Atom (a, _) -> [ (a, false) ]
  | _ -> []

(* [narrow env x itv (geq, strict)]: [env] restricted to [x >= v] ([geq]) or
   [x <= v] for some [v] in [itv], strictly ([x > v], [x < v]) if [strict]:
   [x] is at least [itv]'s lower bound (at most its upper bound); [None] when
   no value of [x] is left.  A strict bound is kept as the closed one, which
   only loses precision, except that it empties [x] when [x]'s other bound
   meets it: [x > v] with [v >= lo itv] has no solution with [x <= hi x] once
   [hi x <= lo itv] (a query point [x = 0] under the guard [x > 0] enters no
   loop; read as [x >= 0] it did, and the box of the loop's state grew to
   every state) *)
let narrow env x itv (geq, strict) =
  let cur = find env x in
  let nw =
    if geq then { cur with lo = tighter Q.max cur.lo itv.lo }
    else { cur with hi = tighter Q.min cur.hi itv.hi }
  in
  let strict_empty =
    strict
    &&
    match if geq then (nw.hi, itv.lo) else (itv.hi, nw.lo) with
    | Some h, Some l -> Q.(h <= l)
    | _ -> false
  in
  if is_empty nw || strict_empty then None
  else Some (Map.Poly.set env ~key:x ~data:nw)

(* [eval env t]: an interval containing every value of [t] for values of its
   variables in [env] (a variable not in [env] is unbounded).  A conditional
   [if c then t1 else t2] is the join of [t1] evaluated in [env] refined by
   [c] and [t2] in [env] refined by [not c], a branch whose refinement is
   empty left out: an argument [if y - 1 >= 0 then y - 1 else 0] was
   unbounded, so a variable decremented to a floor of zero had no upper
   bound in the box.

   [refine env phi]: [env] narrowed by the comparisons of [phi]'s top-level
   conjunction; [None] when [phi] is unsatisfiable in [env].  Other formulas
   leave [env] as it is, which only loses precision.

   A comparison [y >= e] or [y <= e] (either side; [=] is both) bounds [y]
   by [e]'s interval.  A comparison of two affine terms,
   [sum_i a_i * y_i + c >= 0] (or [<= 0]), then bounds each [y_j] by the
   interval of [-(sum_{i <> j} a_i * y_i + c) / a_j], the direction flipped
   when [a_j < 0]: one pass of interval constraint propagation.  Why the
   second: problems printed from programs write every guard as an affine
   term against zero ([(-100 + x) >= 0], [((-100 + r) + x) >= 0]), which the
   first does not read; a recursive function then got no bound from the
   guard under which it is called, its box became every state, and a lower
   bound linear in the state had to stay non-negative where the true value
   is 0 (a random walk whose value vanishes past a threshold had no
   certificate in the printed form, and had one with the same guards written
   [x >= 100]).  A disequality of two affine terms is unsatisfiable when
   their difference evaluates to the single point 0; a box cannot exclude an
   interior point, so it narrows nothing else, except at an edge of a
   variable of [ints]: [ints] are variables whose value is an integer at
   every state the caller asks about, and [y <> v] with [v] an integer
   equal to [y]'s lower (upper) bound rounded up (down) moves that bound to
   [v + 1] ([v - 1]).  Every bound is implied by the comparison, the boxes
   and the integrality of [ints], so the result still contains every state
   of [env] where [phi] holds and every variable of [ints] is an integer. *)
let rec eval ~ints env t =
  let eval = eval ~ints in
  match t with
  | Term.Var (x, _, _) -> find env x
  | Term.FunApp (T_bool.IfThenElse, [ c; t1; t2 ], _) -> (
      let phi = Formula.of_bool_term c in
      let branch phi t =
        Option.map (refine ~ints env phi) ~f:(fun e -> eval e t)
      in
      match (branch phi t1, branch (Formula.mk_neg phi) t2) with
      | Some a, Some b -> join a b
      | Some a, None | None, Some a -> a
      | None, None -> top)
  | Term.FunApp ((T_real.RAdd | T_int.Add | T_num.NAdd _), [ a; b ], _) ->
      add (eval env a) (eval env b)
  | Term.FunApp ((T_real.RSub | T_int.Sub | T_num.NSub _), [ a; b ], _) ->
      add (eval env a) (neg (eval env b))
  | Term.FunApp ((T_real.RNeg | T_int.Neg | T_num.NNeg _), [ a ], _) ->
      neg (eval env a)
  | Term.FunApp ((T_real.RMul | T_int.Mul | T_num.NMul _), [ a; b ], _) ->
      mul (eval env a) (eval env b)
  | Term.FunApp ((T_real.RDiv | T_num.NDiv _), [ a; b ], _) -> (
      match eval env b with
      | { lo = Some l; hi = Some h } when Q.equal l h && not (Q.equal l Q.zero)
        ->
          scale Q.(one / l) (eval env a)
      | _ -> top)
  | _ -> ( match QFL.Unif.constant_of t with Some c -> point c | None -> top)

and refine ~ints env phi =
  match phi with
  | Formula.BinaryOp (And, p1, p2, _) ->
      Option.bind (refine ~ints env p1) ~f:(fun env -> refine ~ints env p2)
  | Formula.UnaryOp (Not, Formula.Atom (a, _), _) ->
      refine_atom ~ints env ~neg:true a
  | Formula.Atom (a, _) -> refine_atom ~ints env ~neg:false a
  | _ -> Some env

and refine_atom ~ints env ~neg a =
  let eval = eval ~ints in
  let env =
    match a with
    | Atom.App (Predicate.Psym psym, [ t1; t2 ], _) ->
        List.fold (directions ~neg psym) ~init:(Some env)
          ~f:(fun acc (geq, strict) ->
            Option.bind acc ~f:(fun env ->
                match (t1, t2) with
                | Term.Var (x, _, _), _ -> narrow env x (eval env t2) (geq, strict)
                | _, Term.Var (x, _, _) ->
                    narrow env x (eval env t1) (not geq, strict)
                | _ -> Some env))
    | _ -> Some env
  in
  match (env, comparison ~neg a) with
  | None, _ -> None
  | Some env, None -> Some env
  | Some env, Some ((m, c), dirs) ->
      let diff_is_zero () =
        let v =
          Map.Poly.fold m ~init:(point c) ~f:(fun ~key:z ~data:a_z i ->
              add i (scale a_z (find env z)))
        in
        match (v.lo, v.hi) with
        | Some l, Some h -> Q.equal l Q.zero && Q.equal h Q.zero
        | _ -> false
      in
      let diseq =
        match a with
        | Atom.App (Predicate.Psym psym, _, _) -> is_disequality ~neg psym
        | _ -> false
      in
      if diseq && diff_is_zero () then None
      else if diseq then
        (* [a_y * y + rest <> 0] with [rest] a single point [p] excludes the
           one value [v = -p / a_y] of [y]; for [y] in [ints] (integer-valued
           at every state of [env]) and [v] an integer at an edge of [y]'s
           interval, the edge moves by one ([lo = v] to [v + 1], [hi = v] to
           [v - 1]): no integer lies strictly between [v] and [v + 1] *)
        Map.Poly.fold m ~init:(Some env) ~f:(fun ~key:y ~data:a_y acc ->
            Option.bind acc ~f:(fun env ->
                if not (Set.mem ints y) then Some env
                else
                  let rest =
                    Map.Poly.fold m ~init:(point c)
                      ~f:(fun ~key:z ~data:a_z i ->
                        if Ident.tvar_equal z y then i
                        else add i (scale a_z (find env z)))
                  in
                  match (rest.lo, rest.hi) with
                  | Some l, Some h when Q.equal l h ->
                      let v = Q.neg (Q.div l a_y) in
                      if not (Z.equal (Q.den v) Z.one) then Some env
                      else
                        let cur = find env y in
                        let v_z = Q.num v in
                        let nw =
                          {
                            lo =
                              (match cur.lo with
                              | Some lo when Z.equal (ceil_q lo) v_z ->
                                  Some Q.(v + one)
                              | lo -> lo);
                            hi =
                              (match cur.hi with
                              | Some hi when Z.equal (floor_q hi) v_z ->
                                  Some Q.(v - one)
                              | hi -> hi);
                          }
                        in
                        if is_empty nw then None
                        else Some (Map.Poly.set env ~key:y ~data:nw)
                  | _ -> Some env))
      else
        List.fold dirs ~init:(Some env) ~f:(fun acc (geq, strict) ->
            Map.Poly.fold m ~init:acc ~f:(fun ~key:y ~data:a_y acc ->
                Option.bind acc ~f:(fun env ->
                    (* [a_y * y + rest >= 0] (resp. [<= 0], strictly if
                       [strict]) *)
                    let rest =
                      Map.Poly.fold m ~init:(point c)
                        ~f:(fun ~key:z ~data:a_z i ->
                          if Ident.tvar_equal z y then i
                          else add i (scale a_z (find env z)))
                    in
                    narrow env y
                      (scale (Q.neg (Q.inv a_y)) rest)
                      ((if Q.(a_y > zero) then geq else not geq), strict))))

(* [eval_under path env t]: [eval env t], narrowed for an affine [t] with
   some variable by every comparison of [path]'s top-level conjunctions whose
   linear part is a non-zero multiple [k] of [t]'s: from [k * L + c >= 0]
   and [t = L + d], [t >= d - c / k] when [k > 0], [t <= d - c / k] when
   [k < 0] (and the other way round for [<= 0]).  Why: the boxes bound each
   variable apart, so an argument [x + r] applied under the guard
   [x + r < 100] got the sum of [x]'s and [r]'s intervals, past the guard
   ([x] in [0, 102] and [r] in [-2, 1] gave up to 103); the guard bounds the
   sum itself.  Implied by the path, so the result still contains every
   value of [t] at a state of [env] where [path] holds. *)
let eval_under ~ints path env t =
  let base = eval ~ints env t in
  match affine t with
  | Some (lt, d) when not (Map.Poly.is_empty lt) ->
      let y0, a0 = Map.Poly.min_elt_exn lt in
      List.fold (List.concat_map path ~f:conjunct_atoms) ~init:base
        ~f:(fun acc (a, neg) ->
          match comparison ~neg a with
          | None -> acc
          | Some ((m, c), dirs) -> (
              match Map.Poly.find m y0 with
              | None -> acc
              | Some b0 ->
                  let k = Q.div b0 a0 in
                  if
                    Map.Poly.length m = Map.Poly.length lt
                    && Map.Poly.for_alli lt ~f:(fun ~key ~data:a ->
                           match Map.Poly.find m key with
                           | Some b -> Q.equal b (Q.mul k a)
                           | None -> false)
                  then
                    (* [k * (t - d) + c >= 0] (resp. [<= 0]) *)
                    let bnd = point (Q.sub d (Q.div c k)) in
                    List.fold dirs ~init:acc ~f:(fun acc (geq, _strict) ->
                        let geq = if Q.(k > zero) then geq else not geq in
                        let nw =
                          if geq then
                            { acc with lo = tighter Q.max acc.lo bnd.lo }
                          else { acc with hi = tighter Q.min acc.hi bnd.hi }
                        in
                        if is_empty nw then acc else nw)
                  else acc))
  | _ -> base

(* [integral ints t]: [t] is integer-valued whenever every variable of [ints]
   is, judged by its shape: an integer-sorted term, an integral real literal,
   a variable of [ints], a sum, difference, product or negation of such, or a
   conditional whose two branches are such *)
let rec integral ints t =
  Term.is_int_sort (Term.sort_of t)
  ||
  match t with
  | Term.Var (x, _, _) -> Set.mem ints x
  | FunApp (T_real.Real q, [], _) -> Z.equal (Q.den q) Z.one
  | FunApp (T_irb.IntToReal, [ _ ], _) -> true
  | FunApp (T_real.(RAdd | RSub | RMul), [ t1; t2 ], _) ->
      integral ints t1 && integral ints t2
  | FunApp (T_real.RNeg, [ t1 ], _) -> integral ints t1
  | FunApp (T_bool.IfThenElse, [ _; t1; t2 ], _) ->
      integral ints t1 && integral ints t2
  | _ -> false

(* [binder_free t]: [t] binds no variable (no [let], no quantifier, no
   integral binder, no symbol other than arithmetic, conditionals and function
   applications), so a variable occurring in an argument of an application in
   [t] is the enclosing equation's parameter of that name *)
let rec binder_free = function
  | Term.Var _ -> true
  | LetTerm _ -> false
  | FunApp (sym, ts, _) ->
      (match sym with
      | T_real.(Real _ | RAdd | RSub | RMul | RNeg | RDiv)
      | T_int.(Int _ | Add | Sub | Mul | Neg)
      | T_irb.IntToReal | T_bool.IfThenElse | FVar _ ->
          true
      | T_bool.Formula phi -> binder_free_formula phi
      | _ -> false)
      && List.for_all ts ~f:binder_free

and binder_free_formula = function
  | Formula.Atom ((Atom.True _ | Atom.False _), _) -> true
  | Atom (Atom.App (Predicate.Psym _, ts, _), _) ->
      List.for_all ts ~f:binder_free
  | UnaryOp (_, phi, _) -> binder_free_formula phi
  | BinaryOp (_, phi1, phi2, _) ->
      binder_free_formula phi1 && binder_free_formula phi2
  | _ -> false

(* [integral_positions ~preds ~query_ints query_apps]: per function of
   [preds], its arity and the indices of the arguments that are integers at
   every state reached from the applications [query_apps] (each a function
   name and its arguments, integral when built from the variables
   [query_ints] by [integral]): every integer-sorted argument, and every
   real-sorted one for which the argument of every query application is
   integral and so is the argument of every application of the function in a
   body, given the integral arguments of the equation it occurs in.  Computed
   as a greatest fixpoint: start from every argument and drop one whose
   application is not shown integral, until nothing changes.  A real argument
   applied inside a body that binds variables is dropped.  Guarantees: the set
   of states whose arguments at these positions are integers contains the
   query applications' states and is closed under the applications of every
   body; a function with no integral argument is not listed. *)
let integral_positions ~(preds : QFL.Pred.t list) ~query_ints query_apps =
  let cand = Hashtbl.Poly.create () in
  List.iter preds ~f:(fun (pred : QFL.Pred.t) ->
      Hashtbl.set cand ~key:pred.name
        ~data:(Array.of_list_map pred.args ~f:(fun _ -> true)));
  let drop ~ints name ts =
    match Hashtbl.find cand name with
    | Some a when Array.length a = List.length ts ->
        List.foldi ts ~init:false ~f:(fun i changed t ->
            if a.(i) && not (integral ints t) then (
              a.(i) <- false;
              true)
            else changed)
    | Some a ->
        let changed = Array.exists a ~f:Fn.id in
        Array.fill a ~pos:0 ~len:(Array.length a) false;
        changed
    | None -> false
  in
  List.iter query_apps ~f:(fun (name, ts) ->
      ignore (drop ~ints:query_ints name ts : bool));
  let rec loop () =
    let changed =
      List.fold preds ~init:false ~f:(fun changed (pred : QFL.Pred.t) ->
          let ints =
            let a = Hashtbl.find_exn cand pred.name in
            Set.Poly.of_list
            @@ List.filter_mapi pred.args ~f:(fun i (x, s) ->
                if a.(i) || Term.is_int_sort s then Some x else None)
          in
          let ints = if binder_free pred.body then ints else Set.Poly.empty in
          Set.fold (Term.fvar_apps_of pred.body) ~init:changed
            ~f:(fun changed -> function
            | Term.FunApp (FVar (name, _, _), ts, _) ->
                drop ~ints name ts || changed
            | _ -> changed))
    in
    if changed then loop ()
  in
  loop ();
  List.filter_map preds ~f:(fun (pred : QFL.Pred.t) ->
      let a = Hashtbl.find_exn cand pred.name in
      match
        List.filter_mapi pred.args ~f:(fun i (_, s) ->
            if a.(i) || Term.is_int_sort s then Some i else None)
      with
      | [] -> None
      | is -> Some (pred.name, (List.length pred.args, is)))

(* every application of a function in [recursive] in [t], with its arguments
   and its path condition (innermost last) *)
let rec apps_of ~recursive path t =
  match QFL.Moments.let_sample t with
  | Some (_, range, body) -> apps_of ~recursive (path @ range) body
  | None -> (
      match t with
      | Term.FunApp (T_bool.IfThenElse, [ c; t1; t2 ], _) ->
          let phi = Formula.of_bool_term c in
          apps_of ~recursive path c
          @ apps_of ~recursive (path @ [ phi ]) t1
          @ apps_of ~recursive (path @ [ Formula.mk_neg phi ]) t2
      | Term.FunApp (FVar (name, _, _), args, _) when Set.mem recursive name ->
          ((name, args), path) :: List.concat_map args ~f:(apps_of ~recursive path)
      (* a nullary function of the system is read as a variable; without
         this case a step into it (such as an accepting or rejecting sink)
         was not an application, so the function counted as unreached and
         got the invariant [false] with no closure obligation to refute it *)
      | Term.Var (name, _, _) when Set.mem recursive name -> [ ((name, []), path) ]
      | Term.FunApp (_, args, _) -> List.concat_map args ~f:(apps_of ~recursive path)
      | _ -> [])

let str_of_bound = function None -> "oo" | Some q -> Q.to_string q

let str_of st =
  String.concat_map_list ~sep:"; " (Map.Poly.to_alist st)
    ~f:(fun (name, box) ->
      sprintf "%s: %s" (Ident.name_of_tvar name)
        (String.concat_map_list ~sep:" x " box ~f:(fun i ->
             sprintf "[%s, %s]"
               (match i.lo with None -> "-oo" | b -> str_of_bound b)
               (str_of_bound i.hi))))

let box_formulas args box =
  List.concat_map (List.zip_exn args box) ~f:(fun ((x, s), itv) ->
      if not (Term.is_real_sort s) then []
      else
        let v = Term.mk_var x s in
        Option.to_list (Option.map itv.lo ~f:(fun l -> Formula.geq v (T_real.mk_real l)))
        @ Option.to_list
            (Option.map itv.hi ~f:(fun h -> Formula.leq v (T_real.mk_real h))))

(* [closed ~is_valid ~preds ~query_apps ~body_apps inv]: whether the family
   [inv] (per recursive function, its invariant as a conjunction over the
   function's formal arguments, [None] for the empty set) contains every
   query application point and is closed under the equations: for each
   application [Y t] in the body of [X] with path condition [path], [inv X /\
   path => inv Y [t / args of Y]] is proved valid by [is_valid].  An
   application under a function whose invariant is empty needs no proof.
   [query_apps] and [body_apps] are the applications [apps_of] returns.
   [state_guard name args] (none by default) are further hypotheses on a
   state of [name] in the closure obligations, and must describe a set of
   states that contains the query application points and is closed under the
   equations on its own (the integer states of [integral_positions]): then
   [inv] intersected with that set is the closed family, which [inv]
   contains.
   This is the whole soundness argument of every reachable-state analysis
   here: whatever an abstract interpretation computed, the family is used
   only after this check succeeds. *)
let closed ?(state_guard = fun _ _ -> []) ~is_valid ~(preds : QFL.Pred.t list)
    ~query_apps ~body_apps inv =
  let obligation hyps ((name, args), path) =
    let pred =
      List.find_exn preds ~f:(fun (p : QFL.Pred.t) ->
          Ident.tvar_equal p.name name)
    in
    let concl =
      match inv name with None -> [ Formula.mk_false () ] | Some fs -> fs
    in
    let sub =
      Map.Poly.of_alist_exn @@ List.zip_exn (List.map pred.args ~f:fst) args
    in
    Formula.mk_imply
      (Formula.and_of (hyps @ path))
      (Formula.and_of (List.map concl ~f:(Formula.subst sub)))
  in
  let obligations =
    List.map query_apps ~f:(obligation [])
    @ List.concat_map body_apps ~f:(fun ((p : QFL.Pred.t), apps) ->
          match inv p.name with
          | None -> [] (* the empty set: closure is vacuous *)
          | Some fs ->
              List.map apps ~f:(obligation (fs @ state_guard p.name p.args)))
  in
  List.for_all obligations ~f:is_valid

(* [compute ~is_valid ~recursive preds query_params query_left query_head]:
   [Some inv] with [inv name] the box of [name] ([None] for a function the
   query does not reach, i.e. the empty set), when the closure obligations of
   the candidate are all proved by [is_valid]; [None] otherwise.  [preds] are
   the recursive equations, [query_head] the query's function application with
   the non-recursive functions inlined.

   With [~integer_states:true], the arguments that hold an integer at every
   state the query reaches ([integral_positions] from the query's
   applications) are read as integers: a disequality [y <> v] with [v] an
   integer at an edge of [y]'s interval moves that edge by one, and the
   closure obligations of a function whose body binds no variable are stated
   under [is_int] of those arguments; these boxes are tried only when they
   differ from the real reading's, which are proved as before otherwise or
   when the integer ones are not proved.  Boxes [B] of the integer reading
   need not be closed on their own, but [B] intersected with the integer
   states [I] is: [I] contains the query's points and is closed under the
   equations (the guarantee of [integral_positions]), and the obligations
   prove that a state of [B /\ I] applies the functions only inside [B].
   [B] contains that closed family, so a certificate whose obligations hold on [B] holds on it,
   which is what the caller's restriction needs.  Why: a walk [X x =mu if x
   <> 0 then 1/4 X (x + 1) + 3/4 X (x - 1) else ...] over a real-sorted [x]
   started at 1 stays in [x >= 0], but the box [x >= 0] is closed only at the
   integers ([x - 1] leaves it from [x] in [(0, 1)]); without the integer
   reading the box of [x] was every real, and a lower bound linear in [x],
   true only where the walk terminates, had no certificate. *)
let compute ?(integer_states = false) ~is_valid ~(preds : QFL.Pred.t list)
    ~query_params ~query_left query_head =
  let recursive = Set.Poly.of_list @@ List.map preds ~f:(fun p -> p.name) in
  let query_path = Option.to_list query_left in
  let query_apps = apps_of ~recursive query_path query_head in
  let body_apps =
    List.map preds ~f:(fun (p : QFL.Pred.t) ->
        (p, apps_of ~recursive [] p.body))
  in
  let query_ints =
    if not (binder_free query_head) then Set.Poly.empty
    else
      Set.Poly.of_list
      @@ List.filter_map query_params ~f:(fun (x, s) ->
          if Term.is_int_sort s then Some x else None)
  in
  let positions =
    if not integer_states then []
    else
      integral_positions ~preds ~query_ints (List.map query_apps ~f:fst)
  in
  (* [ints_of p]: the formal arguments of [p] read as integers, none when
     [p]'s body binds a variable (a bound variable could share a formal's
     name in the path conditions) *)
  let ints_of (p : QFL.Pred.t) =
    match List.Assoc.find positions ~equal:Ident.tvar_equal p.name with
    | Some (arity, is) when List.length p.args = arity && binder_free p.body ->
        Set.Poly.of_list @@ List.map is ~f:(fun i -> fst (List.nth_exn p.args i))
    | _ -> Set.Poly.empty
  in
  let state_guard name args =
    match
      List.find preds ~f:(fun (p : QFL.Pred.t) -> Ident.tvar_equal p.name name)
    with
    | None -> []
    | Some p ->
        let ints = ints_of p in
        List.filter_map args ~f:(fun (x, s) ->
            if Set.mem ints x then
              Some (Formula.mk_atom @@ T_irb.mk_is_int @@ Term.mk_var x s)
            else None)
  in
  let real_args args =
    List.for_all args ~f:(fun (_, s) -> Term.is_real_sort s)
  in
  let images ~ints env0 apps =
    List.filter_map apps ~f:(fun ((name, args), path) ->
        let env =
          List.fold path ~init:(Some env0) ~f:(fun e phi ->
              Option.bind e ~f:(fun e -> refine ~ints e phi))
        in
        Option.map env ~f:(fun env ->
            (name, List.map args ~f:(eval_under ~ints path env))))
  in
  let add_image st (name, box) =
    Map.Poly.update st name ~f:(function
      | None -> box
      | Some b -> List.map2_exn b box ~f:join)
  in
  let widen old nw =
    Map.Poly.merge old nw ~f:(fun ~key:_ -> function
      | `Both (o, n) ->
          Some
            (List.map2_exn o n ~f:(fun o n ->
                 {
                   lo = (if equal_bound o.lo n.lo then o.lo else None);
                   hi = (if equal_bound o.hi n.hi then o.hi else None);
                 }))
      | `Left o -> Some o
      | `Right n -> Some n)
  in
  let equal_st = Map.Poly.equal (List.equal equal_itv) in
  (* [analyse ~integers]: the candidate boxes, with ([integers]) or without
     the integer reading of the integral arguments *)
  let analyse ~integers =
    let ints_of p = if integers then ints_of p else Set.Poly.empty in
    let seed =
      let env0 =
        Map.Poly.of_alist_reduce ~f:(fun a _ -> a)
        @@ List.map query_params ~f:(fun (x, _) -> (x, top))
      in
      List.fold
        (images
           ~ints:(if integers then query_ints else Set.Poly.empty)
           env0 query_apps)
        ~init:Map.Poly.empty ~f:add_image
    in
    let transfer st =
      List.fold body_apps ~init:seed ~f:(fun acc ((p : QFL.Pred.t), apps) ->
          match Map.Poly.find st p.name with
          | None -> acc
          | Some box ->
              let env0 =
                Map.Poly.of_alist_reduce ~f:(fun a _ -> a)
                @@ List.zip_exn (List.map p.args ~f:fst) box
              in
              List.fold (images ~ints:(ints_of p) env0 apps) ~init:acc
                ~f:add_image)
    in
    let rec ascend k st =
      let nw = Map.Poly.merge st (transfer st) ~f:(fun ~key:_ -> function
        | `Both (o, n) -> Some (List.map2_exn o n ~f:join)
        | `Left o -> Some o
        | `Right n -> Some n)
      in
      if equal_st nw st || k > 50 then st
      else ascend (k + 1) (if k >= 3 then widen st nw else nw)
    in
    let st = ascend 0 seed in
    transfer (transfer st)
  in
  (* [prove ?state_guard st]: [Some (guard, description)] of the boxes [st]
     when their closure obligations are proved (under [state_guard]) *)
  let prove ?state_guard st =
    let inv name = Map.Poly.find st name in
    let guard name args =
      match inv name with
      | None -> [ Formula.mk_false () ]
      | Some box -> box_formulas args box
    in
    if
      (not (List.for_all preds ~f:(fun p -> real_args p.args)))
      || Map.Poly.for_all st ~f:(List.for_all ~f:(equal_itv top))
         && Map.length st = List.length preds
    then None (* nothing to restrict, or an argument the boxes do not read *)
    else
      let inv_formulas name =
        Option.map (inv name) ~f:(fun box ->
            let pred =
              List.find_exn preds ~f:(fun (p : QFL.Pred.t) ->
                  Ident.tvar_equal p.name name)
            in
            box_formulas pred.args box)
      in
      if closed ?state_guard ~is_valid ~preds ~query_apps ~body_apps inv_formulas
      then Some (guard, str_of st)
      else None
  in
  (* the real reading's boxes; the integer reading's only when they differ,
     proved at the integer states, the real ones kept if that fails: on a
     problem where the integer reading changes nothing, the analysis and its
     SMT questions are those of the real reading *)
  let st = analyse ~integers:false in
  if List.is_empty positions then prove st
  else
    let st_int = analyse ~integers:true in
    if equal_st st_int st then prove st
    else
      match prove ~state_guard st_int with
      | Some _ as res -> res
      | None -> prove st
