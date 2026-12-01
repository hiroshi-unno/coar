(* Closed-form polynomial candidates for a total integer recursive function.

   The guess of a guess-then-check method: values of the function at sample
   points of a region are computed by unfolding its definition, a polynomial
   of bounded degree is fitted to them exactly, and the fit is offered as a
   candidate lemma [B(x) => L * v = P(x)] (with [v] the function's value).
   Nothing here is a proof: the candidates are proved, or dropped, by the
   induction over the function's termination measure that proves the other
   lemmas ([RecFunReconstruct.prove_lemmas]), so an error anywhere in this
   module can cost a lemma but never record a false one.

   Method.  Fitting a polynomial of degree at most [d] to observed values by
   solving the linear system whose unknowns are the coefficients of the
   monomials of degree at most [d], one row per observation, is the guess of
   DIG (Nguyen, Kapur, Weimer, Forrest, "Using dynamic analysis to discover
   polynomial and array invariants", ICSE 2012, pp. 683-693,
   https://doi.org/10.1109/icse.2012.6227149) and of Guess-and-Check
   (Sharma, Gupta, Hariharan, Aiken, Liang, Nori, "A Data Driven Approach for
   Algebraic Loop Invariants", ESOP 2013, LNCS 7792, pp. 574-592,
   https://doi.org/10.1007/978-3-642-37036-6_31), there for loop invariants
   and checked by an SMT solver; here the object is a recursive function's
   value and the check is induction over its measure (Champion, Chiba,
   Kobayashi, Sato, "ICE-based refinement type discovery for higher-order
   functional programs", JAR 64(7), 2020).

   The procedure, with every bound a parameter and never a time:
   - thresholds: per formal [x], [0] and the constants [t] of the guard atoms
     over [x] alone read as [x <= t], [x >= t] or [x = t] (a strict bound
     moved by one), the first [thresholds] of them ordered by [|t|] then [t];
   - regions: every box [h_1 /\ .. /\ h_k] with [h_i] one of [true],
     [x_i >= t], [x_i <= t] for a threshold [t] of [x_i], fewest bounded
     formals first, then in the order of the per-formal choices; the first
     [max_regions];
   - samples: with [n = max_degree + 2], the product grid of [n] values per
     axis ([t, t+1, ..] under [x >= t], [t, t-1, ..] under [x <= t],
     [0, 1, -1, 2, ..] under [true]); every point evaluated within [fuel]
     unfoldings of the definition (per point, so that whether a region is
     fitted does not depend on the regions before it); a point not evaluated
     drops the region;
   - fit: exact Gaussian elimination over the rationals.  With at least
     [max_degree + 1] distinct values per axis the tensor grid's evaluation
     matrix has full column rank (the multivariate Vandermonde argument), so
     a consistent system has exactly one solution, and an inconsistent one
     gives no candidate;
   - held-out check: the fit is compared with the function at [n] further
     points of the region (the next [n] values along every axis, taken
     together); one difference drops it.  This is not about soundness: a
     grid symmetric about 0 fits an odd function by a false odd polynomial
     ([sum] on [true]: [0, +-1, +-2] give [6 v = x^3 + 5 x], false at 3),
     which the induction would drop, but which meanwhile takes a candidate
     slot and adds a nonlinear hypothesis to every other candidate's
     question;
   - integer form: [L] is the least common multiple of the coefficients'
     denominators and [P] the fit times [L], so the candidate is a formula of
     integer arithmetic;
   - at most [max_candidates] candidates, in region order.  Subsumption
     ([subsumed]) is applied only to proved candidates: before the check it
     could drop a smaller region's true lemma for a larger region's equal fit
     that the check then refutes. *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld

type bounds = {
  max_degree : int;  (** total degree of [P] *)
  max_arity : int;  (** formals; a function with more gets no candidate *)
  thresholds : int;  (** thresholds per formal, [0] included *)
  max_regions : int;
  max_candidates : int;
  fuel : int;  (** unfoldings per sample point *)
}
(** The procedure's bounds, all positive. *)

(** One conjunct of a region, for one formal. *)
type bound = Top | Ge of int | Le of int

let is_top = function Top -> true | Ge _ | Le _ -> false

type candidate = { region : bound list; l : Z.t; poly : (int list * Z.t) list }
(** [region => l * v = sum (c * x^e)] over the formals in order: [poly] lists
    the monomials with a non-zero coefficient, each as its exponent vector (one
    exponent per formal) and coefficient, in [monomials]'s order; [l] is
    positive. *)

(* ---------------------------------------------------------------------- *)
(* Thresholds and regions                                                  *)

(* [x]'s coefficient and the constant of the integer term [t] when [t] is
   affine in [x] alone (integer literals, [x], [+], [-], unary minus, and a
   product with a literal factor); [None] otherwise. *)
let rec affine_in x t =
  let both a b k =
    match (affine_in x a, affine_in x b) with
    | Some p, Some q -> k p q
    | _ -> None
  in
  match t with
  | Term.Var (y, _, _) when Ident.tvar_equal x y -> Some (Z.one, Z.zero)
  | Term.FunApp (T_int.Int n, [], _) -> Some (Z.zero, n)
  | Term.FunApp (T_int.Add, [ a; b ], _) ->
      both a b (fun (a1, c1) (a2, c2) -> Some (Z.add a1 a2, Z.add c1 c2))
  | Term.FunApp (T_int.Sub, [ a; b ], _) ->
      both a b (fun (a1, c1) (a2, c2) -> Some (Z.sub a1 a2, Z.sub c1 c2))
  | Term.FunApp (T_int.Neg, [ a ], _) ->
      Option.map (affine_in x a) ~f:(fun (a1, c1) -> (Z.neg a1, Z.neg c1))
  | Term.FunApp (T_int.Mul, [ a; b ], _) ->
      both a b (fun (a1, c1) (a2, c2) ->
          if Z.equal a1 Z.zero then Some (Z.mul c1 a2, Z.mul c1 c2)
          else if Z.equal a2 Z.zero then Some (Z.mul a1 c2, Z.mul c1 c2)
          else None)
  | _ -> None

(* The threshold an atom gives formal [x]: [a x + c >= 0] with [a > 0] reads
   [x >= ceil(-c / a)], with [a < 0] reads [x <= floor(c / -a)]; [a x + c = 0]
   reads [x = -c / a] when [a] divides [c]. *)
let threshold_of_atom x atom =
  let ge_zero (a, c) =
    if Z.gt a Z.zero then Some (Z.cdiv (Z.neg c) a)
    else if Z.lt a Z.zero then Some (Z.fdiv c (Z.neg a))
    else None
  in
  let diff l r =
    Option.bind (affine_in x l) ~f:(fun (a1, c1) ->
        Option.map (affine_in x r) ~f:(fun (a2, c2) ->
            (Z.sub a1 a2, Z.sub c1 c2)))
  in
  let neg (a, c) = (Z.neg a, Z.neg c) in
  let pred1 (a, c) = (a, Z.pred c) in
  let t =
    match atom with
    | Atom.App (Predicate.Psym psym, [ l; r ], _) -> (
        match diff l r with
        | None -> None
        | Some ac -> (
            match psym with
            | T_int.Geq -> ge_zero ac
            | T_int.Gt -> ge_zero (pred1 ac)
            | T_int.Leq -> ge_zero (neg ac)
            | T_int.Lt -> ge_zero (pred1 (neg ac))
            | T_bool.Eq | T_bool.Neq ->
                let a, c = ac in
                if Z.equal a Z.zero || not (Z.divisible c a) then None
                else Some (Z.neg (Z.divexact c a))
            | _ -> None))
    | _ -> None
  in
  Option.bind t ~f:(fun t -> if Z.fits_int t then Some (Z.to_int t) else None)

(* The atoms of the conditions of [body]'s [ite]s. *)
let guard_atoms body =
  let acc = ref [] in
  let rec walk = function
    | Term.FunApp (T_bool.IfThenElse, [ c; a; b ], _) ->
        let pos, neg = Term.atoms_of c in
        acc := Set.to_list pos @ Set.to_list neg @ !acc;
        walk c;
        walk a;
        walk b
    | Term.FunApp (_, args, _) -> List.iter args ~f:walk
    | Term.LetTerm (_, _, def, body, _) ->
        walk def;
        walk body
    | Term.Var _ -> ()
  in
  walk body;
  List.rev !acc

(** [thresholds_of ~bound x atoms]: [0] and the thresholds [atoms] give [x],
    without repetition, ordered by absolute value then value, the first [bound].
*)
let thresholds_of ~bound x atoms =
  0 :: List.filter_map atoms ~f:(threshold_of_atom x)
  |> List.dedup_and_sort ~compare:(fun a b ->
      match Int.compare (abs a) (abs b) with 0 -> Int.compare a b | c -> c)
  |> fun ts -> List.take ts bound

(** [regions ~max_regions ts]: given the thresholds of each formal, the regions
    in the procedure's order (fewest bounded formals first, then
    lexicographically by the per-formal choice [Top, Ge t1, Le t1, Ge t2, ..]),
    the first [max_regions]. *)
let regions ~max_regions (ts : int list list) =
  let choices =
    List.map ts ~f:(fun ts ->
        Top :: List.concat_map ts ~f:(fun t -> [ Ge t; Le t ]))
  in
  let indexed = List.map choices ~f:(List.mapi ~f:(fun i c -> (i, c))) in
  let rec product = function
    | [] -> [ [] ]
    | cs :: rest ->
        let tails = product rest in
        List.concat_map cs ~f:(fun c -> List.map tails ~f:(fun tl -> c :: tl))
  in
  product indexed
  |> List.map ~f:(fun r -> (List.count r ~f:(fun (_, c) -> not (is_top c)), r))
  |> List.stable_sort ~compare:(fun (n1, r1) (n2, r2) ->
      match Int.compare n1 n2 with
      | 0 -> List.compare (fun (i, _) (j, _) -> Int.compare i j) r1 r2
      | c -> c)
  |> Fn.flip List.take max_regions
  |> List.map ~f:(fun (_, r) -> List.map r ~f:snd)

(* ---------------------------------------------------------------------- *)
(* Samples and the fit                                                     *)

(** The [i]-th value (from 0) along an axis bounded by [b]. *)
let axis_value b i =
  match b with
  | Ge t -> t + i
  | Le t -> t - i
  | Top -> if i % 2 = 0 then -(i / 2) else (i + 1) / 2

(** The product grid of [n] values per axis of [region], in a fixed order. *)
let grid ~n region =
  let rec go = function
    | [] -> [ [] ]
    | b :: rest ->
        let tails = go rest in
        List.concat_map
          (List.init n ~f:(axis_value b))
          ~f:(fun v -> List.map tails ~f:(fun tl -> v :: tl))
  in
  go region

(** The [n] held-out points of [region]: the [j]-th takes the [(n + j)]-th value
    along every axis. *)
let held_out ~n region =
  List.init n ~f:(fun j -> List.map region ~f:(fun b -> axis_value b (n + j)))

(** The exponent vectors of the monomials in [k] variables of total degree at
    most [d], by degree and then lexicographically (descending in the first
    variable). *)
let monomials ~k ~d =
  let rec of_degree k d =
    if k = 0 then if d = 0 then [ [] ] else []
    else
      List.concat_map
        (List.init (d + 1) ~f:(fun i -> d - i))
        ~f:(fun e ->
          List.map (of_degree (k - 1) (d - e)) ~f:(fun tl -> e :: tl))
  in
  List.concat_map (List.init (d + 1) ~f:Fn.id) ~f:(of_degree k)

let eval_monomial point exps =
  List.fold2_exn point exps ~init:Z.one ~f:(fun acc x e ->
      Z.mul acc (Z.pow (Z.of_int x) e))

(** [solve rows]: the unique solution over the rationals of the system whose
    rows are [(coefficients, right-hand side)], all rows of one length; [None]
    when the system is inconsistent or has more than one solution. Exact
    Gaussian elimination. *)
let solve (rows : (Q.t array * Q.t) list) : Q.t array option =
  match rows with
  | [] -> None
  | (r0, _) :: _ ->
      let ncols = Array.length r0 in
      let m =
        Array.of_list_map rows ~f:(fun (a, b) ->
            Array.append (Array.copy a) [| b |])
      in
      let nrows = Array.length m in
      let pivot_row = ref 0 in
      let pivots = Array.create ~len:ncols (-1) in
      for col = 0 to ncols - 1 do
        if !pivot_row < nrows then
          match
            Array.findi
              (Array.sub m ~pos:!pivot_row ~len:(nrows - !pivot_row))
              ~f:(fun _ r -> not (Q.equal r.(col) Q.zero))
          with
          | None -> ()
          | Some (off, _) ->
              let p = !pivot_row + off in
              let tmp = m.(p) in
              m.(p) <- m.(!pivot_row);
              m.(!pivot_row) <- tmp;
              let prow = m.(!pivot_row) in
              let inv = Q.inv prow.(col) in
              Array.iteri prow ~f:(fun j x -> prow.(j) <- Q.mul x inv);
              Array.iteri m ~f:(fun i r ->
                  if i <> !pivot_row && not (Q.equal r.(col) Q.zero) then
                    let factor = r.(col) in
                    Array.iteri r ~f:(fun j x ->
                        r.(j) <- Q.sub x (Q.mul factor prow.(j))));
              pivots.(col) <- !pivot_row;
              incr pivot_row
      done;
      let consistent =
        Array.for_alli m ~f:(fun i r ->
            i < !pivot_row || Q.equal r.(ncols) Q.zero)
      in
      if (not consistent) || Array.exists pivots ~f:(fun p -> p < 0) then None
      else Some (Array.map pivots ~f:(fun p -> m.(p).(ncols)))

(** [fit ~k ~d samples]: the polynomial of total degree at most [d] in [k]
    variables taking the value at every sample point, as its coefficients over
    [monomials ~k ~d]; [None] when no such polynomial exists or it is not
    unique. *)
let fit ~k ~d (samples : (int list * Z.t) list) =
  let monos = monomials ~k ~d in
  let rows =
    List.map samples ~f:(fun (point, value) ->
        ( Array.of_list_map monos ~f:(fun e ->
              Q.of_bigint (eval_monomial point e)),
          Q.of_bigint value ))
  in
  Option.map (solve rows) ~f:(fun coeffs ->
      List.zip_exn monos (Array.to_list coeffs))

(** The integer form of a fit: [(l, poly)] with [l] the least common multiple of
    the denominators and [poly] the non-zero coefficients times [l]. *)
let integer_form (coeffs : (int list * Q.t) list) =
  let l =
    List.fold coeffs ~init:Z.one ~f:(fun acc (_, q) -> Z.lcm acc (Q.den q))
  in
  ( l,
    List.filter_map coeffs ~f:(fun (e, q) ->
        let c = Q.mul q (Q.of_bigint l) in
        if Q.equal c Q.zero then None else Some (e, Q.num c)) )

(** [l * f(point) = poly(point)]. *)
let holds_at { l; poly; _ } point value =
  Z.equal (Z.mul l value)
    (List.fold poly ~init:Z.zero ~f:(fun acc (e, c) ->
         Z.add acc (Z.mul c (eval_monomial point e))))

(* ---------------------------------------------------------------------- *)
(* The guess                                                               *)

type stats = { mutable regions : int; mutable fitted : int }
(** What a guess did, for the trace: the regions tried and those fitted (a
    consistent system, before the held-out check). *)

(** [guess ~bounds ~eval ~arity ~atoms]: the candidates of a function of [arity]
    integer formals whose guards' atoms are [atoms] (over the formals [xs]) and
    whose value at a point [eval] computes ([None]: not evaluated within the
    bounds). Assumes [eval] returns the function's value whenever it returns
    [Some]; a wrong value can only produce a false candidate. Guarantees at most
    [bounds.max_candidates] candidates, each with a region of [arity] conjuncts,
    [l > 0], and a polynomial agreeing with [eval] at every grid and held-out
    point of its region; [stats] counts the regions tried and fitted. *)
let guess ~stats ~bounds ~(eval : int list -> Z.t option) ~xs ~atoms =
  let k = List.length xs in
  if k = 0 || k > bounds.max_arity then []
  else
    let d = bounds.max_degree in
    let n = d + 2 in
    let ts =
      List.map xs ~f:(fun x -> thresholds_of ~bound:bounds.thresholds x atoms)
    in
    let regions = regions ~max_regions:bounds.max_regions ts in
    let rec go acc left = function
      | [] -> List.rev acc
      | _ when left <= 0 -> List.rev acc
      | region :: rest -> (
          stats.regions <- stats.regions + 1;
          let sample point = Option.map (eval point) ~f:(fun v -> (point, v)) in
          let samples = List.map (grid ~n region) ~f:sample in
          if List.exists samples ~f:Option.is_none then go acc left rest
          else
            match fit ~k ~d (List.filter_opt samples) with
            | None -> go acc left rest
            | Some coeffs ->
                stats.fitted <- stats.fitted + 1;
                let l, poly = integer_form coeffs in
                let cand = { region; l; poly } in
                if
                  List.for_all (held_out ~n region) ~f:(fun p ->
                      match eval p with
                      | Some v -> holds_at cand p v
                      | None -> false)
                then go (cand :: acc) (left - 1) rest
                else go acc left rest)
    in
    go [] bounds.max_candidates regions

(** [eval_of_fenv ~fuel ~fenv f formals]: [f]'s value at an integer point by
    ground unfolding of the definitions in [fenv], at most [fuel] unfoldings;
    [None] when the unfolding stops or the result is not an integer literal. *)
let eval_of_fenv ~fuel ~fenv f (formals : sort_env_list) sret point =
  let app =
    Term.mk_fvar_app f (List.map formals ~f:snd) sret
      (List.map point ~f:T_int.from_int)
  in
  match Evaluator.unfold_rec_term_why ~fuel ~fenv app with
  | Ok t when T_int.is_int t -> Some (T_int.let_int t)
  | Ok _ | Error _ -> None

(** The candidates of [f] in [fenv] (steps above), [[]] unless every formal and
    the result are integers. *)
let candidates ?stats ~bounds ~fenv f =
  match Map.Poly.find fenv f with
  | None -> []
  | Some (formals, sret, body, _, _) ->
      if
        not
          (Term.is_int_sort sret
          && List.for_all formals ~f:(fun (_, s) -> Term.is_int_sort s))
      then []
      else
        guess
          ~stats:(Option.value stats ~default:{ regions = 0; fitted = 0 })
          ~bounds
          ~eval:(eval_of_fenv ~fuel:bounds.fuel ~fenv f formals sret)
          ~xs:(List.map formals ~f:fst) ~atoms:(guard_atoms body)

(* ---------------------------------------------------------------------- *)
(* Formulas and subsumption                                                *)

(* the conjuncts of a region's box over [formals], none for [Top] *)
let region_conjuncts ~(formals : sort_env_list) region =
  let vars = List.map formals ~f:(fun (x, s) -> Term.mk_var x s) in
  List.filter_map (List.zip_exn region vars) ~f:(fun (b, x) ->
      match b with
      | Top -> None
      | Ge t -> Some (Formula.geq x (T_int.from_int t))
      | Le t -> Some (Formula.leq x (T_int.from_int t)))

(** [region_formula ~formals c]: the box [B(xs)] of [c]'s region, [true] for
    the unbounded one. *)
let region_formula ~(formals : sort_env_list) c =
  Formula.and_of (region_conjuncts ~formals c.region)

(** [to_formula ~formals v c]: [B(xs) => l * v = P(xs)], or the equation alone
    when the region is [true]. *)
let to_formula ~(formals : sort_env_list) v { region; l; poly } =
  let vars = List.map formals ~f:(fun (x, s) -> Term.mk_var x s) in
  let conj = region_conjuncts ~formals region in
  let mono (e, c) =
    let factors =
      List.concat
        (List.map2_exn e vars ~f:(fun e x -> List.init e ~f:(fun _ -> x)))
    in
    match factors with
    | [] -> T_int.mk_int c
    | f :: fs ->
        let p = T_int.mk_prod f fs in
        if Z.equal c Z.one then p else T_int.mk_mul (T_int.mk_int c) p
  in
  let rhs =
    match List.map poly ~f:mono with
    | [] -> T_int.zero ()
    | t :: ts -> T_int.mk_sum t ts
  in
  let lhs = if Z.equal l Z.one then v else T_int.mk_mul (T_int.mk_int l) v in
  let eq = Formula.eq lhs rhs in
  if List.is_empty conj then eq else Formula.mk_imply (Formula.and_of conj) eq

let box_le b b' =
  match (b, b') with
  | _, Top -> true
  | Ge t, Ge t' -> t >= t'
  | Le t, Le t' -> t <= t'
  | _ -> false

let same_form c c' =
  Z.equal c.l c'.l
  && List.equal
       (fun (e, a) (e', a') -> List.equal Int.equal e e' && Z.equal a a')
       c.poly c'.poly

(** [subsumed cs]: [cs] without each member whose region lies inside another
    member's region with the same [l] and polynomial (box inclusion), the first
    of equal ones kept. For proved candidates only: the dropped member is
    implied by the kept one. *)
let subsumed cs =
  let arr = Array.of_list cs in
  List.filteri cs ~f:(fun i c ->
      not
        (Array.existsi arr ~f:(fun j c' ->
             i <> j && same_form c c'
             && List.for_all2_exn c.region c'.region ~f:box_le
             && ((not (List.for_all2_exn c'.region c.region ~f:box_le)) || j < i))))

let str_of ~(formals : sort_env_list) c =
  Formula.str_of
    (to_formula ~formals (Term.mk_var (Ident.Tvar "v") T_int.SInt) c)
