(* Prefix frame facts of counted recursive functions.

   SHAPE.  A recursive definition [f(x_1, .., x_n)] that is COUNTED at
   position [p] with bound [c] ([PCSP.RecFunGraph.counted_of]: the body is
   [ite (x_p <= c) base step], [base] free of [f], [step] calling [f] once,
   as [f(x_1, .., x_p - 1, .., x_n)]) is PREFIX-READING at a sequence
   position [q <> p] when
     - [base] does not mention [x_q], and
     - in [step], [x_q] occurs only as the [q]-th argument of the recursive
       call and as [seq.nth x_q (x_p + d)] for an integer numeral [d] with
       [-(c + 1) <= d <= -1].
   A sum over the first [k] items, [sum(s, k) = ite (k <= 0) 0
   (sum(s, k - 1) + s[k - 1])], is the example: [c = 0], [d = -1].

   THE THEOREM.  For such [f] and [q], in every model of the theories (and
   whatever value an out-of-range [seq.nth] takes in it), for every [j] and
   all arguments [a], [b] that differ at most at position [q]:
     (forall i. 0 <= i < j => nth(a_q, i) = nth(b_q, i))
       => f(a with x_p := j) = f(b with x_p := j).
   Proof, by induction on [max(0, j - c)]: for [j <= c] both sides are
   [base], which does not read [x_q].  For [j > c] both sides are [step] at
   [j]; its reads [nth(x_q, j + d)] have [0 <= c + 1 + d <= j + d < j], so
   they are in [0, j) and agree; its recursive call is at [j - 1], where the
   hypothesis still holds on the smaller range, so the calls agree by
   induction; every other subterm is the same on both sides.

   THE FACTS.  For an application [f(.., P ++ Q, ..)] (at position [q], the
   concatenation flattened, [P] any proper prefix of its operands) the
   theorem at [j = len P], [a_q = P ++ Q], [b_q = P] gives
     f(.., P ++ Q, .., len P, ..) = f(.., P, .., len P, ..)
   since [nth(P ++ Q, i) = nth(P, i)] for [0 <= i < len P] in every model.
   Each fact is valid, so [facts => phi] is valid exactly when [phi] is: the
   rewrite [with_prefix_facts] keeps a validity question's answer in every
   model, and gives the solver the instance of an induction it does not do
   (a sum over [s ++ [x]] at [len s + 1] unfolds once to the sum over
   [s ++ [x]] at [len s], which the fact equates with the sum over [s]).

   CONTRACT.  [with_prefix_facts ~fenv phi] returns [phi] physically when it
   finds no fact, and otherwise [(f_1 /\ .. /\ f_m) => phi] where every [f_i]
   is an equation between applications of a function of [fenv] at terms
   whose variables are free in [phi] (no capture).  At most [max_facts]
   facts.  Raises nothing but asynchronous exceptions; draws no fresh
   names. *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld

let max_facts = 16

let is_var_named x = function
  | Term.Var (y, _, _) -> Ident.tvar_equal x y
  | _ -> false

let rec num = function
  | t when T_int.is_int t -> Some (T_int.let_int t)
  | Term.FunApp (T_int.Neg, [ t ], _) -> Option.map (num t) ~f:Z.neg
  | _ -> None

(* [Some d] when [t] is [k + d] for an integer numeral [d] *)
let offset_from k t =
  match t with
  | Term.FunApp (T_int.Sub, [ a; n ], _) when is_var_named k a ->
      Option.map (num n) ~f:Z.neg
  | Term.FunApp (T_int.Add, [ a; n ], _) when is_var_named k a -> num n
  | Term.FunApp (T_int.Add, [ n; a ], _) when is_var_named k a -> num n
  | _ -> None

(* whether every occurrence of [x] in [t] is a read [seq.nth x (k + d)] with
   [lo <= d <= -1], or the [q]-th argument of a call of [name] *)
let rec reads_only_below ~name ~q ~k ~lo x t =
  match t with
  | Term.Var (y, _, _) -> not (Ident.tvar_equal x y)
  | Term.FunApp (T_seq.SqNth _, [ s; i ], _) when is_var_named x s -> (
      match offset_from k i with
      | Some d -> Z.leq lo d && Z.leq d Z.minus_one
      | None -> false)
  | Term.FunApp (FVar (g, _, _), args, _) when Ident.tvar_equal g name ->
      List.for_alli args ~f:(fun i a ->
          (i = q && is_var_named x a) || reads_only_below ~name ~q ~k ~lo x a)
  | Term.FunApp (_, args, _) ->
      List.for_all args ~f:(reads_only_below ~name ~q ~k ~lo x)
  | _ -> not (Set.mem (Term.tvs_of t) x)

(* the sequence positions at which a counted definition is prefix-reading,
   with the counter's position *)
let prefix_positions (d : PCSP.RecFunGraph.counted) =
  let k, _ = List.nth_exn d.params d.pos in
  let lo = Z.neg (Z.succ d.bound) in
  ( d.pos,
    List.filter_mapi d.params ~f:(fun q (x, s) ->
        if q = d.pos || not (T_seq.is_sseq s) then None
        else if Set.mem (Term.tvs_of d.base) x then None
        else if reads_only_below ~name:d.name ~q ~k ~lo x d.step then Some q
        else None) )

let rec flatten_concat = function
  | Term.FunApp (T_seq.SqConcat _, [ a; b ], _) ->
      flatten_concat a @ flatten_concat b
  | t -> [ t ]

let concat_left se = function
  | [] -> None
  | t :: ts -> Some (List.fold ts ~init:t ~f:(T_seq.mk_concat se))

let facts ~(fenv : FunEnv.t) phi =
  let defs = PCSP.RecFunGraph.counted_defs ~guarded_counter:true fenv in
  let positions =
    Map.Poly.filter_map defs ~f:(fun d ->
        match prefix_positions d with _, [] -> None | p -> Some p)
  in
  if Map.Poly.is_empty positions then []
  else
    let free = Formula.tvs_of phi in
    let apps =
      Set.to_list
      @@ Formula.filtered_terms_of phi ~f:(function
        | Term.FunApp (FVar (g, _, _), _, _) as t ->
            Map.Poly.mem positions g
            && Set.is_subset (Term.tvs_of t) ~of_:free
        | _ -> false)
    in
    List.concat_map apps ~f:(function
      | Term.FunApp (FVar (g, sargs, sret), args, _) -> (
          match Map.Poly.find positions g with
          | None -> []
          | Some (p, qs) ->
              List.concat_map qs ~f:(fun q ->
                  let s = List.nth_exn args q in
                  match (Term.sort_of s, flatten_concat s) with
                  | T_seq.SSeq se, (_ :: _ :: _ as ops) ->
                      List.filter_map
                        (List.init (List.length ops - 1) ~f:(fun i -> i + 1))
                        ~f:(fun n ->
                          Option.map (concat_left se (List.take ops n))
                            ~f:(fun pre ->
                              let len = T_seq.mk_len se pre in
                              let at s' =
                                List.mapi args ~f:(fun i a ->
                                    if i = p then len
                                    else if i = q then s'
                                    else a)
                              in
                              Formula.eq
                                (Term.mk_fvar_app g sargs sret (at s))
                                (Term.mk_fvar_app g sargs sret (at pre))))
                  | _ -> []))
      | _ -> [])
    |> List.dedup_and_sort ~compare:Stdlib.compare
    |> Fn.flip List.take max_facts

let with_prefix_facts ~fenv phi =
  match facts ~fenv phi with
  | [] -> phi
  | fs -> Formula.mk_imply (Formula.and_of fs) phi

(* at most this many unfoldings above the base per application *)
let max_unfoldings = 8

(** [phi] with every application of a counted recursive function of [fenv]
    ([PCSP.RecFunGraph.counted_of], guarded shape included) whose counter
    argument simplifies to a numeral [n] with [n - c <= max_unfoldings]
    replaced by its unfolding: [base] at the arguments where [n <= c], and
    [step] at [n] over the unfolding at [n - 1] above.  Exact: each step is
    the definition's own equation, which holds in every model of the
    definitions, so the result is equivalent to [phi] wherever the function
    means its definition.  What it buys: an application at a literal
    sequence and a numeral counter under a quantifier (a sum over
    [unit c] at 1) becomes a term with no recursive function, so a [sat]
    answer of a question about it is a model, which Z3's [sat] with a
    recursive function under a quantifier is not. *)
let unfold_numeral_counters ~(fenv : FunEnv.t) phi =
  let defs = PCSP.RecFunGraph.counted_defs ~guarded_counter:true fenv in
  if Map.Poly.is_empty defs then phi
  else
    let rec unfold t =
      match t with
      | Term.FunApp (FVar (g, _, _), args, _) -> (
          match Map.Poly.find defs g with
          | None -> t
          | Some (d : PCSP.RecFunGraph.counted) -> (
              let k =
                Ast.Evaluator.simplify_term (List.nth_exn args d.pos)
              in
              match num k with
              | Some n when Z.(leq (n - d.bound) (of_int max_unfoldings)) ->
                  if Z.leq n d.bound then
                    PCSP.RecFunGraph.instantiate d ~args ~counter:k d.base
                  else
                    Term.map_term true ~f:unfold
                      (PCSP.RecFunGraph.instantiate d ~args ~counter:k d.step)
              | _ -> t))
      | _ -> t
    in
    Ast.Evaluator.simplify (Formula.map_term ~f:unfold phi)
