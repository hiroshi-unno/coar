(* Bounded-universal qualifiers over integer-indexed arrays:

     forall j. lo <= j < hi => f(a[j], j)

   for an unknown with an array parameter [a], where the CELL FACT [f] is read
   off a write or a read of the problem and the range [lo, hi) is built from the
   unknown's own integer parameters and the constants that bound an index in the
   problem.

   This is the candidate shape of Fedyukovich, Prabhu, Madhukar and Gupta,
   "Quantified Invariants via Syntax-Guided Synthesis" (CAV 2019): a range read
   off a loop counter and a cell formula read off the loop body.  Why the shape
   is the right one for a loop that writes [a[i] := v] with [p(v, i)] at each
   step and increments [i]: [forall j. lo <= j < i => p(a[j], j)] holds when
   [i = lo] (the range is empty) and is preserved by the step (the cells below
   [i] are not written, and the cell at [i] receives a [v] with [p(v, i)]), so
   it is inductive whatever the trip count.  A loop bounded by a constant [K]
   leaves [i = K] at its exit, and the following code needs the same fact over
   [lo <= j < K], which is why the constants are range ends as well.

   Contract.  [facts_of] reads clauses (formulas in which an unknown's
   application is an atom) and returns cell facts: formulas whose free
   variables are exactly the placeholder array [ph_arr] (of the array sort the
   fact is filed under) and the placeholder index [ph_idx] (an integer), never
   an unknown's application.  [qualifiers ~limit facts bounds params] returns
   at most [limit] closed-over-[params] formulas: every free variable of a
   qualifier is a parameter in [params], and its only binder is the one
   integer index it introduces (a fresh variable).  Nothing here decides
   anything: the qualifiers widen a hypothesis space, and every candidate built
   from them is checked against the clauses as any other, so they cannot bear
   on the soundness of a verdict. *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld

let ph_idx = Ident.Tvar "bounded_universal_idx"
let ph_arr = Ident.Tvar "bounded_universal_arr"

(* the integer variable a term is, if it is one *)
let int_var_of = function
  | Term.Var (x, s, _) when Term.is_int_sort s -> Some x
  | _ -> None

(* an integer-indexed array sort, with its element sort *)
let int_indexed = function
  | T_array.SArray (si, se) when Term.is_int_sort si -> Some se
  | _ -> None

(* The end a range [lo <= j < hi] takes at the bound an atom over the single
   integer variable [x] puts on [x]: for [l op r] with [l - r] affine as
   [c * x + d] and [c = 1] or [c = -1], the atom says [x op' b] with
   [b = -d * c] and [op'] the comparison [op], reversed when [c = -1].  A loop
   whose guard is [x < b], or whose exit is [x >= b], leaves [x = b] at the exit
   and has written the cells below [b], so the end is [b]; for [x <= b] and
   [x > b] it is [b + 1]; an equation or a disequation gives both. *)
let bound_constants x atm =
  match atm with
  | Atom.App (Predicate.Psym op, [ l; r ], _)
    when Term.is_int_sort (Term.sort_of l) -> (
      match Affine.of_term (Logic.ExtTerm.of_old_term (T_int.mk_sub l r)) with
      | None -> []
      | Some aff -> (
          match (Affine.vars aff, Affine.get_coeff_of x aff) with
          | [ y ], Some c
            when Ident.tvar_equal y x
                 && (Z.equal c Z.one || Z.equal c Z.minus_one) -> (
              let d =
                Affine.eval ~default_value:(Some Z.zero) Map.Poly.empty
                  (Affine.remove x aff)
              in
              let b = Z.neg (Z.mul d c) in
              let op =
                if Z.equal c Z.one then op
                else
                  match op with
                  | T_int.Lt -> T_int.Gt
                  | T_int.Gt -> T_int.Lt
                  | T_int.Leq -> T_int.Geq
                  | T_int.Geq -> T_int.Leq
                  | op -> op
              in
              match op with
              | T_int.Lt | T_int.Geq -> [ b ]
              | T_int.Leq | T_int.Gt -> [ Z.succ b ]
              | _ -> [ b; Z.succ b ])
          | _ -> []))
  | _ -> []

(* whether [t] occurs in the atom [atm] *)
let contains_term atm t =
  let found = ref false in
  Atom.iter_term atm ~f:(fun t' -> if Stdlib.(t' = t) then found := true);
  !found

(* The cell facts and the index bounds of one clause.  A write [store a i v]
   with [i] an integer variable gives, when [v] is a variable, every atom of
   the clause over [v] and [i] only that mentions [v], with [v] read as the
   cell's value and [i] as its index; and when [v] is a term over [i] alone,
   the equation of the cell with it.  A read [select a i] with [a] and [i]
   variables gives every atom over [a] and [i] only that contains the read,
   with [a] read as the array and [i] as the index.  An atom over one of those
   index variables alone gives its bound constants. *)
let of_clause phi =
  let atoms =
    let pos, neg = Formula.atoms_of phi in
    Set.to_list @@ Set.filter (Set.union pos neg) ~f:(Fn.non Atom.is_pvar_app)
  in
  let facts = ref [] and idx_vars = ref Set.Poly.empty in
  let add ~write sort f = facts := (write, sort, f) :: !facts in
  let cell sort =
    match int_indexed sort with
    | Some se ->
        Some
          (T_array.mk_select T_int.SInt se (Term.mk_var ph_arr sort)
             (Term.mk_var ph_idx T_int.SInt))
    | None -> None
  in
  let j = Term.mk_var ph_idx T_int.SInt in
  Formula.iter_term phi ~f:(function
    | Term.FunApp (T_array.AStore (si, se), [ _a; i; v ], _) -> (
        let sort = T_array.SArray (si, se) in
        match (int_var_of i, cell sort) with
        | Some xi, Some c -> (
            idx_vars := Set.add !idx_vars xi;
            match v with
            | Term.Var (xv, _, _) ->
                List.iter atoms ~f:(fun atm ->
                    let tvs = Atom.tvs_of atm in
                    if
                      Set.mem tvs xv
                      && Set.is_subset tvs ~of_:(Set.Poly.of_list [ xv; xi ])
                    then
                      add ~write:true sort
                        (Formula.mk_atom
                        @@ Atom.subst
                             (Map.Poly.of_alist_exn [ (xv, c); (xi, j) ])
                             atm))
            | _ ->
                if Set.is_subset (Term.tvs_of v) ~of_:(Set.Poly.singleton xi)
                then
                  add ~write:true sort
                    (Formula.eq c (Term.subst (Map.Poly.singleton xi j) v)))
        | _ -> ())
    | Term.FunApp (T_array.ASelect (si, se), [ a; i ], _) as rd -> (
        let sort = T_array.SArray (si, se) in
        match (a, int_var_of i, int_indexed sort) with
        | Term.Var (xa, _, _), Some xi, Some _ ->
            idx_vars := Set.add !idx_vars xi;
            List.iter atoms ~f:(fun atm ->
                let tvs = Atom.tvs_of atm in
                if
                  Set.is_subset tvs ~of_:(Set.Poly.of_list [ xa; xi ])
                  && Set.mem tvs xa && contains_term atm rd
                then
                  add ~write:false sort
                    (Formula.mk_atom
                    @@ Atom.subst
                         (Map.Poly.of_alist_exn
                            [ (xa, Term.mk_var ph_arr sort); (xi, j) ])
                         atm))
        | _ -> ())
    | _ -> ());
  let bounds =
    List.concat_map atoms ~f:(fun atm ->
        match Set.to_list (Atom.tvs_of atm) with
        | [ x ] when Set.mem !idx_vars x -> bound_constants x atm
        | _ -> [])
  in
  (!facts, bounds)

(* whether a term of [phi] is an if-then-else *)
let has_ite phi =
  let found = ref false in
  Formula.iter_term phi ~f:(function
    | Term.FunApp (T_bool.IfThenElse, _, _) -> found := true
    | _ -> ());
  !found

(* [Some large] when [f] is an inequality about the cell's value alone (the
   index occurs only inside the read [a[j]]: [a[j] <= -1],
   [a[j] <= 4294967295]), [large] telling whether one of its constants is at
   least [2^31 - 1] in magnitude; [None] for any other fact, an equation or a
   disequation about the value alone ([a[j] = 42]) included. *)
let value_only_inequality f =
  match f with
  | Formula.Atom
      ( Atom.App
          (Predicate.Psym T_int.(Leq | Geq | Lt | Gt), [ _; _ ], _),
        _ ) ->
      let without_reads =
        Formula.map_term f ~f:(function
          | Term.FunApp
              ( T_array.ASelect _,
                [ Term.Var (a, _, _); Term.Var (j, _, _) ],
                _ )
            when Ident.tvar_equal a ph_arr && Ident.tvar_equal j ph_idx ->
              T_int.zero ()
          | t -> t)
      in
      if Set.mem (Formula.tvs_of without_reads) ph_idx then None
      else
        let large = ref false in
        Formula.iter_term without_reads ~f:(function
          | Term.FunApp (T_int.Int c, [], _)
            when Z.geq (Z.abs c) (Z.of_string "2147483647") ->
              large := true
          | _ -> ());
        Some !large
  | _ -> None

(* The cell facts of [phis], filed by array sort, without repetition and
   without a fact whose negation is already filed (the template offers a
   qualifier and its negation alike), and the bound constants, sorted.

   Three kinds of fact are dropped.  (1) A fact with an if-then-else:
   [Formula.atoms_of] also returns the atoms of its conditions, which are facts
   of their own, while the whole atom is a frontend's encoding (an unsigned
   reading of a signed cell, a Boolean as an integer), and each extra fact
   multiplies the qualifiers by the ranges, every one of them a quantified
   question at every example the labelling evaluates.  (2) A TYPE-RANGE
   inequality about the value alone ([a[j] <= 4294967295],
   [a[j] >= 4294967296]): what a frontend states of every value of a 32-bit
   type holds of a whole array by construction rather than by a loop.  (3) A
   SIGN inequality about the value alone ([a[j] <= -1]) for an array sort no
   write gives a CONTENT fact -- one that is not a value-only inequality, such
   as [a[j] = 42] or [a[j] > j]: where every write stores an unconstrained
   input, the array's content is not computed by a loop, and a range fact
   about it made every question about the unknown quantified for nothing.

   Measured on SV-COMP unreach-call tasks through Athena's chain: offering (2)
   and (3) on [simple_array_index_value_4] (writes a nondet input; its
   invariant relates two moving indices) lost the answer the run gave without
   the family (TRUE 4 of 4 against 0 of 4 at 300 s, still 0 of 4 when only (2)
   was dropped), while the sign fact is what the initialisation loop of
   [standard_init1_ground-2] ([a[i] = 42] over a signed array read back as
   unsigned) needed: TRUE 4 of 4 with it, 0 of 4 when (3) was dropped for every
   array. *)
let facts_of phis =
  let facts, bounds = List.unzip @@ List.map phis ~f:of_clause in
  let facts = List.concat facts in
  let content_sorts =
    List.filter_map facts ~f:(fun (write, sort, f) ->
        if
          write && (not (has_ite f)) && Option.is_none (value_only_inequality f)
        then Some sort
        else None)
  in
  let keep (_, sort, f) =
    (not (has_ite f))
    &&
    match value_only_inequality f with
    | None -> true
    | Some true -> false
    | Some false -> List.mem content_sorts sort ~equal:Stdlib.( = )
  in
  let facts =
    List.filter facts ~f:keep
    |> List.fold ~init:[] ~f:(fun acc (_, sort, f) ->
        let f = Normalizer.normalize f in
        let nf = Normalizer.normalize (Formula.mk_neg f) in
        if
          List.exists acc ~f:(fun (s, g) ->
              Stdlib.(s = sort) && (Stdlib.(g = f) || Stdlib.(g = nf)))
        then acc
        else (sort, f) :: acc)
    |> List.rev
  in
  let bounds = List.dedup_and_sort ~compare:Z.compare (List.concat bounds) in
  (facts, bounds)

(* The qualifiers of an unknown with parameters [params]: for each parameter
   [a] of an array sort [facts] has facts for, each fact, and each range
   [lo <= j < hi] with [lo] zero or an integer parameter and [hi] an integer
   parameter or one of [bounds] (the two ends syntactically distinct), the
   formula [forall j. j < lo \/ hi <= j \/ f(a[j], j)].  The order is ranges
   ending at a parameter first, then the bound constants from the largest
   down, each with every fact in the order the facts were found; the first
   [limit] are returned. *)
let qualifiers ~limit (facts, bounds) (params : sort_env_list) =
  if limit <= 0 || List.is_empty facts then []
  else
    let ints =
      List.filter_map params ~f:(fun (x, s) ->
          if Term.is_int_sort s then Some (Term.mk_var x s) else None)
    in
    let los = T_int.zero () :: ints in
    let his = ints @ List.rev_map bounds ~f:(fun b -> T_int.mk_int b) in
    let ranges =
      List.concat_map his ~f:(fun hi ->
          List.filter_map los ~f:(fun lo ->
              if Stdlib.(lo = hi) then None else Some (lo, hi)))
    in
    let quals =
      List.concat_map params ~f:(fun (a, sa) ->
          let fs =
            List.filter_map facts ~f:(fun (s, f) ->
                if Stdlib.(s = sa) then Some f else None)
          in
          List.concat_map ranges ~f:(fun (lo, hi) ->
              List.map fs ~f:(fun f ->
                  let j = Ident.mk_fresh_tvar () in
                  let tj = Term.mk_var j T_int.SInt in
                  let body =
                    Formula.subst
                      (Map.Poly.of_alist_exn
                         [ (ph_arr, Term.mk_var a sa); (ph_idx, tj) ])
                      f
                  in
                  Formula.forall [ (j, T_int.SInt) ]
                  @@ Formula.or_of [ Formula.lt tj lo; Formula.geq tj hi; body ])))
    in
    List.take quals limit
