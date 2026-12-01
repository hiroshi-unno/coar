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
   integer index it introduces (a fresh variable).  [split_qualifiers facts
   bounds params_x] returns formulas of the same shape closed over [params_x],
   without a limit.

   AT AN OFFSET (the [~offsets] switch of [facts_of], off unless asked
   for).  A C program whose array lives in a flat memory reaches
   here with every access at [c + i]: [c] the block's base, a constant once an
   optimiser has propagated the allocator's result, and [i] the loop counter.
   With the switch on, an index that is [c + i] for an integer constant [c]
   and an integer variable [i] is read as [i] at offset [c]: the fact's cell
   is [ph_arr[c + ph_idx]] instead of [ph_arr[ph_idx]], and the qualifier is
   [forall j. lo <= j < hi => f(a[c + j], j)] -- the range is over the counter,
   which is the same set of models as the range [c + lo <= m < c + hi] over the
   memory's indices ([j |-> c + j] is a bijection) and keeps every range end a
   parameter or a constant.  The write-loop argument above goes through
   unchanged: the cells [c + j] for [j < i] differ from [c + i] because integer
   addition is injective in each argument.  An offset with a variable in it is
   not read (its variables are clause-local, and nothing here maps them to an
   unknown's parameters).  Two more things change with the switch: a read of
   a write at the same index, [select (store a e v) e], is read as [v] before
   the atoms are read (exact by read-over-write: a write loop's guard can be
   stated on the cell it has just written); and a READ fact whose atom holds
   an if-then-else is kept (see [facts_of]).  The ranges are those of the
   switch off.  Nothing here decides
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

(* [Some (c, i)] when the integer term [e] is [c + i] for an integer constant
   [c] and an integer variable [i], up to the order and grouping of the
   summands (an affine form with exactly one variable, of coefficient 1);
   [c = 0] for a bare variable.  [None] for any other term, an index whose
   offset has a variable in it included. *)
let affine_index_of e =
  match int_var_of e with
  | Some x -> Some (Z.zero, x)
  | None -> (
      if not (Term.is_int_sort (Term.sort_of e)) then None
      else
        match Affine.of_term (Logic.ExtTerm.of_old_term e) with
        | None -> None
        | Some aff -> (
            match Affine.vars aff with
            | [ x ] -> (
                match Affine.get_coeff_of x aff with
                | Some c when Z.equal c Z.one ->
                    Some
                      ( Affine.eval ~default_value:(Some Z.zero) Map.Poly.empty
                          (Affine.remove x aff),
                        x )
                | _ -> None)
            | _ -> None))

(* [phi] with every read of a write at the syntactically same index,
   [select (store a e v) e], replaced by [v]: an exact rewrite by the
   read-over-write axiom. *)
let read_over_write phi =
  Formula.map_term phi ~f:(function
    | Term.FunApp
        ( T_array.ASelect _,
          [ Term.FunApp (T_array.AStore _, [ _; e; v ], _); e' ],
          _ )
      when Stdlib.(e = e') ->
        v
    | t -> t)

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
   index variables alone gives its bound constants.

   With [~offsets], an index [c + i] ([affine_index_of]) is read as [i] at
   offset [c], the cell being [ph_arr[c + ph_idx]], and the atoms are read
   after [read_over_write].  Each fact is returned as
   [(write, sort, off, f)]: whether a write gave it, the array sort it is
   filed under, the offset of the cell it reads (0 without [~offsets]) and the
   fact. *)
let of_clause ~offsets phi =
  (* the formula the atoms and the reads are read from; with [~offsets] the
     reads are taken from the rewritten formula too, so that a read and the
     atoms it is looked for in are the same terms *)
  let phi_r = if offsets then read_over_write phi else phi in
  let atoms =
    let pos, neg = Formula.atoms_of phi_r in
    Set.to_list @@ Set.filter (Set.union pos neg) ~f:(Fn.non Atom.is_pvar_app)
  in
  let index_of i =
    if offsets then affine_index_of i
    else Option.map (int_var_of i) ~f:(fun x -> (Z.zero, x))
  in
  let facts = ref [] and idx_vars = ref Set.Poly.empty in
  let add ~write sort off f = facts := (write, sort, off, f) :: !facts in
  let j = Term.mk_var ph_idx T_int.SInt in
  let cell sort off =
    match int_indexed sort with
    | Some se ->
        Some
          (T_array.mk_select T_int.SInt se (Term.mk_var ph_arr sort)
             (if Z.equal off Z.zero then j
              else T_int.mk_add (T_int.mk_int off) j))
    | None -> None
  in
  let on_store = function
    | Term.FunApp (T_array.AStore (si, se), [ _a; i; v ], _) -> (
        let sort = T_array.SArray (si, se) in
        match
          Option.bind (index_of i) ~f:(fun (off, xi) ->
              Option.map (cell sort off) ~f:(fun c -> (off, xi, c)))
        with
        | None -> ()
        | Some (off, xi, c) -> (
            idx_vars := Set.add !idx_vars xi;
            match v with
            | Term.Var (xv, _, _) ->
                List.iter atoms ~f:(fun atm ->
                    let tvs = Atom.tvs_of atm in
                    if
                      Set.mem tvs xv
                      && Set.is_subset tvs ~of_:(Set.Poly.of_list [ xv; xi ])
                    then
                      add ~write:true sort off
                        (Formula.mk_atom
                        @@ Atom.subst
                             (Map.Poly.of_alist_exn [ (xv, c); (xi, j) ])
                             atm))
            | _ ->
                if Set.is_subset (Term.tvs_of v) ~of_:(Set.Poly.singleton xi)
                then
                  add ~write:true sort off
                    (Formula.eq c (Term.subst (Map.Poly.singleton xi j) v))))
    | _ -> ()
  in
  let on_select = function
    | Term.FunApp (T_array.ASelect (si, se), [ a; i ], _) as rd -> (
        let sort = T_array.SArray (si, se) in
        match (a, index_of i, int_indexed sort) with
        | Term.Var (xa, _, _), Some (off, xi), Some _ ->
            idx_vars := Set.add !idx_vars xi;
            let sub =
              Map.Poly.of_alist_exn [ (xa, Term.mk_var ph_arr sort); (xi, j) ]
            in
            List.iter atoms ~f:(fun atm ->
                let tvs = Atom.tvs_of atm in
                if
                  Set.is_subset tvs ~of_:(Set.Poly.of_list [ xa; xi ])
                  && Set.mem tvs xa && contains_term atm rd
                then
                  add ~write:false sort off
                    (Formula.mk_atom @@ Atom.subst sub atm))
        | _ -> ())
    | _ -> ()
  in
  (* the stores are taken from [phi] itself: a write that occurs only under a
     read of it at the same index is gone from [phi_r] *)
  if offsets then (
    Formula.iter_term phi ~f:on_store;
    Formula.iter_term phi_r ~f:on_select)
  else
    Formula.iter_term phi ~f:(fun t ->
        on_store t;
        on_select t);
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
   disequation about the value alone ([a[j] = 42]) included.  [off] is the
   fact's own offset: a read [a[c + j]] at that offset counts as the cell,
   like [a[j]] (and at offset 0 only [a[j]] itself does). *)
let value_only_inequality ~off f =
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
          | Term.FunApp (T_array.ASelect _, [ Term.Var (a, _, _); idx ], _)
            when (not (Z.equal off Z.zero))
                 && Ident.tvar_equal a ph_arr
                 && (match affine_index_of idx with
                    | Some (c, j) -> Z.equal c off && Ident.tvar_equal j ph_idx
                    | None -> false) ->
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
   array.

   With [~offsets] (facts at an offset, see [of_clause]) filter (1) spares a
   READ fact: an atom holding an if-then-else that contains a read is the
   read's own guard, and a loop that only reads the array steps one way or the
   other on exactly that guard -- in a flat memory, the signed reading
   [ite(w >= 2^31, w - 2^32, w) >= 0] of a cell [w] whose type range is
   [-2^31 <= w < 2^32].  Its decomposition does not survive the other filters:
   it is [0 <= w <= 2^31 - 1] under that range, and the upper end is a
   type-range fact, dropped by (2), while [w >= 0] alone admits a cell in
   [2^31, 2^32), which the loop reads as negative.  The write's guards with an
   if-then-else are still dropped: the reading loop needs only its own guard.
   On a reproducer of that shape (SV-COMP's [array12_alloca], its reduced
   problem with the universals placed by hand) the guard whole as the cell
   fact answered in about 2 s, and the sign fact alone timed out at 300 s.
   The alternative -- keeping the type-range end [2^31 - 1] beside a kept sign
   fact of the same cell -- needs the two halves conjoined by the template,
   and recognising that end in each of the frontend's forms. *)
let facts_of ?(offsets = false) phis =
  let facts, bounds =
    List.unzip @@ List.map phis ~f:(of_clause ~offsets)
  in
  let facts = List.concat facts in
  let content_sorts =
    List.filter_map facts ~f:(fun (write, sort, off, f) ->
        if
          write
          && (not (has_ite f))
          && Option.is_none (value_only_inequality ~off f)
        then Some sort
        else None)
  in
  let keep (write, sort, off, f) =
    ((not (has_ite f)) || (offsets && not write))
    &&
    match value_only_inequality ~off f with
    | None -> true
    | Some true -> false
    | Some false -> List.mem content_sorts sort ~equal:Stdlib.( = )
  in
  let facts =
    List.filter facts ~f:keep
    |> List.fold ~init:[] ~f:(fun acc (_, sort, _, f) ->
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

(* The qualifier [forall j. j < lo \/ hi <= j \/ f(a[j], j)] for each array
   parameter [a] of [params] that [facts] has facts for, each range of
   [ranges] and each fact, in that order; [j] is a fresh variable, so the
   free variables are [a] and those of the range ends. *)
let range_qualifiers facts (params : sort_env_list) ranges =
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
    List.take (range_qualifiers facts params ranges) limit

(* The piece-guard qualifiers of a well-founded unknown, over the parameters
   [params_x] of the first state of the pair it relates.  For each integer
   parameter [p] of [params_x] and each split point [e] in [p] and [p + 1]:
   the lower range [0 <= j < e], and the upper ranges [e <= j < hi] with [hi]
   an integer parameter of [params_x] other than [p] or a bound constant; the
   qualifiers are [range_qualifiers] of those ranges, each range offered once.

   Why: a ranking function whose case split depends on where in an array the
   cells with some fact lie relative to a moving position [p] -- a token at
   [p] that will still visit the cells [0 .. p] and has passed those above --
   is affine in each case, and the cases are [exists j. 0 <= j <= p /\ not
   f(a[j], j)] and [exists j. p < j < hi /\ not f(a[j], j)], the negations of
   universals over [0, p + 1) and [p + 1, hi).  [qualifiers] ends a range at a
   parameter, never one past it, so the cell at [p] falls on the wrong side of
   every split it offers; and for a relation over two states it mixes the two
   states' parameters in one range, which the well-founded template drops.
   The template's guard hole offers each qualifier and its negation.

   Every free variable of a result is in [params_x]; nothing here decides
   anything, as for [qualifiers]. *)
let split_qualifiers (facts, bounds) (params_x : sort_env_list) =
  if List.is_empty facts then []
  else
    let ints =
      List.filter_map params_x ~f:(fun (x, s) ->
          if Term.is_int_sort s then Some (Term.mk_var x s) else None)
    in
    let consts = List.map bounds ~f:T_int.mk_int in
    let ranges =
      List.concat_map ints ~f:(fun p ->
          let his =
            List.filter ints ~f:(fun q -> not (Stdlib.( = ) q p)) @ consts
          in
          List.concat_map
            [ p; T_int.mk_add p (T_int.one ()) ]
            ~f:(fun e ->
              (T_int.zero (), e)
              :: List.filter_map his ~f:(fun hi ->
                  if Stdlib.(hi = e) then None else Some (e, hi))))
      |> List.fold ~init:[] ~f:(fun acc r ->
          if List.mem acc r ~equal:Stdlib.( = ) then acc else r :: acc)
      |> List.rev
    in
    range_qualifiers facts params_x ranges
