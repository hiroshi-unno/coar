(* Template lemmas for the stochastic Horn search: a piecewise-affine upper
   bound over the states, proposed from finitely many points and admitted
   only after an exact check that it is inductive.

   Setting.  The system and its operator F are those of
   [StochasticHornSearch]: per predicate P a body over P's arguments, read
   with 1 for top, 0 for bot, max, min, a case split, an expectation over a
   draw and the values of the predicates at the applications' arguments.  A
   point query asks whether the least model's value of predicate [init] at
   the rational point s0 is at most p.

   The candidate.  The case splits at the top of P's body (conditions over
   P's arguments met before any binder, the argument domain's split
   included) cut the argument space into cells, one per path, pairwise
   disjoint and covering the space.  A cell whose path ends in top is read
   as 1, one ending in bot as 0; every other cell (a template cell) is cut
   along a direction -- an argument that some application of P in the cell's
   body shifts by a nonzero constant, x_d -> x_d + k -- into m pieces at
   equidistant breakpoints between the bounds of x_d on the cell (the first
   piece unbounded below, the last unbounded above, so the pieces cover the
   cell), and each piece pi carries an affine function g_pi(x) with rational
   coefficients.  The candidate formula
     chi_P = OR top cells C  \/  OR bot cells (C /\ tau = 0)
             \/ OR pieces (C_pi /\ tau <= g_pi(x))
   has as upper reading G_P: 1 on top cells, 0 on bot cells and g_pi
   clamped to [0, 1] on a piece (the cells and pieces partition the space).

   The check, and why a candidate that passes is a proof.  G is computed as
   a partition (each piece split at g <= 0, 0 < g < 1, g >= 1), F(G) by
   [one_step] -- the operator applied exactly to partitions, as in the
   lower iteration -- and F(G)_P <= G_P is decided by one exact satisfiability
   query per piece of G_P: a model of graph(F(G)_P)(x, tau) /\ psi(x) /\
   tau > value is a counterexample to induction (CTI).  When no piece has
   one, G is a pre-fixed point of F, so the least model lies below G (Park's
   induction); and since F(min(U, G)) <= F(G) <= G for any frame U, G is
   also inductive relative to every frame of the search, so it closes the
   frame sequence once it excludes the query's obligation, which is checked
   last against the search's own cap ([leq_bound]).  An operation that
   refuses or a query that is undecided drops the candidate.  Nothing else
   about the candidate is trusted: the program that proposes it is a
   heuristic.

   How a candidate is proposed.  Counterexample-guided: the coefficients are
   the variables of a linear program solved exactly by Z3's optimisation of
   linear real arithmetic.  At each CTI x (a rational point of a piece of
   P) the body is evaluated at x with the applications read as the affine
   values g_pi'(t(x)) of the pieces containing their arguments (or the
   constant of a top or bot cell): a case split is decided at x, a draw whose
   conditions are linear in the drawn variable is a finite weighted sum over
   the intervals between their roots (as in [StochasticHornPoints]), a
   maximum is an auxiliary variable above both sides (exact: a maximum is
   convex and sits on the larger side with nonnegative weights), and a
   minimum takes the side smaller under the current coefficients (sufficient:
   a value above one side is above the minimum).  The CTI adds
   g_pi(x) >= E_x + t and g_pi'(y) >= 0 for every point y read; the query
   adds g(s0) <= p - t; the program maximises the margin t in [0, 1].
   Progress: coefficients that failed at a CTI violate what it added (where
   every value read is nonnegative it is at least its clamped reading, so
   E_x is at least F(G)(x), which exceeds G(x) >= g_pi(x) at a CTI), so no
   coefficients are proposed again after their CTI.  The loop is bounded by
   a number of rounds per piece count and the piece counts 1, 2, 4, ... up
   to a maximum, never by the clock.

   Declines (no candidate at all): a supremum over a real, a draw below a
   draw, an application argument that mentions a drawn variable, a
   condition not linear in a drawn variable, a query that is not one point.
   With [~sup_draws] a supremum's variable is no longer taken for a drawn
   one: a supremum below a draw, a draw below a supremum and an argument
   that mentions a supremum's variable are read (the supremum at its
   candidates, as with [~regions]).  With [~region_ends] the bounds of a
   cell or a piece are also read from the negated conditions of else
   branches (so a cell reached through an else branch gets a direction and
   more than one piece), and each counterexample also constrains the
   program at the ends of the piece of F(G) it lies in. *)

open StochasticHornSearch
module P = Cad.Poly
module F = Cad.Formula
module S = Cad.NraSat

exception Decline of string

(* how a cell is read: a constant, or pieces along [dir] cut at [breaks]
   (increasing; m - 1 breakpoints for m pieces, [dir] None for one piece),
   piece i's coefficients at [bases.(i)] .. [bases.(i)] + n in the
   parameter vector: the constant term first, then one per argument *)
type kind =
  | Const of Q.t
  | Pieces of { dir : int option; breaks : Q.t array; bases : int array }

type cell = { form : F.t; kind : kind }

(* which bound a template is for: [Upper], an inductive upper bound (a
   proof); [Lower], a lower bound below the least model (a refutation) *)
type side = Upper | Lower

type template = {
  sys : system;
  cells : cell list array;  (** per predicate *)
  nparams : int;
  cut : bool;  (** whether a cell was cut at the query's point *)
}

(* ---------- the cells ---------- *)

(* the paths through the case splits at the top of a body: each with the
   conjunction of its conditions (signed) and its leaf *)
let rec paths conds = function
  | BIte (c, a, b) -> paths (c :: conds) a @ paths (F.not_ c :: conds) b
  | leaf -> [ (F.and_ (List.rev conds), leaf) ]

(* the applications in a body, with the number of variables bound above
   them *)
let rec calls ~dom acc = function
  | BTop | BBot -> acc
  | BOr (a, b) | BAnd (a, b) | BIte (_, a, b) -> calls ~dom (calls ~dom acc a) b
  | BExists a | BRnd (_, a) -> calls ~dom:(dom + 1) acc a
  | BCall (j, ts) -> (dom, j, ts) :: acc

(* the bounds on variable [d] stated by top-level conjuncts of [phi] that
   are linear in [d] alone: (lower, upper), each the tightest found *)
let bounds_of ?(negated = false) (phi : F.t) d =
  let lo = ref None and hi = ref None in
  let tighten r better q =
    match !r with Some q' when not (better q q') -> () | _ -> r := Some q
  in
  let rec go = function
    | F.And fs -> List.iter go fs
    | F.Not (F.Atom (p, rel)) when negated -> (
        (* the condition of an else branch: the complement of the atom *)
        match rel with
        | F.Le -> go (F.Atom (p, F.Gt))
        | F.Lt -> go (F.Atom (p, F.Ge))
        | F.Ge -> go (F.Atom (p, F.Lt))
        | F.Gt -> go (F.Atom (p, F.Le))
        | F.Eq | F.Ne -> ())
    | F.Atom (p, rel) -> (
        match (P.vars p, P.coeffs_in d p) with
        | [ w ], [| P.C b; P.C a |] when w = d && Q.sign a <> 0 -> (
            (* a x + b rel 0 *)
            let x = Q.div (Q.neg b) a in
            let upper =
              match rel with
              | F.Le | F.Lt -> Some (Q.sign a > 0)
              | F.Ge | F.Gt -> Some (Q.sign a < 0)
              | F.Eq -> None
              | F.Ne -> None
            in
            match (rel, upper) with
            | F.Eq, _ ->
                tighten lo (fun q q' -> Q.compare q q' > 0) x;
                tighten hi (fun q q' -> Q.compare q q' < 0) x
            | _, Some true -> tighten hi (fun q q' -> Q.compare q q' < 0) x
            | _, Some false -> tighten lo (fun q q' -> Q.compare q q' > 0) x
            | _, None -> ())
        | _ -> ())
    | _ -> ()
  in
  go phi;
  (!lo, !hi)

(* [query_cut ~cut j form leaf]: with [cut = Some (init, s0)], for the cell
   [form] of predicate [j = init] that holds the query's point [s0], an
   argument [d] that [form] bounds on one side only, that every application
   of [init] in the leaf shifts by a constant towards that bound, and whose
   coordinate in [s0] lies strictly inside the bounded side: [Some (d, unreached,
   reached, lo, hi)], [unreached] the part of the cell beyond [s0]'s
   coordinate on the unbounded side (no chain of applications from [s0]
   enters it) and [reached] the rest, bounded on both sides by [lo] and [hi].
   [None] otherwise.  With [~negated:true], the bound may also come from an
   else branch's condition (the cell of [if c <= 0 then .. else ..] that
   holds a run with rounds left is [not (c <= 0)], which bounds [c] below by
   0); without it only a condition stated positively bounds the cell, as
   before.  Contract: the two parts returned partition [form] exactly
   ([form] and [x_d < s0_d], [form] and [s0_d <= x_d], or the mirror),
   whatever bound was read; [lo] and [hi] are bounds of the reached part
   over the reals (a closure point of a strict bound included), used only
   to place the pieces' breakpoints.  So reading an else branch's bound
   changes which proposals are made and never what a lemma must satisfy:
   every candidate still passes the exact check.  Why: a counter bounded on
   one side (t <= 100, stepped t -> t + 1) gives the cell no breakpoints,
   and an inductive bound of a run cut after a number of rounds depends on
   the rounds left, affinely on each side of the cut but not across the
   unreached side, where it must stay nonnegative at every value of the
   counter. *)
let query_cut_counter ?(negated = false) ~cut j form leaf =
  match cut with
  | Some (init, (s0 : Q.t array))
    when j = init && F.eval_q (fun w -> s0.(w)) form ->
      let shifts =
        List.filter_map
          (fun (_, j', ts) -> if j' = j then Some ts else None)
          (calls ~dom:(Array.length s0) [] leaf)
      in
      let side d =
        (* +1: every application raises x_d by a positive constant; -1:
           every one lowers it; 0 otherwise *)
        let ks =
          List.map
            (fun ts ->
              match P.sub ts.(d) (P.var d) with P.C q -> Q.sign q | _ -> 0)
            shifts
        in
        match ks with
        | k :: rest when k <> 0 && List.for_all (( = ) k) rest -> k
        | _ -> 0
      in
      let found =
        List.find_map
          (fun d ->
            let x = s0.(d) in
            match (side d, bounds_of ~negated form d) with
            | 1, (None, Some hi) when Q.compare x hi < 0 ->
                Some
                  ( d,
                    F.and_ [ form; lt (v d) (qc x) ],
                    F.and_ [ form; le (qc x) (v d) ],
                    x,
                    hi )
            | -1, (Some lo, None) when Q.compare lo x < 0 ->
                Some
                  ( d,
                    F.and_ [ form; lt (qc x) (v d) ],
                    F.and_ [ form; le (v d) (qc x) ],
                    lo,
                    x )
            | _ -> None)
          (List.init (Array.length s0) Fun.id)
      in
      found
  | _ -> None

(* the applications in a body with the support of each drawn variable
   bound above them ([lo], [hi] of its draw; a variable bound by an exists
   has none) *)
let rec calls_supp ~dom supp acc = function
  | BTop | BBot -> acc
  | BOr (a, b) | BAnd (a, b) | BIte (_, a, b) ->
      calls_supp ~dom supp (calls_supp ~dom supp acc a) b
  | BExists a -> calls_supp ~dom:(dom + 1) supp acc a
  | BRnd ((r : rnd), a) ->
      calls_supp ~dom:(dom + 1) ((dom, (r.lo, r.hi)) :: supp) acc a
  | BCall (j, ts) -> (j, ts, supp) :: acc

(* [shift_range ~supp k]: the least and the greatest value of the shift [k]
   over the box of the draws' supports, when [k] mentions only drawn
   variables with a support and is of degree at most 1 in each (a
   multilinear polynomial takes its extremes over a box at the box's
   corners, so the corners are evaluated); [None] otherwise *)
let shift_range ~supp k =
  let vs = P.vars k in
  if
    List.length vs > 6
    || not
         (List.for_all
            (fun w -> List.mem_assoc w supp && P.degree w k <= 1)
            vs)
  then None
  else
    let corners =
      List.fold_left
        (fun envs w ->
          let lo, hi = List.assoc w supp in
          List.concat_map (fun env -> [ (w, lo) :: env; (w, hi) :: env ]) envs)
        [ [] ] vs
    in
    let vals = List.map (fun env -> P.eval (fun w -> List.assoc w env) k) corners in
    Some
      ( List.fold_left Q.min (List.hd vals) vals,
        List.fold_left Q.max (List.hd vals) vals )

(* the points at which a condition anywhere in [b] compares argument [d]
   alone with a constant ([a x_d + c rel 0] gives -c/a) *)
let thresholds b d =
  let acc = ref [] in
  let rec form = function
    | F.True | F.False -> ()
    | F.And fs | F.Or fs -> List.iter form fs
    | F.Not f -> form f
    | F.Atom (p, _) -> (
        match (P.vars p, P.coeffs_in d p) with
        | [ w ], [| P.C c; P.C a |] when w = d && Q.sign a <> 0 ->
            acc := Q.div (Q.neg c) a :: !acc
        | _ -> ())
  in
  let rec go = function
    | BTop | BBot | BCall _ -> ()
    | BOr (a, b) | BAnd (a, b) -> go a; go b
    | BIte (c, a, b) -> form c; go a; go b
    | BExists a | BRnd (_, a) -> go a
  in
  go b;
  !acc

(* [query_cut ?negated ?box ~cut ~body j form leaf]: [query_cut_counter]'s
   cut, and with [~box:true] also the query's box: for every other argument
   [e] that no application of [j] in [leaf] moves the wrong way -- each
   shift [x_e' - x_e] is, over the supports of the draws above it, never
   negative (or never positive) -- the states on the side of [s0_e] that
   no application moves towards are cut off, and the reached side is
   closed at the nearest point beyond [s0_e] at which a condition of
   [body] compares [x_e] with a constant (none: left open).  Answer
   [Some (closed, reached, dir)]: [closed] cells read as the constant 1,
   [reached] the rest of [form], [dir] the counter's direction and bounds
   for the pieces (None: one piece); [None] when nothing is cut.
   Contract: [closed] and [reached] partition [form] exactly (each closed
   cell is [form], the box's conditions on the arguments before [e], and
   one side outside the box on [e]); whether a state outside the box is
   reachable from [s0] is not on the soundness path, since 1 is above
   every one-step value and every candidate passes the exact check. *)
let query_cut ?(negated = false) ?(box = false) ~cut ~body j form leaf =
  let counter = query_cut_counter ~negated ~cut j form leaf in
  let boxed =
    match cut with
    | Some (init, (s0 : Q.t array))
      when box && j = init && F.eval_q (fun w -> s0.(w)) form ->
        let n = Array.length s0 in
        let apps =
          List.filter_map
            (fun (j', ts, supp) -> if j' = j then Some (ts, supp) else None)
            (calls_supp ~dom:n [] [] leaf)
        in
        let skip = match counter with Some (d, _, _, _, _) -> d | None -> -1 in
        if List.is_empty apps then []
        else
          List.filter_map
            (fun e ->
              if e = skip then None
              else
                let ranges =
                  List.map
                    (fun (ts, supp) ->
                      shift_range ~supp (P.sub ts.(e) (P.var e)))
                    apps
                in
                if List.exists Option.is_none ranges then None
                else
                  let ranges = List.filter_map Fun.id ranges in
                  let x = s0.(e) in
                  let ts = thresholds body e in
                  if List.for_all (fun (lo, _) -> Q.sign lo >= 0) ranges then
                    (* never lowered: below x unreached; closed at the
                       nearest threshold above x *)
                    let k =
                      List.fold_left
                        (fun b t ->
                          if Q.compare t x > 0 then
                            match b with
                            | Some b when Q.compare b t <= 0 -> Some b
                            | _ -> Some t
                          else b)
                        None ts
                    in
                    Some
                      ( e,
                        lt (v e) (qc x),
                        Option.map (fun k -> le (qc k) (v e)) k,
                        F.and_
                          (le (qc x) (v e)
                          :: Option.to_list
                               (Option.map (fun k -> lt (v e) (qc k)) k)) )
                  else if List.for_all (fun (_, hi) -> Q.sign hi <= 0) ranges
                  then
                    let k =
                      List.fold_left
                        (fun b t ->
                          if Q.compare t x < 0 then
                            match b with
                            | Some b when Q.compare b t >= 0 -> Some b
                            | _ -> Some t
                          else b)
                        None ts
                    in
                    Some
                      ( e,
                        lt (qc x) (v e),
                        Option.map (fun k -> le (v e) (qc k)) k,
                        F.and_
                          (le (v e) (qc x)
                          :: Option.to_list
                               (Option.map (fun k -> lt (qc k) (v e)) k)) )
                  else None)
            (List.init n Fun.id)
    | _ -> []
  in
  match (counter, boxed) with
  | None, [] -> None
  | _ -> (
      let base, closed0, dir =
        match counter with
        | Some (d, unreached, reached, lo, hi) ->
            (reached, [ unreached ], Some (d, lo, hi))
        | None -> (form, [], None)
      in
      (* peel the box one argument at a time: what lies outside it on [e]
         (within the box on the arguments before) is closed *)
      let reached, closed =
        List.fold_left
          (fun (inside, closed) (_, below, beyond, within) ->
            ( F.and_ [ inside; within ],
              closed
              @ List.map
                  (fun side -> F.and_ [ inside; side ])
                  (below :: Option.to_list beyond) ))
          (base, closed0) boxed
      in
      Some (closed, reached, dir))

(* whether the note of a query cut was printed (once per process: the
   firing census of the field reads it from stderr without a trace) *)
let cut_noted = Atomic.make false (* global-ok: once per process *)

(* [build ?cut sys ~pieces]: the cells of every predicate, a template cell
   cut into [pieces] pieces along its direction when it has one with both
   bounds; with [cut] (the query's predicate and point), a cell that
   [query_cut] splits is two cells: its unreached part read as the constant
   1 (always above the one-step value, which is at most 1) and its reached
   part cut into [pieces] pieces along the counter; [cut_negated] and
   [cut_box] are [query_cut]'s [negated] and [box] *)
let build ?cut ?(cut_negated = false) ?(cut_box = false) ?(negated = false)
    (sys : system) ~pieces =
  let next = ref 0 and cut_done = ref false in
  let cells =
    Array.mapi
      (fun j b ->
        let n = sys.arity.(j) in
        List.concat_map
          (fun (form, leaf) ->
            if not (satisfiable ~site:"template_cell" ~nvars:n form) then []
            else
              match leaf with
              | BTop -> [ { form; kind = Const Q.one } ]
              | BBot -> [ { form; kind = Const Q.zero } ]
              | leaf -> (
                  let pieces_cell form dir =
                    let m =
                      match dir with Some _ -> max 1 pieces | None -> 1
                    in
                    let breaks =
                      match dir with
                      | Some (_, lo, hi) ->
                          Array.init (m - 1) (fun i ->
                              Q.add lo
                                (Q.div
                                   (Q.mul (Q.sub hi lo) (Q.of_int (i + 1)))
                                   (Q.of_int m)))
                      | None -> [||]
                    in
                    let bases =
                      Array.init m (fun _ ->
                          let b = !next in
                          next := !next + n + 1;
                          b)
                    in
                    {
                      form;
                      kind =
                        Pieces
                          {
                            dir = Option.map (fun (d, _, _) -> d) dir;
                            breaks;
                            bases;
                          };
                    }
                  in
                  (* a direction: an argument shifted by a nonzero constant
                     in an application of this predicate; the widest *)
                  let dirs =
                    List.concat_map
                      (fun (_, j', ts) ->
                        if j' <> j then []
                        else
                          List.filter_map
                            (fun d ->
                              let k = P.sub ts.(d) (P.var d) in
                              if P.is_const k && not (P.is_zero k) then
                                match bounds_of ~negated form d with
                                | Some lo, Some hi when Q.compare lo hi < 0 ->
                                    Some (d, lo, hi)
                                | _ -> None
                              else None)
                            (List.init (Array.length ts) Fun.id))
                      (calls ~dom:n [] leaf)
                  in
                  let dir =
                    List.fold_left
                      (fun best (d, lo, hi) ->
                        match best with
                        | Some (_, lo', hi')
                          when Q.compare (Q.sub hi lo) (Q.sub hi' lo') <= 0 ->
                            best
                        | _ -> Some (d, lo, hi))
                      None dirs
                  in
                  match
                    ( dir,
                      query_cut ~negated:cut_negated ~box:cut_box ~cut ~body:b j
                        form leaf )
                  with
                  | None, Some (closed, reached, cdir) ->
                      count "template_query_cut";
                      cut_done := true;
                      if not (Atomic.exchange cut_noted true) then
                        prerr_endline
                          (Printf.sprintf
                             "[stochastic-horn] template: cell of %s cut at \
                              the query's point along argument %s%s"
                             sys.names.(j)
                             (match cdir with
                             | Some (d, _, _) -> string_of_int d
                             | None -> "-")
                             (if List.length closed > 1 || Option.is_none cdir then
                                Printf.sprintf " (boxed: %d closed parts)"
                                  (List.length closed)
                              else ""));
                      List.map (fun form -> { form; kind = Const Q.one }) closed
                      @ [ pieces_cell reached cdir ]
                  | _ -> [ pieces_cell form dir ]))
          (paths [] b))
      sys.bodies
  in
  { sys; cells; nparams = !next; cut = !cut_done }

(* the formula of piece [i] of a cell *)
let piece_form (c : cell) ~dir ~breaks i =
  match dir with
  | None -> c.form
  | Some d ->
      let m = Array.length breaks + 1 in
      F.and_
        (c.form
        :: ((if i > 0 then [ le (qc breaks.(i - 1)) (v d) ] else [])
           @ if i < m - 1 then [ lt (v d) (qc breaks.(i)) ] else []))

(* the affine function of the piece whose coefficients start at [base],
   over [n] arguments, under the coefficients [theta] *)
let affine theta ~base ~n =
  let acc = ref (P.const theta.(base)) in
  for k = 0 to n - 1 do
    acc := P.add !acc (P.scale theta.(base + 1 + k) (P.var k))
  done;
  !acc

(* the cell and piece of predicate [j] containing the rational point [y]:
   [`Const q] or [`Piece base] *)
let locate tpl j (y : Q.t array) =
  match
    List.find_opt (fun c -> F.eval_q (fun w -> y.(w)) c.form) tpl.cells.(j)
  with
  | None -> raise (Decline "a point in no cell")
  | Some { kind = Const q; _ } -> `Const q
  | Some { kind = Pieces { dir; breaks; bases }; _ } ->
      let i =
        match dir with
        | None -> 0
        | Some d ->
            Array.fold_left
              (fun i b -> if Q.compare b y.(d) <= 0 then i + 1 else i)
              0 breaks
      in
      `Piece bases.(i)

(* the formula of the piece of predicate [j] containing [y] *)
let piece_formula tpl j (y : Q.t array) =
  match
    List.find_opt (fun c -> F.eval_q (fun w -> y.(w)) c.form) tpl.cells.(j)
  with
  | Some ({ kind = Pieces { dir; breaks; _ }; _ } as c) ->
      let i =
        match dir with
        | None -> 0
        | Some d ->
            Array.fold_left
              (fun i b -> if Q.compare b y.(d) <= 0 then i + 1 else i)
              0 breaks
      in
      piece_form c ~dir ~breaks i
  | Some c -> c.form
  | None -> F.False

(* ---------- the candidate as a formula and as a partition ---------- *)

let formula tpl theta j =
  let n = tpl.sys.arity.(j) in
  F.or_
    (List.concat_map
       (fun c ->
         match c.kind with
         | Const q when Q.equal q Q.one -> [ c.form ]
         | Const q -> [ F.and_ [ c.form; cmp (v n) F.Eq (qc q) ] ]
         | Pieces { dir; breaks; bases } ->
             Array.to_list
               (Array.mapi
                  (fun i base ->
                    F.and_
                      [
                        piece_form c ~dir ~breaks i;
                        le (v n) (affine theta ~base ~n);
                      ])
                  bases))
       tpl.cells.(j))

(* the upper reading of [formula tpl theta j] as a partition: a piece is
   split at g <= 0 (value 0), 0 < g < 1 (value g) and g >= 1 (value 1), and
   parts found empty are dropped *)
let reading tpl theta j : pw =
  let n = tpl.sys.arity.(j) in
  List.concat_map
    (fun c ->
      match c.kind with
      | Const q -> [ (c.form, rconst q) ]
      | Pieces { dir; breaks; bases } ->
          List.concat
            (Array.to_list
               (Array.mapi
                  (fun i base ->
                    let pf = piece_form c ~dir ~breaks i in
                    let g = affine theta ~base ~n in
                    List.filter
                      (fun (phi, _) ->
                        satisfiable ~site:"template_reading" ~nvars:n phi)
                      [
                        (F.and_ [ pf; le g zero ], rconst Q.zero);
                        ( F.and_ [ pf; lt zero g; lt g one ],
                          { num = g; den = P.one } );
                        (F.and_ [ pf; le one g ], rconst Q.one);
                      ])
                  bases)))
    tpl.cells.(j)

(* [ctis tpl theta ~limit]: the counterexamples to induction of the
   candidate, at most [limit]: pairs (predicate, rational point) where
   F(G) exceeds G (with [~side:Lower], where F(G) lies below G).  [Ok []] means F(G) <= G everywhere (every query decided
   unsatisfiable); [Error r] that the check could not decide. *)
(* [one_step sys g]: F(g) as partitions, by the operations of
   [StochasticHornSearch.lower_step] (each exact: the maximum and minimum of
   partitions, the case split, composition with the arguments, integration
   over a draw, the supremum by elimination) but without its last step, which
   regroups each result through one decomposition of its graph: the same
   function, and the check below asks one query per piece of the candidate
   whatever the result's pieces are, while that decomposition over three
   state variables and the value grew past the memory cap on the bounded
   retransmission protocol model. *)
let rec step_body (g : pw array) dom (b : body) : pw =
  let go = step_body g in
  match b with
  | BTop -> [ (F.True, rconst Q.one) ]
  | BBot -> [ (F.True, rconst Q.zero) ]
  | BOr (a, b) -> pw_max ~nvars:dom (go dom a) (go dom b)
  | BAnd (a, b) -> pw_min ~nvars:dom (go dom a) (go dom b)
  | BIte (c, a, b) ->
      let pa = go dom a and pb = go dom b in
      pw_group
        (List.filter
           (fun (phi, _) -> satisfiable ~site:"template_ite" ~nvars:dom phi)
           (List.map (fun (phi, r) -> (F.and_ [ c; phi ], r)) pa
           @ List.map (fun (phi, r) -> (F.and_ [ F.not_ c; phi ], r)) pb))
  | BCall (j, ts) ->
      List.filter
        (fun (phi, _) -> satisfiable ~site:"template_call" ~nvars:dom phi)
        (compose g.(j) ts)
  | BRnd (r, a) -> integrate ~n:dom r (go (dom + 1) a)
  | BExists a -> sup_out ~dom (go (dom + 1) a)

let one_step (sys : system) (g : pw array) : pw array =
  Array.mapi (fun i b -> step_body g sys.arity.(i) b) sys.bodies

(* [exceed g dom b f]: the set where body [b] (over [dom] variables, the
   first [n] of them the predicate's arguments), with each predicate j read
   as [g.(j)], exceeds the partition [f] of the first [n] variables, as a
   list of parts (psi, piece, chi, k) whose union is that set projected onto
   the first [dom] variables: chi is a formula over k >= dom variables, the
   ones from [dom] on existentially quantified (a supremum's variables), psi
   the piece of [f] it is compared with and piece the leaf's own piece with
   the conditions above it (a heuristic's input only).  Exact, by the
   pointwise identities, with gt(e) = {x : e(x) > f(x)}:
     gt(v) = union over pieces (phi, r) of v and (psi, s) of f, s < 1, of
             phi /\ psi /\ r > s   (each denominator nonzero on its piece;
             nothing exceeds a value of 1 when every value lies in [0, 1]),
     gt(ite(c, a, e)) = (c /\ gt(a)) \/ (not c /\ gt(e)),
     gt(max(a, e)) = gt(a) \/ gt(e),   gt(min(a, e)) = gt(a) /\ gt(e),
     gt(sup_w a) = exists w. gt(a)   (sup_w a(x, w) > t iff some w has
             a(x, w) > t),
   the minimum's conjunction with the second side's quantified variables
   renamed apart.  A leaf -- a constant, a call, a draw -- is read by
   [step_body] (a supremum below a draw is eliminated there as before).
   Why: the one-step value of a supremum needs its variable eliminated
   ([sup_out]: a linear elimination over the graph, then a reading of the
   result by a decomposition), where the inequality only asks for one
   satisfiability query with the variable left free. *)
let rec exceed (g : pw array) dom (b : body) (f : pw) :
    (F.t * F.t * F.t * int) list =
  match b with
  | BExists a -> exceed g (dom + 1) a f
  | BIte (c, a, e) ->
      List.map
        (fun (psi, pc, x, k) -> (psi, F.and_ [ c; pc ], F.and_ [ c; x ], k))
        (exceed g dom a f)
      @ List.map
          (fun (psi, pc, x, k) ->
            (psi, F.and_ [ F.not_ c; pc ], F.and_ [ F.not_ c; x ], k))
          (exceed g dom e f)
  | BOr (a, e) -> exceed g dom a f @ exceed g dom e f
  | BAnd (a, e) ->
      let ga = exceed g dom a f and ge = exceed g dom e f in
      List.concat_map
        (fun (psi, pc, x, k1) ->
          List.filter_map
            (fun (psi', pc', y, k2) ->
              (* the second side's quantified variables after the first's *)
              let apart =
                rename (fun w -> if w >= dom then w + k1 - dom else w)
              in
              let k = k1 + k2 - dom in
              let chi = F.and_ [ x; apart y ] in
              if satisfiable ~site:"template_gt" ~nvars:k chi then
                Some (F.and_ [ psi; psi' ], F.and_ [ pc; apart pc' ], chi, k)
              else None)
            ge)
        ga
  | BTop | BBot | BCall _ | BRnd _ ->
      List.concat_map
        (fun (phi, r) ->
          List.filter_map
            (fun (psi, s) ->
              if rat_equal s (rconst Q.one) || rat_equal r s then None
              else Some (psi, phi, F.and_ [ phi; psi; rat_cmp r F.Gt s ], dom))
            f)
        (step_body g dom b)

(* [ctis_exceed tpl g ?psis ~limit]: [ctis ~side:Upper] decided by the
   exceed sets ([exceed]) instead of F(G)'s partition: one satisfiability
   query per part, whose model's first coordinates are the counterexample.
   The same answer as [ctis]'s question (F(G)_P > G_P somewhere on P's
   space), so the same lemma is admitted; the counterexamples found (and the
   pieces recorded for [psis]: the leaf's piece with the quantified
   variables fixed at the model's values, instead of F(G)'s piece) may
   differ. *)
let ctis_exceed ?psis tpl (g : pw array) ~limit =
  let sys = tpl.sys in
  let found = ref [] and undecided = ref None in
  (try
     Array.iteri
       (fun j body ->
         let n = sys.arity.(j) in
         List.iter
           (fun (psi, piece, chi, k) ->
             if List.length !found >= limit then raise Exit;
             match sat_at "template_check_gt" ~nvars:k chi with
             | S.Unsat -> ()
             | exception S.Unknown r -> undecided := Some r
             | S.Sat m -> (
                 let pt = Array.map rational_of (Array.sub m 0 n) in
                 let rest = Array.map rational_of (Array.sub m n (k - n)) in
                 match
                   ( Array.for_all Option.is_some pt,
                     Array.for_all Option.is_some rest )
                 with
                 | true, rest_rational ->
                     let pt = Array.map Option.get pt in
                     Option.iter
                       (fun t ->
                         let fixed =
                           if rest_rational then
                             subst_formula
                               (fun w ->
                                 if w < n then v w
                                 else qc (Option.get rest.(w - n)))
                               piece
                           else F.True
                         in
                         Hashtbl.replace t
                           (j, Array.to_list pt)
                           (F.and_ [ psi; fixed ]))
                       psis;
                     found := (j, pt) :: !found
                 | false, _ ->
                     undecided :=
                       Some "a counterexample with an irrational coordinate"))
           (timed "template_exceed" (fun () -> exceed g n body g.(j))))
       sys.bodies
   with Exit -> ());
  match (!found, !undecided) with
  | [], Some r -> Error r
  | l, _ -> Ok (List.rev l)

let ctis ?(side = Upper) ?(by_pieces = false) ?(exceed_check = false) ?psis tpl
    theta ~limit =
  let sys = tpl.sys in
  let g = Array.mapi (fun j _ -> reading tpl theta j) sys.arity in
  if exceed_check && side = Upper then
    match ctis_exceed ?psis tpl g ~limit with
    | r -> r
    | exception Unknown r -> Error r
    | exception (Cad.Ran.Degenerate | Cad.Ran.Nullified) ->
        Error "a lifting step could not decide"
  else
    match one_step sys g with
    | exception Unknown r -> Error r
    | exception (Cad.Ran.Degenerate | Cad.Ran.Nullified) ->
        Error "a lifting step could not decide"
    | fg -> (
        let found = ref [] and undecided = ref None in
        (try
           Array.iteri
             (fun j fgj ->
               let n = sys.arity.(j) in
               let a = lazy (graph ~tau:n fgj) in
               let record_model psi m =
                 let pt = Array.map rational_of (Array.sub m 0 n) in
                 if Array.for_all Option.is_some pt then (
                   let pt = Array.map Option.get pt in
                   (* the piece of F(G) the counterexample lies in, for a
                    caller that reads its ends *)
                   Option.iter
                     (fun t ->
                       let here phi = F.eval_q (fun w -> pt.(w)) phi in
                       let fpiece =
                         match List.find_opt (fun (phi, _) -> here phi) fgj with
                         | Some (phi, _) -> phi
                         | None -> F.True
                       in
                       Hashtbl.replace t
                         (j, Array.to_list pt)
                         (F.and_ [ psi; fpiece ]))
                     psis;
                   found := (j, pt) :: !found)
                 else
                   undecided :=
                     Some "a counterexample with an irrational coordinate"
               in
               (* [by_pieces]: the same question asked once per piece of
                F(G)_P instead of once over the disjunction of all of them:
                exists tau in [0, 1] with graph(x, tau), psi(x) and tau > g(x)
                iff some piece (phi_i, r_i) has phi_i(x), psi(x), 0 <= r_i(x)
                <= 1 and r_i(x) > g(x) (each piece's denominator is nonzero on
                its formula).  Why: on a run cut after 101 rounds with two
                nested draws the disjunction reached 1.3 million characters,
                single queries took 20-35 s and one did not return within
                300 s (1 run). *)
               let by_pieces_query (psi, r) =
                 let rel = match side with Upper -> F.Gt | Lower -> F.Lt in
                 List.iter
                   (fun (phi_i, r_i) ->
                     if List.length !found < limit then
                       let q =
                         F.and_
                           [
                             phi_i;
                             psi;
                             rat_cmp r_i rel r;
                             rat_cmp r_i F.Ge (rconst Q.zero);
                             rat_cmp r_i F.Le (rconst Q.one);
                           ]
                       in
                       match sat_at "template_check_piece" ~nvars:n q with
                       | S.Unsat -> ()
                       | S.Sat m -> record_model psi m
                       | exception S.Unknown r -> undecided := Some r)
                   fgj
               in
               List.iter
                 (fun (psi, r) ->
                   if List.length !found >= limit then raise Exit;
                   (* nothing exceeds a value of 1, nothing is below 0 *)
                   if
                     rat_equal r
                       (rconst
                          (match side with Upper -> Q.one | Lower -> Q.zero))
                   then ()
                   else if by_pieces then by_pieces_query (psi, r)
                   else
                     let phi =
                       F.and_
                         [
                           Lazy.force a;
                           psi;
                           cmp
                             (P.mul (v n) r.den)
                             (match side with Upper -> F.Gt | Lower -> F.Lt)
                             r.num;
                           le zero (v n);
                           le (v n) one;
                         ]
                     in
                     match sat_at "template_check" ~nvars:(n + 1) phi with
                     | S.Unsat -> ()
                     | S.Sat m -> record_model psi m
                     | exception S.Unknown r -> undecided := Some r)
                 g.(j))
             fg
         with Exit -> ());
        match (!found, !undecided) with
        | [], Some r -> Error r
        | l, _ -> Ok (List.rev l))

(* ---------- the linear program ---------- *)

(* a linear expression over the program's variables: the coefficients of
   the template (0 .. nparams - 1), the margin (nparams), auxiliaries above *)
type lin = { c : Q.t; terms : (int * Q.t) list }

let lconst q = { c = q; terms = [] }
let lvar i = { c = Q.zero; terms = [ (i, Q.one) ] }
let ladd a b = { c = Q.add a.c b.c; terms = a.terms @ b.terms }

let lscale k a =
  { c = Q.mul k a.c; terms = List.map (fun (i, x) -> (i, Q.mul k x)) a.terms }

let lsub a b = ladd a (lscale Q.minus_one b)

(* the program's state: constraints e >= 0, and the number of variables *)
type program = { mutable geq : lin list; mutable nvars : int }

(* [affine_lin ~base y]: g(y) for the piece whose coefficients start at
   [base], as an expression of the coefficients *)
let affine_lin ~base (y : Q.t array) =
  {
    c = Q.zero;
    terms =
      (base, Q.one)
      :: List.init (Array.length y) (fun k -> (base + 1 + k, y.(k)));
  }

let value_of theta (e : lin) aux =
  List.fold_left
    (fun acc (i, x) ->
      let vi =
        if i < Array.length theta then theta.(i)
        else Option.value (Hashtbl.find_opt aux i) ~default:Q.zero
      in
      Q.add acc (Q.mul x vi))
    e.c e.terms

(* ---------- draws read over regions ---------- *)

(* With [~regions] (MuCyc's field [stochastic_horn_template_regions]), a
   draw whose body reads the predicates at arguments that mention the drawn
   variables, draws again, or takes a supremum, is no longer declined: at
   the rational point x the body below the draw is unfolded symbolically in
   the drawn variables into leaves, each a conjunction of conditions, the
   draws on its path and the value read there -- a constant (a top or bottom
   cell, a constant cell) or the affine function g_pi of the piece pi at
   arguments t(x, z) polynomial in the drawn variables z -- and the
   expectation is the sum over the leaves of the exact integral of the
   densities' product times the value over the leaf's region.  The region
   is a union of convex polytopes when every condition and every cell and
   piece of the callee is linear in z (the region is then split into
   disjoint conjunctions, strictness dropped: boundaries have measure zero),
   and the integral of a polynomial over a polytope is computed exactly by
   iterated integration, the innermost variable first, splitting the outer
   domain by which lower and which upper bound is active.  Each integral is
   rational, so the expectation is affine in the coefficients, exactly as
   in the one-draw case.  A supremum (in a draw or at the top) is read at
   finitely many candidates -- the roots of the conditions at the top of its
   body that are linear in the bound variable alone, the ends of its guard
   -- and a maximum below a draw is bounded above both sides region by
   region, the integral of each side over the region (exact when one side
   dominates on the region, below the integral of the maximum otherwise).
   Neither approximation is on the soundness path: the program only
   proposes, the exact check of [ctis] decides.  A draw the one-draw
   reading of [eval_body] accepts is still read that way, so a body the
   template read before is read exactly as before.  A draw is read over
   regions only when no application below it mentions a state variable
   (see [by_regions] for the cost this avoids).  A minimum below a draw, a
   draw below a maximum below a draw, and a condition or argument not
   linear in a drawn variable are declined as before.  Upper templates
   only; lower templates read draws as before. *)

type rvalue = RConst of Q.t | RAff of int * P.t array

type rleaf = {
  conds : F.t list;
  draws : (int * rnd) list;
  values : rvalue list;  (** one value, or the sides of a maximum *)
}

(* [cases ~pos f]: pairwise disjoint conjunctions of constraints p >= 0
   whose union is [f] (with [pos], or its negation without) up to a set of
   measure zero: strict and non-strict comparisons are not told apart, an
   equation is empty, a disequation is everything *)
let rec cases ~pos (f : F.t) : P.t list list =
  let conj ls =
    List.fold_left
      (fun acc l -> List.concat_map (fun a -> List.map (fun b -> a @ b) l) acc)
      [ [] ] ls
  in
  let chain ~first ~rest fs =
    (* disjunct i: the first i - 1 under [first], the i-th under [rest] *)
    List.concat
      (List.mapi
         (fun i fi ->
           conj
             ( List.filteri (fun k _ -> k < i) fs |> List.map (cases ~pos:first)
             |> fun pre -> pre @ [ cases ~pos:rest fi ] ))
         fs)
  in
  match f with
  | F.True -> if pos then [ [] ] else []
  | F.False -> if pos then [] else [ [] ]
  | F.Atom (p, rel) -> (
      let rel =
        if pos then rel
        else
          match rel with
          | F.Lt -> F.Ge
          | F.Le -> F.Gt
          | F.Ge -> F.Lt
          | F.Gt -> F.Le
          | F.Eq -> F.Ne
          | F.Ne -> F.Eq
      in
      match rel with
      | F.Lt | F.Le -> [ [ P.neg p ] ]
      | F.Gt | F.Ge -> [ [ p ] ]
      | F.Eq -> []
      | F.Ne -> [ [] ])
  | F.Not g -> cases ~pos:(not pos) g
  | F.And fs when pos -> conj (List.map (cases ~pos:true) fs)
  | F.Or fs when not pos -> conj (List.map (cases ~pos:false) fs)
  | F.Or fs -> chain ~first:false ~rest:true fs
  | F.And fs -> chain ~first:true ~rest:false fs

(* A diagnostic of STOCHASTIC_HORN_PROFILE, read by nothing: per domain, the
   calls and the wall-clock seconds of the template's steps (the process's
   CPU time that [timed] reads also counts the other domains of a parallel
   portfolio), printed as one line by [tprof_line] after each round and
   every hundredth draw read over regions, so that a run stopped inside an
   attempt still shows where the attempt went. *)
let tprof_key : (string, int * float) Hashtbl.t Domain.DLS.key =
  Domain.DLS.new_key (fun () -> Hashtbl.create 16)

let tprof name f =
  if not profiling then f ()
  else
    let t0 = Unix.gettimeofday () in
    let record () =
      let t = Domain.DLS.get tprof_key in
      let c, w = Option.value (Hashtbl.find_opt t name) ~default:(0, 0.) in
      Hashtbl.replace t name (c + 1, w +. (Unix.gettimeofday () -. t0))
    in
    match f () with
    | r ->
        record ();
        r
    | exception e ->
        record ();
        raise e

let tprof_count name =
  if profiling then
    let t = Domain.DLS.get tprof_key in
    let c, w = Option.value (Hashtbl.find_opt t name) ~default:(0, 0.) in
    Hashtbl.replace t name (c + 1, w)

let tprof_line why =
  if profiling then
    prerr_endline
      (Printf.sprintf "[stochastic-horn template-profile] %s: %s" why
         (String.concat ", "
            (List.sort compare
               (Hashtbl.fold
                  (fun k (c, w) acc -> Printf.sprintf "%s %d/%.2fs" k c w :: acc)
                  (Domain.DLS.get tprof_key) []))))

(* [integrate_region cons vars p]: the integral of the polynomial [p] over
   the region where every polynomial of [cons] is >= 0, in the variables
   [vars] (decreasing: the innermost first); every other variable has been
   replaced by a constant.  Each constraint must be affine in each variable
   with a rational coefficient.  For the innermost variable z, the region's
   z-interval is [max L_i, min U_j] over the lower bounds L_i and upper
   bounds U_j the constraints state; the outer domain is split into the
   parts where L_i and U_j are the active bounds and L_i <= U_j (ties have
   measure zero; equal bounds are kept once), and on each part the integral
   in z is A(U_j) - A(L_i) with A an antiderivative of [p] in z. *)
let rec integrate_region cons vars p =
  let consts, cons = List.partition P.is_const cons in
  if List.exists (function P.C q -> Q.sign q < 0 | _ -> false) consts then (
    if profiling then tprof_count "template_integrate_empty";
    Q.zero)
  else
    match vars with
    | [] -> (
        if profiling then tprof_count "template_integrate_leaf";
        match p with
        | P.C q -> q
        | _ -> raise (Decline "an integrand with a free variable"))
    | k :: rest ->
        let lows = ref [] and ups = ref [] and others = ref [] in
        List.iter
          (fun c ->
            match P.coeffs_in k c with
            | [| _ |] -> others := c :: !others
            | [| r; P.C a |] when Q.sign a <> 0 ->
                let b = P.scale (Q.neg (Q.inv a)) r in
                if Q.sign a > 0 then lows := b :: !lows else ups := b :: !ups
            | _ -> raise (Decline "a region not linear in a drawn variable"))
          cons;
        let lows = List.sort_uniq P.compare !lows
        and ups = List.sort_uniq P.compare !ups in
        if lows = [] || ups = [] then
          raise (Decline "an unbounded drawn variable")
        else
          let a = Cad.RootTerm.antiderivative k p in
          List.fold_left
            (fun acc l ->
              List.fold_left
                (fun acc u ->
                  let c' =
                    List.filter_map
                      (fun l' ->
                        if P.equal l l' then None else Some (P.sub l l'))
                      lows
                    @ List.filter_map
                        (fun u' ->
                          if P.equal u u' then None else Some (P.sub u' u))
                        ups
                    @ (P.sub u l :: !others)
                  in
                  let p' = P.sub (P.subst k u a) (P.subst k l a) in
                  Q.add acc (integrate_region c' rest p'))
                acc ups)
            Q.zero lows

(* A diagnostic of STOCHASTIC_HORN_PROFILE, read by nothing: how often an
   integral's region (its constraints and variables) and the whole integral
   (with its integrand) were asked before in the same domain. *)
module RegionKeyTbl = Hashtbl.Make (struct
  type t = P.t list * int list * P.t option

  let equal = Stdlib.( = )
  let hash = Hashtbl.hash_param 200 400
end)

let region_seen_key = Domain.DLS.new_key (fun () -> RegionKeyTbl.create 64)

let note_region cons vars p =
  if profiling then begin
    let t = Domain.DLS.get region_seen_key in
    let cons = List.sort_uniq P.compare cons in
    List.iter
      (fun (k, name) ->
        if RegionKeyTbl.mem t k then tprof_count name else RegionKeyTbl.replace t k ())
      [
        ((cons, vars, None), "template_region_repeat");
        ((cons, vars, Some p), "template_integral_repeat");
      ]
  end

(* the candidates of a supremum over variable [z]: the roots of the
   conditions at the top of its body (after [sub]) that are linear in [z]
   alone *)
let sup_candidates ~(sub : P.t array) ~z body =
  let sub' w = if w < Array.length sub then sub.(w) else P.var w in
  let rec top acc = function
    | BIte (c, a, b) -> top (top (F.polys c @ acc) a) b
    | _ -> acc
  in
  List.sort_uniq Q.compare
    (List.filter_map
       (fun p ->
         let p = subst_poly sub' p in
         match (P.vars p, P.coeffs_in z p) with
         | [ w ], [| P.C b; P.C a |] when w = z && Q.sign a <> 0 ->
             Some (Q.neg (Q.div b a))
         | _ -> None)
       (top [] body))

(* [sym tpl ~sub ~dom body]: the leaves of [body] over [dom] variables,
   variable w read as the polynomial [sub.(w)] (a constant for a state or
   supremum variable, itself for a drawn one) *)
let rec sym tpl ~(sub : P.t array) ~dom body : rleaf list =
  let sf f = subst_formula (fun w -> sub.(w)) f in
  let live l = List.filter (fun lf -> not (List.mem F.False lf.conds)) l in
  let maxes ls =
    if List.exists (List.exists (fun lf -> lf.draws <> [])) ls then
      raise (Decline "a draw below a maximum below a draw");
    match ls with
    | [] -> raise (Decline "a supremum over a real")
    | l :: rest ->
        List.fold_left
          (fun acc l ->
            live
              (List.concat_map
                 (fun a ->
                   List.map
                     (fun b ->
                       {
                         conds = a.conds @ b.conds;
                         draws = [];
                         values = a.values @ b.values;
                       })
                     l)
                 acc))
          l rest
  in
  match body with
  | BTop -> [ { conds = []; draws = []; values = [ RConst Q.one ] } ]
  | BBot -> [ { conds = []; draws = []; values = [ RConst Q.zero ] } ]
  | BIte (c, a, b) -> (
      match sf c with
      | F.True -> sym tpl ~sub ~dom a
      | F.False -> sym tpl ~sub ~dom b
      | c ->
          let add f = List.map (fun lf -> { lf with conds = f :: lf.conds }) in
          live
            (add c (sym tpl ~sub ~dom a) @ add (F.not_ c) (sym tpl ~sub ~dom b))
      )
  | BCall (j, ts) ->
      let args = Array.map (subst_poly (fun w -> sub.(w))) ts in
      let on f = subst_formula (fun w -> args.(w)) f in
      live
        (List.concat_map
           (fun c ->
             match c.kind with
             | Const q ->
                 [
                   { conds = [ on c.form ]; draws = []; values = [ RConst q ] };
                 ]
             | Pieces { dir; breaks; bases } ->
                 List.init (Array.length bases) (fun i ->
                     {
                       conds = [ on (piece_form c ~dir ~breaks i) ];
                       draws = [];
                       values = [ RAff (bases.(i), args) ];
                     }))
           tpl.cells.(j))
  | BRnd (r, a) ->
      let sub' = Array.append sub [| P.var dom |] in
      let r' = { r with density = subst_poly (fun w -> sub'.(w)) r.density } in
      List.map
        (fun lf -> { lf with draws = (dom, r') :: lf.draws })
        (sym tpl ~sub:sub' ~dom:(dom + 1) a)
  | BExists a ->
      maxes
        (List.map
           (fun q ->
             sym tpl ~sub:(Array.append sub [| P.const q |]) ~dom:(dom + 1) a)
           (sup_candidates ~sub ~z:dom a))
  | BOr (a, b) -> maxes [ sym tpl ~sub ~dom a; sym tpl ~sub ~dom b ]
  | BAnd _ -> raise (Decline "a minimum below a draw")

(* the atoms' polynomials of every case-split condition in a body below a
   draw, the bodies of suprema included (a draw below declines, as in
   [StochasticHornPoints.condition_polys]) *)
let rec sup_condition_polys acc = function
  | BTop | BBot | BCall _ -> acc
  | BOr (a, b) | BAnd (a, b) ->
      sup_condition_polys (sup_condition_polys acc a) b
  | BIte (c, a, b) ->
      sup_condition_polys (sup_condition_polys (F.polys c @ acc) a) b
  | BExists a -> sup_condition_polys acc a
  | BRnd _ -> raise (Decline "a draw below a draw")

(* [eval_body tpl prog theta j x]: predicate [j]'s body at the rational point
   [x] as an expression of the coefficients, adding to [prog] the
   auxiliaries of maxima and the nonnegativity of every value read; [aux]
   holds the auxiliaries' values under [theta].

   With [~toward:x'] every discrete choice of the reading -- a case split,
   the cell and piece an application's argument lies in, the order of a
   draw's cuts and which of them fall inside its interval, the candidates
   of a supremum -- is made at [x'] (and at the drawn values and candidates
   computed from it), while every value -- the arguments, the cuts, the
   weights, the densities -- is computed at [x].  When no choice changes
   between [x'] and [x] other than at [x] itself, the result is the limit
   at [x] of the reading at points approaching [x] from [x']'s side: each
   coefficient is a polynomial in the point while the choices stay fixed,
   so it is continuous up to [x].  A draw read over regions declines in
   this mode (its region's conditions are decided symbolically at [x]).
   Without [~toward] the choices are made at [x], as before. *)
let eval_body ?(side = Upper) ?(regions = false) ?(mixed = false)
    ?(sup_draws = false) ?toward tpl prog theta aux j (x : Q.t array) =
  let npt = Array.length x in
  let limit = Option.is_some toward in
  (* where [sup_draws] reads a body the reading without it declined *)
  let sup_draws_fired what =
    count "template_sup_draws";
    StochasticHornSearch.trace (fun () -> "template: sup_draws: " ^ what)
  in
  (* an auxiliary above both sides (an upper template at a maximum) or below
     both (a lower template at a minimum): exact, the side's constraint being
     convex there *)
  let bound_both ~above ea eb =
    let k = prog.nvars in
    prog.nvars <- k + 1;
    let mu = lvar k in
    prog.geq <-
      (if above then [ lsub mu ea; lsub mu eb ] else [ lsub ea mu; lsub eb mu ])
      @ prog.geq;
    Hashtbl.replace aux k
      ((if above then Q.max else Q.min)
         (value_of theta ea aux) (value_of theta eb aux));
    mu
  in
  (* the side that is larger (smaller) under the current coefficients: a
     sufficient constraint for a lower template at a maximum (an upper one at
     a minimum) *)
  let pick ~larger ea eb =
    let c = Q.compare (value_of theta ea aux) (value_of theta eb aux) in
    if if larger then c >= 0 else c <= 0 then ea else eb
  in
  let rec go ~dom ~drawn (env : Q.t array) (denv : Q.t array) = function
    | BTop -> lconst Q.one
    | BBot -> lconst Q.zero
    | BIte (c, a, b) ->
        if F.eval_q (fun w -> denv.(w)) c then go ~dom ~drawn env denv a
        else go ~dom ~drawn env denv b
    | BOr (a, b) -> (
        let ea = go ~dom ~drawn env denv a and eb = go ~dom ~drawn env denv b in
        match side with
        | Upper -> bound_both ~above:true ea eb
        | Lower -> pick ~larger:true ea eb)
    | BAnd (a, b) -> (
        let ea = go ~dom ~drawn env denv a and eb = go ~dom ~drawn env denv b in
        match side with
        | Upper -> pick ~larger:false ea eb
        | Lower -> bound_both ~above:false ea eb)
    | BCall (j', ts) -> (
        let y =
          Array.map
            (fun t ->
              let old_decline =
                dom > npt && List.exists (fun w -> w >= npt) (P.vars t)
              in
              if
                if sup_draws then (
                  let d = List.exists (fun w -> List.mem w drawn) (P.vars t) in
                  if old_decline && not d then
                    sup_draws_fired "an argument with a supremum's variable";
                  d)
                else old_decline
              then
                raise
                  (Decline "an application argument mentions a drawn variable");
              P.eval (fun w -> env.(w)) t)
            ts
        in
        let dy =
          if limit then Array.map (P.eval (fun w -> denv.(w))) ts else y
        in
        match locate tpl j' dy with
        | `Const q -> lconst q
        | `Piece base ->
            (* the affine value equals the reading where it lies in [0, 1];
               keeping it >= 0 (upper) or <= 1 (lower) makes it a value on
               the safe side of the reading *)
            let e = affine_lin ~base y in
            prog.geq <-
              (match side with Upper -> e | Lower -> lsub (lconst Q.one) e)
              :: prog.geq;
            e)
    | BExists a when regions && side = Upper -> (
        let sub = Array.map P.const env in
        let cands = sup_candidates ~sub ~z:dom a in
        let dcands =
          if limit then sup_candidates ~sub:(Array.map P.const denv) ~z:dom a
          else cands
        in
        if List.length cands <> List.length dcands then
          raise (Decline "a supremum's candidates merge at a limit");
        let at (q, dq) =
          go ~dom:(dom + 1) ~drawn (Array.append env [| q |])
            (Array.append denv [| dq |])
            a
        in
        match List.combine cands dcands with
        | [] -> raise (Decline "a supremum over a real")
        | qq :: qqs ->
            List.fold_left
              (fun acc qq -> bound_both ~above:true acc (at qq))
              (at qq) qqs)
    | BExists _ -> raise (Decline "a supremum over a real")
    | BRnd (r, a) when regions && side = Upper && dom = npt -> (
        (* a draw read as before when that reading accepts it (so the field
           changes nothing where the template did not decline), otherwise
           over regions *)
        let geq = prog.geq
        and nvars = prog.nvars in
        try one_draw ~dom ~drawn env denv r a
        with Decline _ ->
          prog.geq <- geq;
          prog.nvars <- nvars;
          if limit then raise (Decline "a draw read over regions at a limit");
          by_regions ~dom env (BRnd (r, a)))
    | BRnd (r, a) ->
        if if sup_draws then drawn <> [] else dom > npt then
          raise (Decline "a draw below a draw");
        if dom > npt then sup_draws_fired "a draw below a supremum";
        one_draw ~dom ~drawn env denv r a
  and by_regions ~dom env b =
    (* the draw over regions (see [sym]): every leaf's value integrated
       against the densities of its draws over its region.  Only when no
       application below the draw reads a state variable: the exact check
       of a candidate then integrates the candidate's pieces at arguments
       that mix the state and the drawn values, a decomposition over both
       whose cells grew past a hundred polynomials at its first level and
       did not finish in 300 s on a two-room heat model whose search alone
       decides in 10-45 s (1 run each); where the arguments are the drawn
       values alone the check took under half a second.  With [mixed] (a cell
       of the template was cut at the query's point, or the attempt was asked
       for mixed arguments) the restriction is lifted: a counter
       bounded on one side, as in a run cut after a number of rounds, steps
       the counter and adds a drawn value to the state in the same
       application, and no inductive bound of such a system is affine in
       one piece; the evaluation itself is exact either way (the state is
       a constant at the counterexample), only the check's cost differs.
       Where the arguments are affine in the drawn values and the candidate
       has affine pieces, the check's integrand stays polynomial in the drawn
       value, so the check composes no computed value a second time. *)
    let rec state_free = function
      | BTop | BBot -> true
      | BOr (a, b) | BAnd (a, b) | BIte (_, a, b) ->
          state_free a && state_free b
      | BExists a | BRnd (_, a) -> state_free a
      | BCall (_, ts) ->
          Array.for_all
            (fun t -> List.for_all (fun w -> w >= npt) (P.vars t))
            ts
    in
    if not (mixed || state_free b) then
      raise
        (Decline "an application argument mentions a state and a drawn variable");
    count "template_regions";
    StochasticHornSearch.trace (fun () -> "template: a draw read over regions");
    tprof_count "template_draws";
    (if profiling then
       match Hashtbl.find_opt (Domain.DLS.get tprof_key) "template_draws" with
       | Some (c, _) when c mod 100 = 0 -> tprof_line "draws"
       | _ -> ());
    tprof "template_by_regions" @@ fun () ->
    let sub = Array.map P.const env in
    let leaves = tprof "template_sym" (fun () -> sym tpl ~sub ~dom b) in
    if profiling then List.iter (fun _ -> tprof_count "template_sym_leaf") leaves;
    List.fold_left
      (fun acc lf ->
        let vars = List.sort (fun a b -> compare b a) (List.map fst lf.draws) in
        let box =
          List.concat_map
            (fun (z, (r : rnd)) ->
              [ P.sub (P.var z) (qc r.lo); P.sub (qc r.hi) (P.var z) ])
            lf.draws
        in
        let dens =
          List.fold_left
            (fun d (_, (r : rnd)) -> P.mul d r.density)
            P.one lf.draws
        in
        let mid =
          (* a point to keep an affine value nonnegative at: the box's
                 centre when it lies in the region *)
          let m = Hashtbl.create 4 in
          List.iter
            (fun (z, (r : rnd)) ->
              Hashtbl.replace m z (Q.div (Q.add r.lo r.hi) (Q.of_int 2)))
            lf.draws;
          fun w ->
            match Hashtbl.find_opt m w with Some q -> q | None -> Q.zero
        in
        List.fold_left
          (fun acc conj ->
            let cons = conj @ box in
            let w p =
              let p = P.mul dens p in
              note_region cons vars p;
              tprof "template_integrate" (fun () -> integrate_region cons vars p)
            in
            let at_mid =
              List.for_all (fun c -> Q.sign (P.eval mid c) >= 0) cons
            in
            let lin_of = function
              | RConst q -> lconst (Q.mul q (w P.one))
              | RAff (base, args) ->
                  if at_mid then
                    prog.geq <-
                      affine_lin ~base (Array.map (P.eval mid) args) :: prog.geq;
                  {
                    c = Q.zero;
                    terms =
                      (base, w P.one)
                      :: List.init (Array.length args) (fun k ->
                          (base + 1 + k, w args.(k)));
                  }
            in
            let e =
              match List.map lin_of lf.values with
              | [] -> lconst Q.zero
              | e :: es -> List.fold_left (bound_both ~above:true) e es
            in
            ladd acc e)
          acc
          (let cs = tprof "template_cases" (fun () -> cases ~pos:true (F.and_ lf.conds)) in
           if profiling then List.iter (fun _ -> tprof_count "template_case_conj") cs;
           cs))
      (lconst Q.zero) leaves
  and one_draw ~dom ~drawn env denv r a =
    let z = dom in
    let polys =
      if sup_draws then
        (* a supremum below the draw: its conditions over its own variable
           (indices above [z]) do not cut the draw's interval, since the
           supremum is read at its candidates at each drawn value; one that
           also mentions [z] moves the candidates with the drawn value, and
           the reading at the midpoint of an interval would not stand for
           the interval *)
        List.filter
          (fun p ->
            let vs = P.vars p in
            if List.exists (fun w -> w > z) vs then
              if List.mem z vs then
                raise
                  (Decline
                     "a condition over a drawn variable and a supremum \
                      variable below it")
              else false
            else true)
          (let ps = sup_condition_polys [] a in
           (match StochasticHornPoints.condition_polys [] a with
           | _ -> ()
           | exception StochasticHornPoints.Decline _ ->
               sup_draws_fired "a supremum below a draw");
           ps)
      else
        try StochasticHornPoints.condition_polys [] a
        with StochasticHornPoints.Decline r -> raise (Decline r)
    in
    let root env p =
      let u = StochasticHornPoints.univariate ~env ~var:z p in
      match P.degree z u with
      | d when d <= 0 -> None
      | 1 -> (
          match P.coeffs_in z u with
          | [| P.C b; P.C a |] -> Some (Q.neg (Q.div b a))
          | _ -> raise (Decline "a condition not linear in a drawn variable"))
      | _ -> raise (Decline "a condition not linear in a drawn variable")
    in
    (* each cut as (its value at [env], its value at [denv]): which cuts
       fall inside the interval and their order are read at [denv] *)
    let roots =
      List.filter_map
        (fun p ->
          let q = root env p in
          match (q, if limit then root denv p else q) with
          | Some q, Some dq -> Some (q, dq)
          | None, None -> None
          | _ -> raise (Decline "a condition's degree drops at a limit"))
        polys
    in
    let cuts =
      List.sort_uniq
        (fun (_, a) (_, b) -> Q.compare a b)
        ((r.lo, r.lo) :: (r.hi, r.hi)
        :: List.filter
             (fun (_, dq) -> Q.compare dq r.lo > 0 && Q.compare dq r.hi < 0)
             roots)
    in
    let density = StochasticHornPoints.univariate ~env ~var:z r.density in
    let rec pieces acc = function
      | (a1, da1) :: ((b1, db1) :: _ as rest) ->
          let w =
            try StochasticHornPoints.integral ~var:z density ~lo:a1 ~hi:b1
            with StochasticHornPoints.Decline r -> raise (Decline r)
          in
          let half a b = Q.div (Q.add a b) (Q.of_int 2) in
          let acc =
            if Q.sign w = 0 then acc
            else
              ladd acc
                (lscale w
                   (go ~dom:(dom + 1) ~drawn:(z :: drawn)
                      (Array.append env [| half a1 b1 |])
                      (Array.append denv [| half da1 db1 |])
                      a))
          in
          pieces acc rest
      | _ -> acc
    in
    pieces (lconst Q.zero) cuts
  in
  go ~dom:npt ~drawn:[] x (Option.value toward ~default:x) tpl.sys.bodies.(j)

(* one Z3 context per domain for the program *)
let lp_ctx_key =
  Domain.DLS.new_key (fun () -> Z3.mk_context [ ("model", "true") ])

(* [solve_program prog ~nparams]: coefficients maximising the margin subject
   to the constraints, or [None] when there are none with a margin >= 0 *)
let solve_program prog ~nparams =
  let ctx = Domain.DLS.get lp_ctx_key in
  let var i = Z3.Arithmetic.Real.mk_const_s ctx (Printf.sprintf "p%d" i) in
  let num q = Z3.Arithmetic.Real.mk_numeral_s ctx (Q.to_string q) in
  let expr (e : lin) =
    Z3.Arithmetic.mk_add ctx
      (num e.c
      :: List.map
           (fun (i, x) -> Z3.Arithmetic.mk_mul ctx [ num x; var i ])
           e.terms)
  in
  let opt = Z3.Optimize.mk_opt ctx in
  let t = var nparams in
  Z3.Optimize.add opt
    (Z3.Arithmetic.mk_ge ctx t (num Q.zero)
    :: Z3.Arithmetic.mk_le ctx t (num Q.one)
    :: List.map
         (fun e -> Z3.Arithmetic.mk_ge ctx (expr e) (num Q.zero))
         prog.geq);
  ignore (Z3.Optimize.maximize opt t);
  match Z3Released.optimize_check opt with
  | Z3.Solver.SATISFIABLE -> (
      match Z3.Optimize.get_model opt with
      | None -> None
      | Some m -> (
          try
            Some
              (Array.init nparams (fun i ->
                   match Z3.Model.eval m (var i) true with
                   | Some e when Z3.Arithmetic.is_rat_numeral e ->
                       S.q_of_numeral ctx e
                   | _ -> raise Exit))
          with Exit -> None))
  | _ -> None

(* [balanced tpl prog ~nparams theta]: within each piece, two argument
   coefficients of [theta] whose magnitudes agree to within 1 % with
   opposite (equal) signs are made exactly opposite (equal) by adding that
   equation to the program and solving it again; the new solution when it
   has a margin >= 0, [theta] otherwise.  Why: the program's optimum is a
   vertex, and on a walk whose bound depends on x - y it put the
   coefficients of x and y 10^-4 apart; every round then met a
   counterexample further out along x + y (at 1426, then 35877), where the
   clamp of the slightly tilted function bends, and the attempt did not
   finish within 300 s, while runs whose program happened to return
   opposite coefficients closed in 4 rounds (1 run each).  Only the
   proposal changes: the program's constraints are kept, the equations are
   only added, and the check decides. *)
let balanced tpl prog ~nparams theta =
  let eqs = ref [] in
  let close a b =
    (* |a| and |b| agree to within 1 % of the larger, both nonzero *)
    Q.sign a <> 0
    && Q.sign b <> 0
    && Q.compare
         (Q.mul (Q.of_int 100) (Q.abs (Q.sub (Q.abs a) (Q.abs b))))
         (Q.max (Q.abs a) (Q.abs b))
       <= 0
  in
  Array.iteri
    (fun j cells ->
      let n = tpl.sys.arity.(j) in
      List.iter
        (fun c ->
          match c.kind with
          | Const _ -> ()
          | Pieces { bases; _ } ->
              Array.iter
                (fun base ->
                  for k = base + 1 to base + n do
                    for l = k + 1 to base + n do
                      let a = theta.(k) and b = theta.(l) in
                      if close a b && not (Q.equal a (Q.neg b) || Q.equal a b)
                      then
                        (* a + b = 0 for opposite signs, a - b = 0 otherwise *)
                        let e =
                          if Q.sign a <> Q.sign b then ladd (lvar k) (lvar l)
                          else lsub (lvar k) (lvar l)
                        in
                        eqs := e :: lscale Q.minus_one e :: !eqs
                    done
                  done)
                bases)
        cells)
    tpl.cells;
  match !eqs with
  | [] -> theta
  | eqs -> (
      match solve_program { prog with geq = eqs @ prog.geq } ~nparams with
      | Some theta' ->
          count "template_balanced";
          theta'
      | None -> theta)

(* ---------- one attempt ---------- *)

let trace f = StochasticHornSearch.trace f

(* ---------- a bounded horizon, for lower templates ---------- *)

(* [bounded_horizon tpl]: whether a ranking function certifies that every
   chain of applications read from a point is finite and bounded: an affine
   r with r >= 0 on every template cell and r(t(x)) <= r(x) - 1 for every
   application P(t(x)) of a template cell's body whose argument lies in a
   template cell (top and bottom cells read no application).  Then from a
   point x at most floor(r(x)) + 1 applications are read in sequence, so
   F^H(f) at x does not depend on f once H exceeds that, and a lower
   template L <= F(L) lies below F^H(L)(x) = F^H(0)(x) <= mu(x).  Only for
   one predicate (the ranking compares a predicate with itself).  The
   candidates are read off the directions: for an argument shifted by k > 0
   (k < 0) in an application, (B - x_d) / k with B the largest upper bound
   on x_d over the template cells ((x_d - B) / -k with the smallest lower
   bound); each is checked exactly, by one unsatisfiability query per cell
   and application, every application of the body counted whatever its case
   split (an over-approximation, so a check that passes is sound). *)
let bounded_horizon tpl =
  let sys = tpl.sys in
  if Array.length sys.arity <> 1 then false
  else
    let n = sys.arity.(0) in
    let tcells =
      List.filter
        (fun c -> match c.kind with Pieces _ -> true | Const _ -> false)
        tpl.cells.(0)
    in
    let leaves =
      List.filter
        (fun (_, leaf) -> match leaf with BTop | BBot -> false | _ -> true)
        (paths [] sys.bodies.(0))
    in
    let apps =
      List.concat_map
        (fun (form, leaf) ->
          List.map (fun (_, _, ts) -> (form, ts)) (calls ~dom:n [] leaf))
        leaves
    in
    if
      List.exists
        (fun (_, ts) ->
          Array.exists (fun t -> List.exists (fun w -> w >= n) (P.vars t)) ts)
        apps
    then false
    else
      let in_tcell ts =
        F.or_
          (List.map (fun c -> subst_formula (fun w -> ts.(w)) c.form) tcells)
      in
      let shifts =
        List.sort_uniq compare
          (List.concat_map
             (fun (_, ts) ->
               List.filter_map
                 (fun d ->
                   let k = P.sub ts.(d) (P.var d) in
                   match k with
                   | P.C k when Q.sign k <> 0 -> Some (d, Q.to_string k)
                   | _ -> None)
                 (List.init n Fun.id))
             apps)
      in
      let candidate (d, ks) =
        let k = Q.of_string ks in
        let bs = List.map (fun c -> bounds_of c.form d) tcells in
        if Q.sign k > 0 then
          match List.map snd bs with
          | hs when List.for_all Option.is_some hs ->
              let b =
                List.fold_left Q.max
                  (Option.get (List.hd hs))
                  (List.map Option.get hs)
              in
              Some (P.scale (Q.inv k) (P.sub (P.const b) (P.var d)))
          | _ -> None
        else
          match List.map fst bs with
          | ls when List.for_all Option.is_some ls ->
              let b =
                List.fold_left Q.min
                  (Option.get (List.hd ls))
                  (List.map Option.get ls)
              in
              Some (P.scale (Q.inv (Q.neg k)) (P.sub (P.var d) (P.const b)))
          | _ -> None
      in
      let unsat phi =
        match sat_at "template_rank" ~nvars:n phi with
        | S.Unsat -> true
        | S.Sat _ -> false
        | exception S.Unknown _ -> false
      in
      let ranks r =
        List.for_all (fun c -> unsat (F.and_ [ c.form; lt r zero ])) tcells
        && List.for_all
             (fun (form, ts) ->
               let rt = subst_poly (fun w -> ts.(w)) r in
               unsat (F.and_ [ form; in_tcell ts; lt (P.sub r one) rt ]))
             apps
      in
      tcells <> []
      && List.exists (fun r -> ranks r) (List.filter_map candidate shifts)

(* ---------- one attempt ---------- *)

(* [attempt ~side sys ~init ~s0 ~p ~cap ~pieces ~rounds]: with [Upper], an
   inductive upper bound (one formula per predicate) below [cap], answered
   [Proved]; with [Lower], a lower template whose reading at the query's
   point violates [cap], under a bounded horizon, answered [Refuted] with
   the formula of [init]'s reading as the witness.  [None] otherwise.  The
   answer is only ever a candidate that passed the exact check. *)
let attempt ?(side = Upper) ?(regions = false) ?(query_cut = false)
    ?(sup_draws = false) ?(region_ends = false) ?(exceed_check = false)
    ?(limit_ends = false) ?(mixed = false) ?(cut_negated = false) ?(cut_box = false)
    (sys : system) ~init ~(s0 : Q.t array)
    ~(p : Q.t) ~cap ~pieces ~rounds =
  timed "template" @@ fun () ->
  let name = match side with Upper -> "upper" | Lower -> "lower" in
  let query_cut = query_cut && side = Upper in
  let cut = if query_cut then Some (init, s0) else None in
  match build ?cut ~cut_negated ~cut_box ~negated:region_ends sys ~pieces with
  | tpl when side = Lower && not (bounded_horizon tpl) ->
      trace (fun () ->
          "template: lower: no ranking function certifies a bounded horizon");
      None
  | tpl -> (
      (* [mixed]: a draw is read over regions also where an application
         argument mixes the state and a drawn variable, and every candidate is
         checked by pieces; a cut template does both already *)
      let mixed = tpl.cut || mixed in
      let nparams = tpl.nparams in
      let prog = { geq = []; nvars = nparams + 1 } in
      let margin = lvar nparams in
      (* the query: g(s0) <= p - t, or g(s0) >= p + t for a lower template
         (a constant cell on the wrong side of p: no program) *)
      let query () =
        match (locate tpl init s0, side) with
        | `Piece base, Upper ->
            prog.geq <-
              lsub (lsub (lconst p) margin) (affine_lin ~base s0) :: prog.geq
        | `Piece base, Lower ->
            prog.geq <-
              lsub (lsub (affine_lin ~base s0) (lconst p)) margin :: prog.geq
        | `Const q, Upper ->
            if Q.compare q p > 0 then prog.geq <- lconst Q.minus_one :: prog.geq
        | `Const q, Lower ->
            if Q.compare q p <= 0 then
              prog.geq <- lconst Q.minus_one :: prog.geq
      in
      (* [add_cti theta (j, x)]: the constraints of the CTI [x] of predicate
         [j]; whether the coefficients [theta] violate them (the progress
         property of the header) *)
      let add_cti theta (j, x) =
        tprof "template_add_cti" @@ fun () ->
        let aux = Hashtbl.create 8 in
        match locate tpl j x with
        | `Const _ -> false
        | `Piece base ->
            let before = List.length prog.geq in
            let e =
              eval_body ~side ~regions ~mixed ~sup_draws tpl
                prog theta aux j x
            in
            let added =
              List.filteri
                (fun i _ -> i < List.length prog.geq - before)
                prog.geq
            in
            let lhs = affine_lin ~base x in
            let c = Q.compare (value_of theta lhs aux) (value_of theta e aux) in
            (match side with
            | Upper -> prog.geq <- lsub lhs (ladd e margin) :: prog.geq
            | Lower -> prog.geq <- lsub (lsub e margin) lhs :: prog.geq);
            (match side with Upper -> c < 0 | Lower -> c > 0)
            || List.exists (fun g -> Q.sign (value_of theta g aux) < 0) added
      in
      (* [edges (j, x)]: the points of [x]'s piece obtained by moving one
         coordinate of [x] to a bound the piece's formula states on it (to
         the bound minus 1 where the bound itself lies outside the piece,
         the next integer state below an exclusive bound).  Why: within a
         piece whose successors stay in fixed pieces the constraint of a CTI
         is affine in the point, so it holds on the piece once it holds at
         the extreme points; the models of the check land anywhere, and
         on a chain of 500 states a single affine piece was not found within
         40 rounds of CTIs alone.  Only constraints are added (a heuristic
         for the program); nothing here is on the soundness path. *)
      let seen = Hashtbl.create 64 in
      let negated_bounds = region_ends in
      let edges (j, (x : Q.t array)) =
        match locate tpl j x with
        | `Const _ -> []
        | `Piece base ->
            let pf = piece_formula tpl j x in
            List.concat_map
              (fun k ->
                let lo, hi = bounds_of ~negated:region_ends pf k in
                List.filter_map
                  (fun w ->
                    let y = Array.copy x in
                    y.(k) <- w;
                    let key = (j, Array.to_list y) in
                    if Hashtbl.mem seen key then None
                    else
                      match locate tpl j y with
                      | `Piece b when b = base ->
                          Hashtbl.replace seen key ();
                          Some (j, y)
                      | _ -> None)
                  (List.concat
                     [
                       Option.to_list lo;
                       Option.to_list hi;
                       Option.to_list (Option.map (fun h -> Q.sub h Q.one) hi);
                     ]))
              (List.init (Array.length x) Fun.id)
      in
      (* [region_ends (j, x)] (with [region_ends]): the points obtained by
         moving one coordinate of the counterexample [x] to an end of the
         piece of F(G) it lies in (the bounds that piece's conditions state
         on that coordinate alone), where they stay in [x]'s piece of the
         candidate.  The excess F(G) - G is continuous on the closure of
         such a piece where both are affine there, so its supremum is
         approached at an end; a counterexample in the interior only cuts
         the coefficients that fail there, and the next one may lie closer
         to the end, without bound, when the lemma that holds is tight at
         that end (the ruin walk's 1/5 + 4/5 x, tight both at the query and
         where x + 1/4 reaches the failure set).  Each point added is a
         necessary condition of inductiveness at a state of the cell, so
         the program still only proposes. *)
      let psis = if region_ends then Some (Hashtbl.create 16) else None in
      let region_ends (j, (x : Q.t array)) =
        match psis with
        | None -> []
        | Some t -> (
            match (Hashtbl.find_opt t (j, Array.to_list x), locate tpl j x) with
            | Some psi, `Piece base ->
                List.concat_map
                  (fun k ->
                    let lo, hi = bounds_of ~negated:true psi k in
                    List.filter_map
                      (fun w ->
                        let y = Array.copy x in
                        y.(k) <- w;
                        let key = (j, Array.to_list y) in
                        if Hashtbl.mem seen key then None
                        else
                          match locate tpl j y with
                          | `Piece b when b = base ->
                              Hashtbl.replace seen key ();
                              count "template_region_ends";
                              Some (j, y)
                          | _ -> None
                          | exception Decline _ -> None)
                      (Option.to_list lo @ Option.to_list hi))
                  (List.init (Array.length x) Fun.id)
            | _ -> [])
      in
      (* [limits (j, x)] (with [limit_ends]): for each end of [x]'s piece
         that [edges] drops because the end itself lies outside the piece
         (an exclusive bound: the next piece's closed end, or another
         cell), the pair (y, y') of the end and a point of the piece just
         inside it, [x] moved along one coordinate.  At y the program is
         constrained by the limit of the counterexample constraint from
         inside the piece: the piece's own affine value at y against the
         body read at y with every choice made at y' (see [eval_body]'s
         [~toward]), so an application lands in the piece its argument
         reaches from the open side.  Why: where the bound holds with
         equality at an end that is the closed end of the next piece (the
         4-piece attempt of a walk whose value 21/61 is attained at 1/4,
         with 3/4 tight too), the counterexamples approach the end from
         the open side, each cuts only the coefficients that fail at
         itself, and 40 rounds ended at 1/4 - 2^-22 without a lemma (1 run);
         every point of the piece imposes a constraint whose coefficients
         are continuous up to the end, so their limit at the end is the
         constraint the lemma must meet there.  A heuristic for the
         program like [edges]: nothing here is on the soundness path. *)
      let lseen = Hashtbl.create 16 in
      let limits (j, (x : Q.t array)) =
        if not limit_ends then []
        else
          match locate tpl j x with
          | `Const _ -> []
          | `Piece base ->
              let pf = piece_formula tpl j x in
              let same y =
                match locate tpl j y with
                | `Piece b -> b = base
                | `Const _ -> false
                | exception Decline _ -> false
              in
              List.concat_map
                (fun k ->
                  let lo, hi = bounds_of ~negated:negated_bounds pf k in
                  List.filter_map
                    (fun (w, sgn) ->
                      let y = Array.copy x in
                      y.(k) <- w;
                      let dist = Q.abs (Q.sub w x.(k)) in
                      if same y || Q.sign dist = 0 then None
                      else
                        (* a point inside the piece, closer to the end than
                           any other breakpoint is likely to be *)
                        let eps =
                          Q.min
                            (Q.div dist (Q.of_int 2))
                            (Q.of_ints 1 (1 lsl 30))
                        in
                        let y' = Array.copy x in
                        y'.(k) <- Q.add w (Q.mul (Q.of_int sgn) eps);
                        let key = (j, base, Array.to_list y) in
                        if Hashtbl.mem lseen key || not (same y') then None
                        else (
                          Hashtbl.replace lseen key ();
                          Some (j, base, y, y')))
                    (List.map (fun w -> (w, 1)) (Option.to_list lo)
                    @ List.map (fun w -> (w, -1)) (Option.to_list hi)))
                (List.init (Array.length x) Fun.id)
      in
      (* the limit constraint at [y] of the piece at [base]; a reading that
         declines adds nothing (its partial constraints are withdrawn) *)
      let add_limit theta (j, base, y, y') =
        let geq = prog.geq and nvars = prog.nvars in
        let aux = Hashtbl.create 8 in
        match
          eval_body ~side ~regions ~mixed ~sup_draws ~toward:y' tpl prog
            theta aux j y
        with
        | e ->
            count "template_limit_end";
            trace (fun () ->
                Printf.sprintf "template: limit constraint at P%d(%s)" j
                  (String.concat "," (Array.to_list (Array.map Q.to_string y))));
            let lhs = affine_lin ~base y in
            prog.geq <-
              (match side with
              | Upper -> lsub lhs (ladd e margin)
              | Lower -> lsub (lsub e margin) lhs)
              :: prog.geq
        | exception Decline _ ->
            prog.geq <- geq;
            prog.nvars <- nvars
      in
      (* [tangents theta (j, x)] (with [limit_ends] and [region_ends]): at
         each end y of the piece of F(G) that the counterexample [x] lies in
         (one coordinate of [x] moved to a bound that piece states on it,
         [y] still in [x]'s piece of the candidate), the excess E = G - F(G)
         (upper side; F(G) - G for a lower template) along the segment from
         y to x is a polynomial in the position while every choice of the
         reading stays that of [x].  It is sampled at y + s (x - y) for
         s = 1, 1/2, ..., 1/64, interpolated, and checked at s = 3/4.  When
         its value at y vanishes for every choice of coefficients, the
         constraint E >= 0 near y on x's side needs its first derivative at
         y to be >= 0, which is added.  Why: on a walk W(x + z), z uniform
         on [-1, 1], absorbed at x <= 0, the excess of a + b x at x below 1
         is (1 - x)/2 (a + b (1 - x)/2 - 1) up to the sign of b: it vanishes
         at 1 for every a, b, so the point constraints at 1 - 2^-k ask
         a >= 1 - b 2^-(k+1) and never a >= 1, and 40 rounds ended without
         a lemma (1 run).  A necessary condition of inductiveness at states
         of the cell, so the program still only proposes; a sample the
         reading declines, an auxiliary variable, a point outside the cell or
         a failed check at 3/4 adds nothing. *)
      let tseen = Hashtbl.create 16 in
      let lnorm (e : lin) =
        let t = Hashtbl.create 8 in
        List.iter
          (fun (i, q) ->
            Hashtbl.replace t i
              (Q.add q (Option.value ~default:Q.zero (Hashtbl.find_opt t i))))
          e.terms;
        ( e.c,
          List.sort compare
            (Hashtbl.fold
               (fun i q acc -> if Q.sign q = 0 then acc else (i, q) :: acc)
               t []) )
      in
      let lzero e =
        let c, ts = lnorm e in
        Q.sign c = 0 && ts = []
      in
      let tangents theta (j, (x : Q.t array)) =
        match psis with
        | None -> ()
        | Some _ when not limit_ends -> ()
        | Some t -> (
            match (Hashtbl.find_opt t (j, Array.to_list x), locate tpl j x) with
            | Some psi, `Piece base ->
                let at p =
                  if
                    (not (F.eval_q (fun w -> p.(w)) psi))
                    ||
                    match locate tpl j p with
                    | `Piece b -> b <> base
                    | `Const _ -> true
                    | exception Decline _ -> true
                  then None
                  else
                    let geq = prog.geq and nvars = prog.nvars in
                    let aux = Hashtbl.create 8 in
                    let r =
                      match
                        eval_body ~side ~regions ~mixed ~sup_draws tpl prog
                          theta aux j p
                      with
                      | e when prog.nvars = nvars ->
                          let g = affine_lin ~base p in
                          Some
                            (match side with
                            | Upper -> lsub g e
                            | Lower -> lsub e g)
                      | _ -> None
                      | exception Decline _ -> None
                    in
                    prog.geq <- geq;
                    prog.nvars <- nvars;
                    r
                in
                List.iter
                  (fun k ->
                    let lo, hi = bounds_of ~negated:true psi k in
                    List.iter
                      (fun w ->
                        let key = (j, k, Array.to_list x, w) in
                        if
                          (not (Q.equal w x.(k))) && not (Hashtbl.mem tseen key)
                        then (
                          Hashtbl.replace tseen key ();
                          let pt s =
                            let y = Array.copy x in
                            y.(k) <- Q.add w (Q.mul s (Q.sub x.(k) w));
                            y
                          in
                          let ss = List.init 7 (fun i -> Q.of_ints 1 (1 lsl i)) in
                          let samples = List.map (fun s -> (s, at (pt s))) ss in
                          if List.for_all (fun (_, e) -> Option.is_some e) samples
                          then
                            let samples =
                              List.map (fun (s, e) -> (s, Option.get e)) samples
                            in
                            (* Newton's divided differences over linear forms *)
                            let xs = Array.of_list (List.map fst samples) in
                            let n = Array.length xs in
                            let d = Array.of_list (List.map snd samples) in
                            for l = 1 to n - 1 do
                              for i = n - 1 downto l do
                                d.(i) <-
                                  lscale
                                    (Q.inv (Q.sub xs.(i) xs.(i - l)))
                                    (lsub d.(i) d.(i - 1))
                              done
                            done;
                            let value s0 =
                              let acc = ref (lconst Q.zero) and prod = ref Q.one in
                              for i = 0 to n - 1 do
                                acc := ladd !acc (lscale !prod d.(i));
                                prod := Q.mul !prod (Q.sub s0 xs.(i))
                              done;
                              !acc
                            in
                            let slope0 =
                              (* d/ds of sum_i d_i prod_{m<i} (s - s_m) at 0 *)
                              let acc = ref (lconst Q.zero) in
                              for i = 1 to n - 1 do
                                let dp = ref Q.zero in
                                for l = 0 to i - 1 do
                                  let p = ref Q.one in
                                  for m = 0 to i - 1 do
                                    if m <> l then p := Q.mul !p (Q.neg xs.(m))
                                  done;
                                  dp := Q.add !dp !p
                                done;
                                acc := ladd !acc (lscale !dp d.(i))
                              done;
                              !acc
                            in
                            let s3 = Q.of_ints 3 4 in
                            match at (pt s3) with
                            | Some e3 when lzero (lsub (value s3) e3) ->
                                if lzero (value Q.zero) && not (lzero slope0)
                                then (
                                  count "template_end_tangent";
                                  trace (fun () ->
                                      Printf.sprintf
                                        "template: tangent constraint at \
                                         P%d(%s) toward coordinate %d = %s"
                                        j
                                        (String.concat ","
                                           (Array.to_list
                                              (Array.map Q.to_string (pt Q.zero))))
                                        k (Q.to_string x.(k)));
                                  prog.geq <- slope0 :: prog.geq)
                            | _ -> ()))
                      (Option.to_list lo @ Option.to_list hi))
                  (List.init (Array.length x) Fun.id)
            | _ -> ())
      in
      let rec loop round theta =
        if round > rounds then (
          trace (fun () ->
              Printf.sprintf "template: %s: %d pieces, no lemma in %d rounds"
                name pieces rounds);
          None)
        else
          match
            tprof "template_ctis" (fun () ->
                ctis ~side ~by_pieces:mixed ~exceed_check ?psis tpl theta
                  ~limit:16)
          with
          | Error r ->
              trace (fun () -> "template: check undecided: " ^ r);
              None
          | Ok [] -> (
              let u =
                Array.mapi (fun j _ -> [ formula tpl theta j ]) sys.arity
              in
              let n = sys.arity.(init) in
              match side with
              | Upper when leq_bound u.(init) cap ~n ->
                  trace (fun () ->
                      Printf.sprintf
                        "template: inductive lemma with %d pieces after %d \
                         rounds"
                        pieces round);
                  count "template_lemma";
                  Some (Proved u)
              | Lower
                when find_violation (formula tpl theta init) ~na:(n + 1) cap ~n
                     <> None ->
                  trace (fun () ->
                      Printf.sprintf
                        "template: lower template with %d pieces after %d \
                         rounds violates the cap"
                        pieces round);
                  count "template_lower";
                  Some (Refuted (formula tpl theta init))
              | _ ->
                  trace (fun () ->
                      Printf.sprintf
                        "template: %s: inductive, but not past the cap" name);
                  None)
          | Ok cs -> (
              count ~by:(List.length cs) "template_cti";
              tprof_line (Printf.sprintf "%d pieces, round %d" pieces round);
              trace (fun () ->
                  Printf.sprintf
                    "template: %s: %d pieces, round %d: theta [%s]; CTIs %s"
                    name pieces round
                    (String.concat "; "
                       (Array.to_list (Array.map Q.to_string theta)))
                    (String.concat " "
                       (List.map
                          (fun (j, x) ->
                            Printf.sprintf "P%d(%s)" j
                              (String.concat ","
                                 (Array.to_list (Array.map Q.to_string x))))
                          cs)));
              let progress =
                List.fold_left (fun acc c -> add_cti theta c || acc) false cs
              in
              List.iter
                (fun c ->
                  List.iter (fun e -> ignore (add_cti theta e)) (edges c))
                cs;
              List.iter
                (fun c ->
                  List.iter (fun e -> ignore (add_cti theta e)) (region_ends c))
                cs;
              List.iter (fun c -> List.iter (add_limit theta) (limits c)) cs;
              List.iter (tangents theta) cs;
              if not progress then (
                (* the evaluation disagrees with the check: stop rather
                   than propose the same coefficients again *)
                trace (fun () -> "template: no progress at a counterexample");
                count "template_no_progress";
                None)
              else
                match
                  tprof "template_solve_program" (fun () ->
                      solve_program prog ~nparams)
                with
                | None ->
                    trace (fun () ->
                        Printf.sprintf
                          "template: %s: %d pieces, no coefficients after %d \
                           rounds"
                          name pieces round);
                    None
                | Some theta ->
                    let theta =
                      if tpl.cut then balanced tpl prog ~nparams theta
                      else theta
                    in
                    loop (round + 1) theta)
      in
      try
        query ();
        match solve_program prog ~nparams with
        | None -> None
        | Some theta ->
            loop 1 (if tpl.cut then balanced tpl prog ~nparams theta else theta)
      with
      | Decline r ->
          trace (fun () -> "template: declined: " ^ r);
          None
      | Z3.Error r ->
          trace (fun () -> "template: the program could not be solved: " ^ r);
          None)

(* Raised at the first cell or satisfiability query past an attempt's work
   allowance ([with_work_limit]). *)
exception Work_share

(* [with_work_limit ~limit f]: [f ()], abandoned with [Work_share] at the
   first cell the CAD library starts or satisfiability query asked once the
   calling domain's [work ()] has grown by [limit] since the call; the work
   used is added to [used] however [f] ends.  The CAD library's check hook is
   the abandonment point (nothing there is half-updated, so nothing of the
   computation abandoned remains), chained after the hook already installed.
   For the duration of [f] a sliced portfolio does not hand the processor to
   another search (its time slice is suspended): the hook and the work
   counters belong to the domain, so another search's turn inside [f] would
   be counted as [f]'s work and could be abandoned by [f]'s limit.  The turn
   resumes its slice afterwards, so [f]'s time is charged to the search that
   asked for it. *)
let with_work_limit ~limit ~used f =
  let start = work () in
  let hook = Domain.DLS.get Cad.Stats.check_key in
  let slice = Domain.DLS.get slice_key in
  let prev_hook = !hook and prev_slice = !slice in
  (hook :=
     fun () ->
       prev_hook ();
       if work () - start >= limit then raise Work_share);
  slice := None;
  Common.Timer.protect
    ~finally:(fun () ->
      hook := prev_hook;
      slice := prev_slice;
      used := !used + (work () - start))
    f

(* [generaliser ~work_share ~work_first ~limit_ends ~regions ~max_pieces
   ~rounds ~lower sys ~init ~s0 ~p ~cap ~prove]:
   the closure the search calls after each depth whose refinement succeeded;
   each call makes the next attempt (1, 2, 4, ... pieces up to
   [max_pieces]): an upper template when [prove], then a lower one when
   [lower]; it answers the first [Proved] or [Refuted] found, [None]
   otherwise and after the last attempt.  [regions]: upper attempts read
   draws over regions (see [sym]).  [limit_ends] and [mixed] are passed to
   [attempt]'s upper attempts, and [query_cut_negated] and [query_box] as
   its [cut_negated] and [cut_box].
   [work_share] (rho; 0: no limit) and [work_first] (A_0): the attempts'
   total work W_t (counted by [work], from the closure's creation on) stays
   below max(A_0, W_s / rho) plus one unit, W_s being the rest of the work
   done since then (the searches of the run); a call with no allowance left
   makes no attempt and keeps the piece count for a later call, and an
   attempt that reaches the allowance stops as "no lemma".  Only proposals
   are omitted, so every answer is still one an exact check admitted.
   Every parameter is a required label: callers apply this function up to
   [~lower] and pass the partial application as the search's generaliser,
   and an optional parameter there would not be erased (no positional
   argument follows it in that application), so it would stay in the
   closure's type and the closure would no longer fit the search's. *)
let generaliser ~work_share ~work_first ~limit_ends ~mixed ~regions ~query_cut
    ~query_cut_negated ~query_box ~sup_draws ~region_ends ~exceed_check
    ~max_pieces ~rounds ~lower
    (sys : system) ~init ~s0 ~p ~cap ~prove =
  let next = ref 1 in
  let base = work () and spent = ref 0 in
  (* the work the attempts may still use now; [max_int] without a share *)
  let allowance () =
    if work_share <= 0 then max_int
    else max work_first ((work () - base - !spent) / work_share) - !spent
  in
  let limited f =
    if work_share <= 0 then f ()
    else
      match with_work_limit ~limit:(allowance ()) ~used:spent f with
      | r ->
          trace (fun () ->
              Printf.sprintf "template: work share: attempt ended at %d/%d"
                !spent
                (work () - base - !spent));
          r
      | exception Work_share ->
          count "template_work_stop";
          trace (fun () ->
              Printf.sprintf "template: work share: stopped at %d/%d" !spent
                (work () - base - !spent));
          None
  in
  fun () ->
    if !next > max_pieces then None
    else if allowance () <= 0 then (
      count "template_work_wait";
      None)
    else
      let pieces = !next in
      next := 2 * pieces;
      let up () =
        if prove then
          limited (fun () ->
              attempt ~side:Upper ~regions ~query_cut ~sup_draws ~region_ends
                ~exceed_check ~limit_ends ~mixed ~cut_negated:query_cut_negated
                ~cut_box:query_box sys ~init ~s0 ~p ~cap ~pieces ~rounds)
        else None
      in
      match up () with
      | Some a -> Some a
      | None ->
          if lower && allowance () > 0 then
            limited (fun () ->
                attempt ~side:Lower sys ~init ~s0 ~p ~cap ~pieces ~rounds)
          else None
