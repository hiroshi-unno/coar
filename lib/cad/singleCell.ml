(* Model-based projection by one cylindrical cell around a model (in the
   sense of Komuravelli, Gurfinkel and Chaki, CAV 2014, for nonlinear real
   arithmetic as in Jovanovic and Dutertre, CAV 2021, Section 4): given a
   quantifier-free formula [phi] over the variables 0 .. n-1 and a model [m]
   of [phi], a quantifier-free formula [psi] over the kept variables
   0 .. k-1 with

     (1) m restricted to 0 .. k-1 satisfies psi;
     (2) psi implies (exists k .. n-1. phi);
     (3) for a fixed phi, psi ranges over finitely many formulas as m varies;
     (4) psi is a function of (phi, m) (no hidden choice).

   The variable order puts the kept variables first: the eliminated ones are
   k .. n-1, the largest.  A caller with a value variable places it last
   among the kept ones.

   Construction.  An implicant of phi at m is fixed deterministically: the
   atoms whose sign at m decides phi's truth along a left-to-right walk
   (every atom of a true conjunction, the first true disjunct of a
   disjunction, all atoms under a negation), each taken with the exact sign
   it has at m.  Every point where these polynomials have the same signs as
   at m satisfies phi.  The cell is the cell containing m of the cylindrical
   decomposition adapted to the implicant's polynomials over the
   derivative-closed coprime basis of [Decomp]: the conjunction, over every
   level, of the sign at m of every basis member of that level.  That
   conjunction defines the cell exactly (Thom's lemma, the basis being closed
   under derivatives in each level's variable), every implicant polynomial is
   sign-invariant on it, and the cell is cylindrical, so its projection onto
   0 .. k-1 is the cell of the induced decomposition, defined exactly by the
   conjunction over the levels 0 .. k-1 alone.  Dropping the levels k .. n-1
   gives psi, and (1), (2) follow.  (3): there are finitely many implicants
   (sets of atoms of phi with a sign each), each with a fixed basis, and psi
   is a sign vector over that basis.  (4): the walk and the basis are
   deterministic.

   The cell is a cell of the full decomposition adapted to the implicant,
   not the coarser single cell a levelwise construction would return; it is
   correct and finite-image, only smaller than necessary, so a covering loop
   over it may take more rounds. *)

(* [implicant phi m]: the polynomials of the implicant of [phi] at [m]
   described above, each with its sign at [m] as a relation, first-occurrence
   order, without duplicates.  Requires [m] to give every variable of [phi]
   and [phi] to hold at [m] (raises [Invalid_argument] otherwise). *)
let implicant (phi : Formula.t) (m : Ran.t array) =
  let memo = (* global-ok: local to one call *) ref [] in
  let sign p =
    match List.find_opt (fun (q, _) -> Poly.equal p q) !memo with
    | Some (_, s) -> s
    | None ->
        let s = Ran.sign_at m p in
        memo := (p, s) :: !memo;
        s
  in
  let acc = (* global-ok: local to one call *) ref [] in
  let take p = if not (List.exists (Poly.equal p) !acc) then acc := p :: !acc in
  let rec walk = function
    | Formula.True | Formula.False -> ()
    | Formula.Atom (p, _) -> take p
    | Formula.And fs -> List.iter walk fs
    | Formula.Or fs -> (
        match List.find_opt (Formula.eval_with sign) fs with
        | Some f -> walk f
        | None -> invalid_arg "SingleCell.implicant: formula false at model")
    | Formula.Not f -> List.iter take (Formula.polys f)
  in
  if not (Formula.eval_with sign phi) then
    invalid_arg "SingleCell.implicant: formula false at model";
  walk phi;
  List.rev_map (fun p -> (p, Formula.rel_of_sign (sign p))) !acc

(* [mbp ~nkeep phi m]: the projection [psi] described in the header, over
   the kept variables 0 .. nkeep-1; [Array.length m] is the number of
   variables n, every variable of [phi] is below n, 0 <= nkeep <= n, and [phi]
   holds at [m].  With [nkeep = 0] the result is [True] (the projection onto
   no variables of a nonempty set).  May raise [Decomp.Degenerate_lift] when
   a lifting step cannot decide; it never returns a wrong cell. *)
(* A cache of bases keyed by the implicant's polynomial list, owned by the
   caller (no global state, so calls from different domains do not share
   it); the result does not depend on whether a cache is passed. *)
type cache = (int * Poly.t list * Poly.t list array) list ref

let new_cache () : cache = ref []

let basis_of ?cache n polys =
  let polys = List.sort Poly.compare polys in
  let same a b =
    List.length a = List.length b && List.for_all2 Poly.equal a b
  in
  match cache with
  | None -> Decomp.basis n polys
  | Some c -> (
      match List.find_opt (fun (n', ps, _) -> n' = n && same ps polys) !c with
      | Some (_, _, b) -> b
      | None ->
          let b = Decomp.basis n polys in
          c := (n, polys, b) :: !c;
          b)

let mbp ?cache ~nkeep (phi : Formula.t) (m : Ran.t array) =
  let n = Array.length m in
  if nkeep < 0 || nkeep > n then invalid_arg "SingleCell.mbp: nkeep";
  let imp = implicant phi m in
  if nkeep = 0 then Formula.True
  else
    let () = Stats.single_cell () in
    let basis = basis_of ?cache n (List.map fst imp) in
    let atoms = ref [] in
    for v = 0 to nkeep - 1 do
      List.iter
        (fun q ->
          atoms :=
            Formula.atom q (Formula.rel_of_sign (Ran.sign_at m q)) :: !atoms)
        basis.(v)
    done;
    Formula.and_ (List.rev !atoms)

(* [cover ~nkeep phi]: a quantifier-free formula over 0 .. nkeep-1
   equivalent to (exists nkeep .. n-1. phi), n = [nvars], built as the
   disjunction of [mbp] results at models of phi outside the disjunction so
   far.  Models are sample points of a decomposition adapted to phi and to
   the disjunction so far, so every round either finds no uncovered model
   (and then the disjunction is equivalent: a point of the projection lies in
   the projection of some satisfying cell, whose sample would be uncovered
   if that cell were not covered) or adds a new disjunct; the finite image
   of [mbp] bounds the rounds.  [False] when phi is unsatisfiable. *)
let cover ~nvars ~nkeep (phi : Formula.t) =
  let cache = new_cache () in
  let disjuncts = (* global-ok: local to one call *) ref [] in
  let current () = Formula.or_ (List.rev !disjuncts) in
  let rec round n =
    if n > 100_000 then failwith "SingleCell.cover: no fixpoint";
    let cov = current () in
    let target = Formula.and_ [ phi; Formula.not_ cov ] in
    let _, cells = Decomp.of_formula nvars target in
    match cells with
    | [] -> ()
    | _ ->
        List.iter
          (fun (c : Decomp.cell) ->
            if not (Formula.eval_at c.sample (current ())) then
              disjuncts := mbp ~cache ~nkeep phi c.sample :: !disjuncts)
          cells;
        round (n + 1)
  in
  round 0;
  current ()
