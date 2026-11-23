(* Model-based projection and covering for formulas whose polynomials are all
   linear (total degree at most one), the linear counterpart of [SingleCell]
   and [LazardCell] with the same interface and the same contract:

   - [mbp ~nkeep phi m]: phi must hold at the model m (Array.length m = n,
     every variable of phi below n, 0 <= nkeep <= n); the result psi is a
     conjunction of linear sign conditions over the kept variables
     0 .. nkeep-1 with m |= psi and psi => exists x_nkeep .. x_{n-1}. phi;
     it is a function of (phi, m), and for a fixed phi it ranges over
     finitely many formulas.
   - [cover ~nvars ~nkeep phi]: a quantifier-free formula equivalent to
     exists x_nkeep .. x_{nvars-1}. phi, the disjunction of [mbp] results over
     models of phi outside the disjuncts found so far.

   The projection is the model-based projection for linear real arithmetic of
   Komuravelli, Gurfinkel and Chaki (CAV 2014) in its Fourier-Motzkin form
   with the bound chosen by the model (as in Bjorner and Janota, LPAR 2015):
   take the implicant of phi at m (each atom's polynomial with its sign at m:
   [SingleCell.implicant]), then eliminate the variables from the highest
   down.  For a variable x:
   - if some atom c*x + r = 0 has c <> 0 (the first such atom in implicant
     order), substitute x := -r/c into every atom and drop that equation --
     exact, since the equation determines x;
   - otherwise every atom mentioning x is strict (the implicant's signs are
     -1, 0 or 1, and 0 was the case above), so it reads x > l (a lower bound)
     or x < u (an upper bound) with l, u linear in the remaining variables.
     If there is no lower or no upper bound, the atoms mentioning x are
     dropped (x tends to minus or plus infinity).  Otherwise let l* be the
     lower bound largest at m (the first in implicant order among equals);
     the atoms mentioning x are replaced by l* >= l for every lower bound l
     and u > l* for every upper bound u.
   Contract: every replacement atom holds at m (l* is the largest lower bound
   there, and l*(m) < x(m) < u(m)); conversely, under the replacement atoms
   the open interval (l*, min u) is non-empty and every x in it satisfies
   every original atom, so psi => exists x. (the implicant) => exists x. phi.
   Finite image: the atoms produced are linear combinations built from phi's
   atoms by a choice, per eliminated variable, of an equation or of l* among
   finitely many candidates, so for a fixed phi finitely many psi exist.
   The covering terminates because each round adds a disjunct that holds at
   a model outside the earlier disjuncts, so the disjuncts are distinct
   members of that finite family; models come from Z3 ([NraSat.sat]),
   checked exactly there. *)

(* [is_linear_poly p]: total degree at most one. *)
let rec is_linear_poly (p : Poly.t) =
  match p with
  | Poly.C _ -> true
  | Poly.P (_, cs) ->
      Array.length cs <= 2
      && (Array.length cs < 2 || Poly.is_const cs.(1))
      && is_linear_poly cs.(0)

(* [is_linear phi]: every polynomial of phi has total degree at most one. *)
let is_linear (phi : Formula.t) =
  List.for_all is_linear_poly (Formula.polys phi)

(* [split x p]: for linear p, the rational coefficient c of variable x and the
   rest r (linear, without x) with p = c*x + r. *)
let split x (p : Poly.t) =
  let a = Poly.coeffs_in x p in
  let r = if Array.length a > 0 then a.(0) else Poly.zero in
  let c =
    if Array.length a > 1 then
      match a.(1) with
      | Poly.C q -> q
      | _ -> invalid_arg "LinearCell: nonlinear polynomial"
    else Q.zero
  in
  (c, r)

(* [eliminate x atoms m]: the atoms after eliminating x as described in the
   header; [atoms] are (p, rel) with rel in Lt, Eq, Gt, Le, Ge (the latter
   two only as produced by an earlier elimination), all holding at m. *)
let eliminate x (atoms : (Poly.t * Formula.rel) list) (m : Ran.t array) =
  let with_x, without =
    List.partition (fun (p, _) -> not (Q.equal (fst (split x p)) Q.zero)) atoms
  in
  if with_x = [] then atoms
  else
    match List.find_opt (fun (_, rel) -> rel = Formula.Eq) with_x with
    | Some ((p, _) as eq) ->
        let c, r = split x p in
        let s = Poly.scale (Q.neg (Q.inv c)) r in
        List.filter_map
          (fun ((q, rel) as a) ->
            if a == eq then None else Some (Poly.subst x s q, rel))
          atoms
    | None ->
        (* x > l or x >= l (lower), x < u or x <= u (upper), with strictness *)
        let bounds =
          List.map
            (fun (p, rel) ->
              let c, r = split x p in
              let b = Poly.scale (Q.neg (Q.inv c)) r in
              (* c*x + r rel 0  <=>  x rel' b with rel' flipped when c < 0 *)
              let rel' =
                if Q.sign c > 0 then rel
                else
                  match rel with
                  | Formula.Lt -> Formula.Gt
                  | Gt -> Lt
                  | Le -> Ge
                  | Ge -> Le
                  | r -> r
              in
              (rel', b))
            with_x
        in
        let lowers =
          List.filter_map
            (fun (rel, b) ->
              match rel with
              | Formula.Gt -> Some (b, true)
              | Ge -> Some (b, false)
              | _ -> None)
            bounds
        in
        let uppers =
          List.filter_map
            (fun (rel, b) ->
              match rel with
              | Formula.Lt -> Some (b, true)
              | Le -> Some (b, false)
              | _ -> None)
            bounds
        in
        if lowers = [] || uppers = [] then without
        else
          (* the largest lower bound at m; among equal values a strict one,
             then the first *)
          let best =
            List.fold_left
              (fun (bb, bs) (b, s) ->
                let c = Ran.sign_at m (Poly.sub b bb) in
                if c > 0 || (c = 0 && s && not bs) then (b, s) else (bb, bs))
              (List.hd lowers) (List.tl lowers)
          in
          let lstar, lstrict = best in
          let from_lowers =
            List.map
              (fun (b, s) ->
                (* x > lstar (or >=) must imply x > b (or >=): lstar >= b,
                   and lstar > b when b is strict and lstar is not *)
                ( Poly.sub lstar b,
                  if s && not lstrict then Formula.Gt else Formula.Ge ))
              lowers
          in
          let from_uppers =
            List.map
              (fun (u, s) ->
                (* some x with lstar < x < u (or <=): u > lstar, or u >= lstar
                   when both are non-strict *)
                ( Poly.sub u lstar,
                  if s || lstrict then Formula.Gt else Formula.Ge ))
              uppers
          in
          without @ from_lowers @ from_uppers

let mbp ~nkeep (phi : Formula.t) (m : Ran.t array) =
  let n = Array.length m in
  if nkeep < 0 || nkeep > n then invalid_arg "LinearCell.mbp: nkeep";
  Stats.single_cell ();
  let atoms =
    (* global-ok: local to one call *) ref (SingleCell.implicant phi m)
  in
  for x = n - 1 downto nkeep do
    atoms := eliminate x !atoms m
  done;
  Formula.and_ (List.map (fun (p, rel) -> Formula.atom p rel) !atoms)

let cover ~nvars ~nkeep (phi : Formula.t) =
  let disjuncts = (* global-ok: local to one call *) ref [] in
  let current () = Formula.or_ (List.rev !disjuncts) in
  let rec round k =
    if k > 1_000_000 then failwith "LinearCell.cover: no fixpoint";
    match
      NraSat.sat ~nvars (Formula.and_ [ phi; Formula.not_ (current ()) ])
    with
    | NraSat.Unsat -> ()
    | NraSat.Sat m ->
        let psi = mbp ~nkeep phi m in
        (* a projection that misses its own model would let the next round
           find the same model again, forever: stop on the contract breach *)
        if not (Formula.eval_at m psi) then
          failwith "LinearCell.cover: a projection does not hold at its model";
        disjuncts := psi :: !disjuncts;
        round (k + 1)
  in
  round 0;
  current ()
