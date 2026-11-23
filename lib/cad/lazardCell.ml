(* A levelwise single cylindrical cell on Lazard's projection, and the
   model-based projection built on it.

   Construction (after the levelwise single cell of Nalbach, Abraham, Specht,
   Brown, Davenport and England, J. Symb. Comput. 2024, carried onto
   Lazard's projection, whose validity is McCallum, Parusinski and Paunescu,
   J. Symb. Comput. 2019, with the equational-constraint theorem of Nair's
   thesis, Bath 2021, Thm. 18): given finitely many irreducible polynomials
   [P] over the variables 0 .. n-1 and a sample point [s] with real
   algebraic coordinates, return cells R_1 .. R_n, R_{v+1} over R_v, each a
   section "the k-th real root of q" or a sector between two such roots
   (or unbounded), such that every polynomial of [P] has constant sign on
   R_n.  Levels are processed from the top variable down; processing level v
   emits requirements -- sign-invariance (Sgn) or valuation-invariance (Val)
   of polynomials of lower level -- that make the chosen interval at level v
   delineable over the cell below.  At each level:

   1. a polynomial needing only its sign that vanishes identically over the
      sample's prefix (nullified) is discharged: it vanishes on the whole
      cylinder once its leading coefficient, trailing coefficient and
      discriminant are valuation-invariant below;
   2. every remaining (active) polynomial is evaluated at the prefix in
      Lazard's sense -- the lexicographically least nonzero coefficient of
      its expansion about the prefix, computed by differentiating instead of
      dividing -- giving its describing polynomial q, whose real roots over
      the prefix are the polynomial's root functions;
   3. the interval around the sample is a section of a vanishing polynomial
      (a non-nullified one preferred) or the sector between the nearest roots
      below and above;
   4. (describing step) for each boundary polynomial the coefficients of q
      of degree >= its degree at the prefix get Sgn, and the factors of
      every derivative of q in the level's variable join the level, so that
      by Thom's lemma the signs of q and its derivatives define the interval
      exactly; steps 2-3 are redone until nothing is added;
   5. the requirements of the chosen case are emitted: delineability of each
      active polynomial, root orderings against the boundary polynomials
      only (resultants with them, not with every pair), and in a section of
      a non-nullified polynomial only resultants with it (equational
      constraint).

   Conservative mode, the only one [mbp] uses, gives every polynomial other
   than the level's variable the general delineability rule (leading
   coefficient, trailing coefficient and discriminant valuation-invariant),
   so the construction rests only on the validity theorem of Lazard's
   projection and not on its variant without the trailing coefficient,
   whose published proof is a sketch.  Default mode uses that variant where
   the leading coefficient does not vanish at the sample.

   Valuation-invariance is never decided here: a requirement is emitted and
   becomes, at its own level, a polynomial whose roots bound the cell; the
   two kinds differ only in which polynomials a section must still order
   against (step 5) and in step 1.

   Factors.  Every requirement on a polynomial is a requirement on each of
   its irreducible factors over Q, stored in [Mfactor]'s canonical form, so
   that "p <> b" and membership are decidable.  [Mfactor] may give up
   splitting a large factor; [certified] then turns false and the factor
   kept may be reducible -- the cell is then still checked by the callers'
   self-checks, but the argument above assumes irreducible factors.

   Interface as [SingleCell]: [mbp ~nkeep phi m] and [cover]. *)

type kind = Sgn | Val
type bound = { poly : Poly.t; index : int }
(* the [index]-th (from 1) distinct real root of [poly] over the prefix *)

type interval =
  | Section of bound
  | Sector of bound option * bound option (* lower, upper; None = infinite *)

type level_out = {
  interval : interval;
  descr : (Poly.t * int) list;
      (* sign conditions (polynomial, sign at the sample); empty without the
         describing step *)
}

exception Zero_requirement of string

(* set to false by [Mfactor] giving up on some factor; per domain, never
   reset, so it says whether any factorisation in this domain so far gave up *)
let certified_key = Domain.DLS.new_key (fun () -> ref true)
let certified () = Domain.DLS.get certified_key

let tdeg p =
  let rec go = function
    | Poly.C _ -> 0
    | Poly.P (_, cs) ->
        let best = ref 0 in
        Array.iteri (fun i c -> best := max !best (i + go c)) cs;
        !best
  in
  go p

(* the fixed order on polynomials: level, total degree, canonical form *)
let order_cmp a b =
  let c = Int.compare (Poly.level a) (Poly.level b) in
  if c <> 0 then c
  else
    let c = Int.compare (tdeg a) (tdeg b) in
    if c <> 0 then c else Poly.compare a b

let factors g =
  Stats.pause_point ();
  let r = Mfactor.factors g in
  if not r.certified then certified () := false;
  r.factors

(* requirement sets, one per level: (polynomial, kind), at most one entry
   per polynomial, Val dominating Sgn *)
type reqs = (Poly.t * kind) list array

let add_req (qs : reqs) h kind =
  let v = Poly.level h in
  if v >= 0 then
    match List.find_opt (fun (p, _) -> Poly.equal p h) qs.(v) with
    | Some (_, Val) -> ()
    | Some (_, Sgn) ->
        if kind = Val then
          qs.(v) <-
            List.map
              (fun (p, k) -> if Poly.equal p h then (p, Val) else (p, k))
              qs.(v)
    | None -> qs.(v) <- qs.(v) @ [ (h, kind) ]

(* emit (g, kind): every nonconstant irreducible factor of g, at its level.
   [allow_zero]: the zero polynomial is skipped silently (a coefficient that
   vanishes identically carries a trivial Sgn); elsewhere zero would be a
   defect of the construction and is reported. *)
let emit ?(allow_zero = false) ?(what = "requirement") qs g kind =
  if Poly.is_zero g then (if not allow_zero then raise (Zero_requirement what))
  else List.iter (fun h -> add_req qs h kind) (factors g)

(* the coefficients of [g] as a polynomial in the variables above [j], each in
   variables 0 .. j *)
let rec coeffs_above j g =
  if Poly.level g <= j then [ g ]
  else
    let v = Poly.level g in
    List.concat_map (coeffs_above j) (Array.to_list (Poly.coeffs_in v g))

(* Lazard evaluation of [f] (level v) at the prefix s_0 .. s_{v-1}, by
   differentiation: for j = 0 .. v-1, while every coefficient of g as a
   polynomial in the variables above j vanishes at s_0 .. s_j, replace g by
   its derivative in x_j.  Returns the describing polynomial and whether f
   is nullified (some derivative was taken).  Terminates: f is nonzero. *)
let lazard_eval (s : Ran.t array) v f =
  let g = (* global-ok: local to one call *) ref f and nullified = ref false in
  for j = 0 to v - 1 do
    let rec loop () =
      if List.for_all (fun c -> Ran.sign_at s c = 0) (coeffs_above j !g) then (
        g := Poly.deriv j !g;
        nullified := true;
        loop ())
    in
    loop ()
  done;
  (!g, !nullified)

type info = {
  p : Poly.t;
  kind : kind;
  hat : Poly.t;
  nullified : bool;
  roots : Ran.t list; (* distinct real roots of hat over the prefix *)
}

let info s v (p, kind) =
  let hat, nullified = lazard_eval s v p in
  let roots =
    try Ran.lift (Array.sub s 0 v) hat
    with Ran.Nullified ->
      failwith "LazardCell: describing polynomial vanishes over the prefix"
  in
  { p; kind; hat; nullified; roots }

let index_of r roots =
  let rec go i = function
    | [] -> raise Not_found
    | x :: rest -> if Ran.equal x r then i else go (i + 1) rest
  in
  go 1 roots

(* degree of q at the prefix: the largest k whose coefficient of x_v^k does
   not vanish at the sample *)
let degree_at s v q =
  let cs = Poly.coeffs_in v q in
  let d = (* global-ok: local to one call *) ref (-1) in
  Array.iteri (fun k c -> if Ran.sign_at s c <> 0 then d := k) cs;
  !d

let rec nth_deriv v k q =
  if k = 0 then q else nth_deriv v (k - 1) (Poly.deriv v q)

(* [cell ~describe ~conservative ps s]: the construction above; [ps] are
   irreducible polynomials (canonical form) of level < n = |s|.  Returns one
   [level_out] per level, index = level.  Raises [Ran.Degenerate] when a
   lifting step of the algebraic-number layer cannot decide (the answer is
   then unknown, never wrong), [Zero_requirement] on a defect. *)
let cell ?(describe = true) ?(conservative = true) (ps : Poly.t list)
    (s : Ran.t array) =
  Stats.single_cell ();
  let n = Array.length s in
  let qs : reqs = Array.make n [] in
  List.iter (fun p -> List.iter (fun h -> add_req qs h Sgn) (factors p)) ps;
  let out = Array.make n { interval = Sector (None, None); descr = [] } in
  for v = n - 1 downto 0 do
    let xv = Poly.var v in
    let lc p = Poly.lcoeff_in v p in
    let tc p = (Poly.coeffs_in v p).(0) in
    let is_var p = Poly.equal p xv in
    let is_d1 (i : info) =
      is_var i.p || ((not conservative) && Ran.sign_at s (lc i.p) <> 0)
    in
    let rule_d2 p =
      emit ~what:"lc" qs (lc p) Val;
      emit ~what:"tc" qs (tc p) Val;
      emit ~what:"disc" qs (Poly.discriminant v p) Val
    in
    let rule_d (i : info) =
      if is_var i.p then ()
      else if is_d1 i then (
        emit ~what:"lc" qs (lc i.p) Sgn;
        emit ~what:"disc" qs (Poly.discriminant v i.p) Val)
      else rule_d2 i.p
    in
    let rule_pair (a : info) (b : info) =
      emit ~what:"res" qs (Poly.resultant v a.p b.p) Val;
      if not (is_d1 a && is_d1 b) then
        List.iter
          (fun (i : info) ->
            if not (is_var i.p) then (
              emit ~what:"lc" qs (lc i.p) Val;
              emit ~what:"tc" qs (tc i.p) Val))
          [ a; b ]
    in
    let rule_ec (b : info) (p : info) =
      emit ~what:"res" qs (Poly.resultant v b.p p.p) Val
    in
    (* step 1: discharge *)
    let entries = List.sort (fun (a, _) (b, _) -> order_cmp a b) qs.(v) in
    let active = ref [] in
    List.iter
      (fun (p, kind) ->
        let i = info s v (p, kind) in
        if kind = Sgn && i.nullified then rule_d2 p
        else active := !active @ [ i ])
      entries;
    let sv = s.(v) in
    let choose () =
      let vanishing =
        List.filter (fun i -> List.exists (Ran.equal sv) i.roots) !active
      in
      match vanishing with
      | _ :: _ ->
          let cmp (a : info) (b : info) =
            let c = Bool.compare a.nullified b.nullified in
            if c <> 0 then c
            else
              let c = Int.compare (Poly.degree v a.p) (Poly.degree v b.p) in
              if c <> 0 then c else order_cmp a.p b.p
          in
          let b = List.hd (List.sort cmp vanishing) in
          `Section b
      | [] ->
          let best pick better =
            List.fold_left
              (fun acc (i : info) ->
                List.fold_left
                  (fun acc r ->
                    if not (pick r) then acc
                    else
                      match acc with
                      | None -> Some (r, i)
                      | Some (r', i') ->
                          let c = better r r' in
                          if c > 0 || (c = 0 && order_cmp i.p i'.p < 0) then
                            Some (r, i)
                          else Some (r', i'))
                  acc i.roots)
              None !active
          in
          let lo =
            best (fun r -> Ran.compare r sv < 0) (fun a b -> Ran.compare a b)
          in
          let hi =
            best (fun r -> Ran.compare r sv > 0) (fun a b -> Ran.compare b a)
          in
          `Sector (lo, hi)
    in
    let boundary = function
      | `Section b -> [ b ]
      | `Sector (lo, hi) -> (
          let l = Option.map snd lo and u = Option.map snd hi in
          match (l, u) with
          | Some l, Some u when Poly.equal l.p u.p -> [ l ]
          | _ -> List.filter_map Fun.id [ l; u ])
    in
    (* steps 2-4 *)
    let rec settle () =
      let ch = choose () in
      if not describe then ch
      else
        let added = ref false in
        List.iter
          (fun (c : info) ->
            let q = c.hat in
            let delta = degree_at s v q in
            let cs = Poly.coeffs_in v q in
            for k = max delta 0 to Array.length cs - 1 do
              emit ~allow_zero:true qs cs.(k) Sgn
            done;
            for k = 1 to delta do
              List.iter
                (fun h ->
                  if Poly.level h = v then (
                    if
                      not
                        (List.exists
                           (fun (i : info) -> Poly.equal i.p h)
                           !active)
                    then (
                      let i = info s v (h, Sgn) in
                      if i.nullified then
                        failwith "LazardCell: added derivative factor nullified";
                      active := !active @ [ i ];
                      added := true))
                  else add_req qs h Sgn)
                (factors (nth_deriv v k q))
            done)
          (boundary ch);
        if !added then settle () else ch
    in
    let ch = settle () in
    (* step 5 *)
    let others b =
      List.filter (fun (i : info) -> not (Poly.equal i.p b.p)) !active
    in
    (match ch with
    | `Section b when not b.nullified ->
        rule_d b;
        List.iter
          (fun (p : info) ->
            if p.kind = Sgn || Ran.sign_at s p.p <> 0 then rule_ec b p
            else (
              rule_d p;
              rule_pair p b))
          (others b)
    | `Section b ->
        rule_d2 b.p;
        List.iter
          (fun (p : info) ->
            rule_d p;
            if p.roots <> [] then rule_pair p b)
          (others b)
    | `Sector (lo, hi) -> (
        List.iter rule_d !active;
        let l = Option.map snd lo and u = Option.map snd hi in
        List.iter
          (fun (p : info) ->
            (match (l, lo) with
            | Some l, Some (lam, _) when not (Poly.equal p.p l.p) ->
                if List.exists (fun r -> Ran.compare r lam <= 0) p.roots then
                  rule_pair p l
            | _ -> ());
            match (u, hi) with
            | Some u, Some (mu, _) when not (Poly.equal p.p u.p) ->
                if List.exists (fun r -> Ran.compare r mu >= 0) p.roots then
                  rule_pair p u
            | _ -> ())
          !active;
        match (l, u) with
        | Some l, Some u when not (Poly.equal l.p u.p) -> rule_pair l u
        | _ -> ()));
    let interval, bnds =
      match ch with
      | `Section b ->
          (Section { poly = b.hat; index = index_of sv b.roots }, [ b ])
      | `Sector (lo, hi) ->
          let mk =
            Option.map (fun (r, (i : info)) ->
                { poly = i.hat; index = index_of r i.roots })
          in
          (Sector (mk lo, mk hi), boundary ch)
    in
    let descr =
      if not describe then []
      else
        List.concat_map
          (fun (c : info) ->
            let q = c.hat in
            let delta = degree_at s v q in
            List.filter_map
              (fun k ->
                let g = nth_deriv v k q in
                if Poly.is_const g then None else Some (g, Ran.sign_at s g))
              (List.init (max delta 0 + 1) Fun.id))
          bnds
    in
    out.(v) <- { interval; descr }
  done;
  out

(* the sign conditions of levels 0 .. k-1 as a formula *)
let description out k =
  let atoms = (* global-ok: local to one call *) ref [] in
  for v = 0 to k - 1 do
    List.iter
      (fun (g, sg) ->
        atoms := Formula.atom g (Formula.rel_of_sign sg) :: !atoms)
      out.(v).descr
  done;
  Formula.and_ (List.rev !atoms)

(* [mbp ~nkeep phi m]: as [SingleCell.mbp] -- over the kept variables
   0 .. nkeep-1, [m] a model of [phi] giving every variable below n =
   |m| -- by the cell of the implicant's irreducible factors around [m], in
   conservative mode with the describing step, read on the kept levels:
   (1) m satisfies the result, (2) the result implies (exists nkeep .. n-1.
   phi), since every implicant polynomial has constant sign on the cell and
   the cell is cylindrical with nonempty fibres, (3) finite image: the
   result is a conjunction of sign conditions over a finite set fixed by the
   implicant, of which there are finitely many, (4) deterministic. *)
let mbp ?(conservative = true) ~nkeep (phi : Formula.t) (m : Ran.t array) =
  let n = Array.length m in
  if nkeep < 0 || nkeep > n then invalid_arg "LazardCell.mbp: nkeep";
  let imp = SingleCell.implicant phi m in
  if nkeep = 0 then Formula.True
  else
    let out = cell ~describe:true ~conservative (List.map fst imp) m in
    description out nkeep

(* [cover ~nvars ~nkeep phi]: as [SingleCell.cover] with this [mbp]; also
   returns the number of rounds' disjuncts. *)
let cover ~nvars ~nkeep (phi : Formula.t) =
  let disjuncts = (* global-ok: local to one call *) ref [] in
  let current () = Formula.or_ (List.rev !disjuncts) in
  let rec round n =
    if n > 100_000 then failwith "LazardCell.cover: no fixpoint";
    let cov = current () in
    let target = Formula.and_ [ phi; Formula.not_ cov ] in
    let _, cells = Decomp.of_formula nvars target in
    match cells with
    | [] -> ()
    | _ ->
        List.iter
          (fun (c : Decomp.cell) ->
            if not (Formula.eval_at c.sample (current ())) then
              disjuncts := mbp ~nkeep phi c.sample :: !disjuncts)
          cells;
        round (n + 1)
  in
  round 0;
  current ()
