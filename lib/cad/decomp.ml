(* Full cylindrical algebraic decomposition (Collins 1975) of R^n, variables
   0 < 1 < ... < n-1 in the order of [Poly], adapted to a set of
   polynomials, with real algebraic sample points and, for every cell, a
   quantifier-free formula of sign conditions that defines the cell exactly.

   Projection: Collins' operator with Hong's improvement (Hong, "An
   improvement of the projection operator in cylindrical algebraic
   decomposition", ISSAC 1990), which is valid for every input -- no
   well-orientedness condition -- because it takes the leading coefficients
   and subresultants of all reducta.

   The polynomial set at each level is a *derivative-closed coprime basis*:
   pairwise coprime, square-free, primitive polynomials of that level such
   that the derivative in the level's variable of each member is, up to
   factors of lower level, a product of members.  Exactness of the cell
   formulas rests on this closure (Thom's lemma, as used for single cells by
   Jovanovic and Dutertre, CAV 2021, and for whole CADs by Collins' augmented
   projection): over a base cell, the points of a fibre where every basis
   member has a given sign vector coincide with the set where every member
   and all its derivatives have the signs they have there, which is an
   interval or a point by Thom's lemma; so the sign vector of the basis at a
   cell's sample, conjoined over all levels, defines that cell and nothing
   else.  [test/cad_cells.ml] checks this on random inputs rather than
   relying on the argument alone. *)

exception Degenerate_lift

(* ---------- the basis ---------- *)

let main_var_deg p =
  match p with Poly.C _ -> 0 | Poly.P (v, _) -> Poly.degree v p

(* [insert_sorted l p]: [p] added to the sorted duplicate-free list [l]. *)
let rec insert_sorted l p =
  match l with
  | [] -> [ p ]
  | q :: rest ->
      let c = Poly.compare p q in
      if c = 0 then l else if c < 0 then p :: l else q :: insert_sorted rest p

(* The level sets, mutable during construction: [sets.(v)] is the basis at
   level [v] built so far, sorted by [Poly.compare]. *)
type builder = { sets : Poly.t list array }

(* [add b p]: make the basis account for [p]: its content in its main
   variable is added recursively at lower levels, and its square-free
   primitive part is merged into the coprime basis of its level by gcd
   splitting.  Guarantees: afterwards [p] is, up to a nonzero rational and
   factors recorded at lower levels, a product of powers of members of
   [b.sets.(level p)]; the members stay pairwise coprime, square-free,
   primitive and normalised.  Constants are ignored. *)
let rec add b p =
  match p with
  | Poly.C _ -> ()
  | Poly.P (v, _) ->
      let c = Poly.content v p in
      add b c;
      let pp = Poly.sqfree (Poly.primpart v p) in
      if Poly.level pp = v then b.sets.(v) <- merge b v b.sets.(v) pp
      else add b pp

(* [merge b v set p]: [set] (a coprime basis at level [v]) extended by the
   square-free primitive level-[v] polynomial [p]; quotients that fall to a
   lower level are passed to [add]. *)
and merge b v set p =
  let rec find = function
    | [] -> None
    | q :: rest ->
        let g = Poly.gcd p q in
        if Poly.level g = v then Some (q, g) else find rest
  in
  match find set with
  | None -> insert_sorted set p
  | Some (q, g) ->
      let set = List.filter (fun r -> not (Poly.equal r q)) set in
      let set = merge b v set (Poly.normalize g) in
      let put set r =
        let r = Poly.normalize r in
        if Poly.level r = v then merge b v set r
        else (
          add b r;
          set)
      in
      let set = put set (Poly.div_exact q g) in
      put set (Poly.div_exact p g)

(* [close b v]: add the derivatives in [v] of the members of level [v] until
   the basis at [v] is derivative-closed in the sense of the header.
   Terminates: every pass that changes the set adds a factor of a derivative,
   and derivatives lower the degree in [v]. *)
let close b v =
  (* a worklist: the derivative of a member already processed was added
     when it was processed, and adding it again changes nothing, so each
     pass handles only the members that are new since the previous one (on
     a level-0 basis of 300 univariate members this took the closure from
     133 s to 6 s) *)
  let done_ = (* global-ok: local to one call *) ref [] in
  let rec loop n =
    if n > 10_000 then failwith "Decomp.close: no fixpoint";
    let fresh =
      List.filter (fun p -> not (List.exists (Poly.equal p) !done_)) b.sets.(v)
    in
    if fresh <> [] then (
      List.iter
        (fun p ->
          Stats.pause_point ();
          done_ := p :: !done_;
          add b (Poly.deriv v p))
        fresh;
      loop (n + 1))
  in
  loop 0

(* The nonzero reducta of [p] in [v] that can be the effective polynomial
   somewhere, from [p] itself down (each the previous one without its leading
   term, skipping zero coefficients): down to and including the first whose
   leading coefficient is a nonzero constant, or else down to and including
   the constant term.  The constant term matters when reached: where every
   higher coefficient vanishes on a cell, [p] there equals its constant term,
   whose sign must be invariant too, so its leading coefficient (the constant
   term itself) belongs to the projection.  A reductum whose leading
   coefficient is a nonzero constant never degenerates, so no lower reductum
   is ever the effective one and the list stops there (the usual truncation
   of the reducta set of Collins' and Hong's operators). *)
let reducta v p =
  let cs = Poly.coeffs_in v p in
  let acc = (* global-ok: local to one call *) ref [] and stop = ref false in
  for k = Array.length cs - 1 downto 0 do
    if (not !stop) && not (Poly.is_zero cs.(k)) then (
      acc := Poly.of_coeffs_in v (Array.sub cs 0 (k + 1)) :: !acc;
      if Poly.is_const cs.(k) then stop := true)
  done;
  List.rev !acc

(* [project b v]: add Hong's projection of the level-[v] basis to the lower
   levels: for every member F and reductum F* of F (the constant term
   included), the leading coefficient of F* and the principal subresultant
   coefficients of F* and dF*/dv; for every pair F < G (in basis order) and
   reductum F* of F, those of F* and G (none when F* is constant in [v]). *)
let project b v =
  let set = b.sets.(v) in
  List.iter
    (fun f ->
      List.iter
        (fun fs ->
          Stats.pause_point ();
          add b (Poly.lcoeff_in v fs);
          Array.iter (add b) (Poly.psc v fs (Poly.deriv v fs)))
        (reducta v f))
    set;
  let rec pairs = function
    | [] -> ()
    | f :: rest ->
        List.iter
          (fun g ->
            List.iter
              (fun fs ->
                Stats.pause_point ();
                Array.iter (add b) (Poly.psc v fs g))
              (reducta v f))
          rest;
        pairs rest
  in
  pairs set

(* [basis nvars ps]: the derivative-closed coprime basis of every level,
   closed under projection: [result.(v)] are the level-[v] members, sorted.
   Every polynomial of [ps] must have level < [nvars]. *)
let tracing = Sys.getenv_opt "DECOMP_TRACE" <> None

let trace_sets b what t0 =
  if tracing then
    Printf.eprintf "    Decomp %s %.2fs: %s\n%!" what
      (Sys.time () -. t0)
      (String.concat " | "
         (Array.to_list
            (Array.mapi
               (fun v l ->
                 Printf.sprintf "L%d n=%d maxdeg=%d" v (List.length l)
                   (List.fold_left (fun m p -> max m (Poly.degree v p)) 0 l))
               b.sets)))

let basis nvars ps =
  let b = { sets = Array.make nvars [] } in
  let t0 = Sys.time () in
  List.iter
    (fun p ->
      if Poly.level p >= nvars then
        invalid_arg "Decomp.basis: variable out of range";
      add b p)
    ps;
  trace_sets b "input" t0;
  for v = nvars - 1 downto 0 do
    close b v;
    trace_sets b (Printf.sprintf "closed L%d" v) t0;
    if v > 0 then (
      project b v;
      trace_sets b (Printf.sprintf "projected L%d" v) t0)
  done;
  b.sets

(* ---------- cells ---------- *)

(* A cell of level [Array.length sample - 1].  [path.(j)] is its index at
   level [j]: over its base cell, the fibre's roots r_0 < ... < r_{m-1} give
   the cells 0 .. 2m, the sector below r_i at 2i and the section at r_i at
   2i+1.  [sample] is a point of the cell (rational in every sector
   coordinate).  [formula] is the conjunction, over the levels 0 .. level, of
   the sign of every basis member of that level at the sample; it defines
   exactly this cell.  [children] are the cells above it, in index order (the
   empty array at the top level, and below it only for a cell a partial
   decomposition pruned, see [make]). *)
type cell = {
  path : int array;
  sample : Ran.t array;
  formula : Formula.t;
  children : cell array;
}

type t = {
  nvars : int;
  basis : Poly.t list array;
  cells : cell array;  (** the cells of level 0 *)
}

(* [fibre_roots basis v pt]: the distinct real roots, increasing, of the
   level-[v] basis members at the point [pt] of length [v]; a member that
   vanishes identically there contributes none.  Raises [Degenerate_lift]
   when the lifting step cannot decide (never answers wrongly). *)
let fibre_roots basis v pt =
  let rs =
    List.concat_map
      (fun q ->
        match Ran.lift pt q with
        | rs -> rs
        | exception Ran.Nullified -> []
        | exception Ran.Degenerate -> raise Degenerate_lift)
      basis.(v)
  in
  let rs = List.sort Ran.compare rs in
  let rec dedup = function
    | a :: (b :: _ as rest) ->
        if Ran.equal a b then dedup rest else a :: dedup rest
    | l -> l
  in
  dedup rs

(* [fibre_roots_tagged basis v pt]: as [fibre_roots], each root with the
   positions (in [basis.(v)]) of the members that vanish there, and the
   positions of the members that vanish identically on the fibre.  Since
   [Ran.lift] returns every real root of a member over [pt], a member not
   listed at a root and not identically zero is nonzero at every sample of
   the fibre other than its own roots. *)
let fibre_roots_tagged basis v pt =
  let nullified = (* global-ok: local to one call *) ref [] in
  let rs =
    List.concat
      (List.mapi
         (fun j q ->
           match Ran.lift pt q with
           | rs -> List.map (fun r -> (r, j)) rs
           | exception Ran.Nullified ->
               nullified := j :: !nullified;
               []
           | exception Ran.Degenerate -> raise Degenerate_lift)
         basis.(v))
  in
  let rs = List.stable_sort (fun (a, _) (b, _) -> Ran.compare a b) rs in
  let rec group = function
    | (a, j) :: rest -> (
        match group rest with
        | (b, js) :: tl when Ran.equal a b -> (a, j :: js) :: tl
        | tl -> (a, [ j ]) :: tl)
    | [] -> []
  in
  (group rs, !nullified)

(* The sample coordinates of the 2m+1 cells over a fibre with roots [rs]. *)
let fibre_samples rs =
  match rs with
  | [] -> [ Ran.of_q Q.zero ]
  | r0 :: _ ->
      let rec go = function
        | [ r ] -> [ r; Ran.of_q (Ran.above r) ]
        | r :: (s :: _ as rest) -> r :: Ran.of_q (Ran.between r s) :: go rest
        | [] -> []
      in
      Ran.of_q (Ran.below r0) :: go rs

let level_atoms basis v pt =
  List.map
    (fun q -> Formula.atom q (Formula.rel_of_sign (Ran.sign_at pt q)))
    basis.(v)

(* [level_atoms_known basis v pt zeros nullified]: [level_atoms] where the
   members vanishing at [pt] are known -- [zeros] (vanishing at this sample,
   a root of theirs) and [nullified] (vanishing on the whole fibre) -- so
   every other member's sign is taken by [Ran.sign_nonzero], which needs no
   certificate of a zero.  The signs are the same as [level_atoms]'s. *)
let level_atoms_known basis v pt zeros nullified =
  List.mapi
    (fun j q ->
      let s =
        if List.mem j zeros || List.mem j nullified then 0
        else Ran.sign_nonzero pt q
      in
      Formula.atom q (Formula.rel_of_sign s))
    basis.(v)

let rec build ?(on_cell = fun () -> ()) ?(prune = fun ~level:_ ~path:_ _ _ -> false)
    basis nvars v base_path base_pt base_formula =
  let tagged, nullified = fibre_roots_tagged basis v base_pt in
  let samples = fibre_samples (List.map fst tagged) in
  (* the members vanishing at each sample: at the section of the k-th root
     (sample 2k + 1) its tag, at a sector none *)
  let zeros =
    Array.of_list (List.concat_map (fun (_, js) -> [ []; js ]) tagged @ [ [] ])
  in
  Array.of_list
    (List.mapi
       (fun i a ->
         Stats.decomp_cell ();
         on_cell ();
         let pt = Array.append base_pt [| a |] in
         let path = Array.append base_path [| i |] in
         let formula =
           Formula.and_
             (base_formula
             ::
             (if Ran.fast_signs then
                level_atoms_known basis v pt
                  (if i < Array.length zeros then zeros.(i) else [])
                  nullified
              else level_atoms basis v pt))
         in
         let children =
           if v + 1 < nvars && not (prune ~level:v ~path formula pt) then
             build ~on_cell ~prune basis nvars (v + 1) path pt formula
           else [||]
         in
         { path; sample = pt; formula; children })
       samples)

(* [make ?max_cells ?prune nvars ps]: the CAD of R^[nvars] adapted to [ps] (every
   polynomial of [ps] has constant sign on every cell).  With [prune], a
   partial decomposition (Collins and Hong, "Partial cylindrical algebraic
   decomposition for quantifier elimination", J. Symbolic Computation 12(3),
   1991): [prune basis] is asked about every cell below the top level, with
   its level, path, formula and sample, before its children are built, and a cell
   it answers [true] for is kept without children.  The cells without
   children ([leaves]) still partition R^[nvars]: a childless cell of level
   v < nvars - 1 stands for its whole cylinder C x R^(nvars - 1 - v), which
   its formula (signs of members of levels <= v only) defines exactly.  What
   a caller may conclude on such a cylinder is the caller's argument; the
   decomposition guarantees only that every member of level <= v is
   sign-invariant on it.  With [max_cells],
   raises [Too_many_cells] as soon as more cells (of every level) than that
   have been built: every cell is held with its sample and formula until the
   caller drops the decomposition, so a decomposition of millions of cells
   ends a run at its memory cap. *)
exception Too_many_cells

let make ?max_cells ?prune nvars ps =
  if nvars < 1 then invalid_arg "Decomp.make: no variable";
  let on_cell =
    match max_cells with
    | None -> fun () -> ()
    | Some m ->
        let n = (* global-ok: local to one call *) ref 0 in
        fun () ->
          incr n;
          if !n > m then raise Too_many_cells
  in
  let t0 = Sys.time () in
  Stats.decomp ();
  let basis = basis nvars ps in
  if tracing then
    Printf.eprintf "    Decomp basis %.2fs: %s\n%!"
      (Sys.time () -. t0)
      (String.concat " | "
         (Array.to_list
            (Array.mapi
               (fun v l ->
                 Printf.sprintf "L%d n=%d deg=%s" v (List.length l)
                   (String.concat ","
                      (List.map (fun p -> string_of_int (Poly.degree v p)) l)))
               basis)));
  let prune = Option.map (fun f -> f basis) prune in
  { nvars; basis; cells = build ~on_cell ?prune basis nvars 0 [||] [||] Formula.True }

(* The cells of the top level (dimension [nvars]), in lexicographic path
   order. *)
let leaves cad =
  let rec go c =
    if Array.length c.children = 0 then [ c ]
    else List.concat_map go (Array.to_list c.children)
  in
  List.concat_map go (Array.to_list cad.cells)

(* [cell_at cad path]: the cell with that path prefix (length >= 1). *)
let cell_at cad path =
  let c = (* global-ok: local to one call *) ref cad.cells.(path.(0)) in
  for j = 1 to Array.length path - 1 do
    c := !c.children.(path.(j))
  done;
  !c

(* [locate cad x]: the top-level cell containing the rational point [x]
   (length [nvars]), found by lifting at [x] itself, not by the formulas.
   Fails if the number of roots over [x] differs from that over the cell's
   sample (which delineability excludes). *)
let locate cad (x : Q.t array) =
  let rec go v (cells : cell array) =
    let pt = Array.init v (fun i -> Ran.of_q x.(i)) in
    let rs = fibre_roots cad.basis v pt in
    if Array.length cells <> (2 * List.length rs) + 1 then
      failwith "Decomp.locate: root count differs from the cell's base sample";
    let xv = Ran.of_q x.(v) in
    let rec idx i = function
      | [] -> 2 * i
      | r :: rest ->
          let c = Ran.compare xv r in
          if c < 0 then 2 * i
          else if c = 0 then (2 * i) + 1
          else idx (i + 1) rest
    in
    let c = cells.(idx 0 rs) in
    if v + 1 = cad.nvars then c else go (v + 1) c.children
  in
  go 0 cad.cells

(* ---------- formulas ---------- *)

(* [of_formula nvars f]: the CAD adapted to the polynomials of [f] and the
   top-level cells on which [f] holds (decided at the samples, which is
   exact because every atom has constant sign on a cell). *)
let of_formula nvars f =
  let cad = make nvars (Formula.polys f) in
  (cad, List.filter (fun c -> Formula.eval_at c.sample f) (leaves cad))

(* ---------- reading boundaries ---------- *)

(* A boundary of a cell in the variable [m] over a base cell:
   [Root (q, j)] is the [j]-th (from 0, increasing) real root in [m] of the
   basis member [q], as a function of the base point; delineability makes the
   index the same over the whole base cell. *)
type bound = Minus_inf | Plus_inf | Root of Poly.t * int

(* A cell of level [m] seen over its base: a section at [lo] (= [hi]) or the
   open sector between [lo] and [hi]. *)
type slab = { cell : cell; section : bool; lo : bound; hi : bound }

(* [lifted cad m base_pt]: each level-[m] basis member, in basis order,
   with its real roots over [base_pt] ([None] where it is nullified there);
   lazy per member, so a caller that stops at the first member holding a
   root lifts no further. *)
let lifted cad m base_pt =
  List.map
    (fun q ->
      ( q,
        lazy
          (match Ran.lift base_pt q with
          | exception Ran.Nullified -> None
          | exception Ran.Degenerate -> raise Degenerate_lift
          | rs -> Some rs) ))
    cad.basis.(m)

let root_bound_in lifted r =
  let rec go = function
    | [] -> failwith "Decomp.root_bound: not a root of the basis"
    | (q, rs) :: rest -> (
        match Lazy.force rs with
        | None -> go rest
        | Some rs -> (
            let rec index i = function
              | [] -> None
              | s :: tl -> if Ran.equal s r then Some i else index (i + 1) tl
            in
            match index 0 rs with Some j -> Root (q, j) | None -> go rest))
  in
  go lifted

(* [root_bound cad m base_pt r]: a description [Root (q, j)] of the root [r]
   of the fibre over [base_pt] at level [m]: the first basis member (in basis
   order) not nullified there of which [r] is a root, and [r]'s index among
   that member's roots. *)
let root_bound cad m base_pt r = root_bound_in (lifted cad m base_pt) r

(* [slabs cad m base]: the level-[m] cells over [base] (a level-[m-1] cell,
   or [None] when [m = 0]) with their boundaries in the variable [m]. *)
let slabs cad m (base : cell option) =
  let children, base_pt =
    match base with
    | None -> (cad.cells, [||])
    | Some c -> (c.children, c.sample)
  in
  let nroots = (Array.length children - 1) / 2 in
  (* the members are lifted once over the base point and shared by all the
     roots of the fibre (each root's description is the same as
     [root_bound]'s) *)
  let lifted = lifted cad m base_pt in
  let bounds =
    Array.init nroots (fun i ->
        root_bound_in lifted children.((2 * i) + 1).sample.(m))
  in
  Array.to_list
    (Array.mapi
       (fun k cell ->
         let i = k / 2 in
         if k mod 2 = 1 then
           { cell; section = true; lo = bounds.(i); hi = bounds.(i) }
         else
           {
             cell;
             section = false;
             lo = (if i = 0 then Minus_inf else bounds.(i - 1));
             hi = (if i = nroots then Plus_inf else bounds.(i));
           })
       children)

(* [projection cad m leaves]: the projection of the union of the given
   top-level cells onto the variables 0 .. m (the kept prefix followed by the
   value variable [m]; the variables above [m] are eliminated), grouped by
   level-[m-1] base cell: for each base cell under which some given cell
   lies (in path order; [None] when [m = 0]), the level-[m] slabs over it that
   contain the projection of a given cell, in increasing order of [m].  The
   projection of a union of cells of a CAD is a union of cells of the induced
   CAD, so this is exact. *)
let projection cad m (cells : cell list) =
  let prefix c k = Array.sub c.path 0 k in
  let keys =
    List.sort_uniq Stdlib.compare
      (List.map (fun c -> Array.to_list (prefix c (m + 1))) cells)
  in
  (* membership in [keys] by a table: a list search per slab made this
     quadratic in the number of cells, which reached minutes on a
     decomposition of six variables *)
  let key_set = (* global-ok: local to one call *) Hashtbl.create 64 in
  List.iter (fun k -> Hashtbl.replace key_set k ()) keys;
  let bases =
    List.sort_uniq Stdlib.compare
      (List.map (fun k -> List.filteri (fun i _ -> i < m) k) keys)
  in
  List.map
    (fun bkey ->
      let base =
        if m = 0 then None else Some (cell_at cad (Array.of_list bkey))
      in
      let inside s = Hashtbl.mem key_set (Array.to_list s.cell.path) in
      (base, List.filter inside (slabs cad m base)))
    bases

(* The supremum (resp. infimum) of the value variable over a nonempty list of
   slabs of one base cell, as a boundary, and whether it is attained (it is
   iff the extreme slab is a section). *)
let upper_reading = function
  | [] -> invalid_arg "Decomp.upper_reading: empty"
  | l ->
      let s = List.nth l (List.length l - 1) in
      (s.hi, s.section)

let lower_reading = function
  | [] -> invalid_arg "Decomp.lower_reading: empty"
  | s :: _ -> (s.lo, s.section)

let string_of_bound = function
  | Minus_inf -> "-oo"
  | Plus_inf -> "+oo"
  | Root (q, j) -> Printf.sprintf "root_%d(%s)" j (Poly.to_string q)

(* ---------- choosing the coordinates of a plane decomposition ---------- *)

(* [compose env p]: [p] with every variable [v] replaced by [env v], all at
   once. *)
let rec compose env p =
  match p with
  | Poly.C _ -> p
  | Poly.P (v, cs) ->
      let x = env v in
      Array.fold_right
        (fun c acc -> Poly.add (compose env c) (Poly.mul x acc))
        cs Poly.zero

(* An invertible linear change of the coordinates of the plane: [down.(i)] is
   the old coordinate x_i as a linear form in the new ones z, and [up.(i)] the
   new coordinate z_i as a linear form in x, each the other's inverse
   (x = down(up(x)) and z = up(down(z)) identically). *)
type coords = { down : Poly.t array; up : Poly.t array }

(* A cost estimate of [make 2 ps] read off its basis alone: the level-0 cells
   (2r + 1 for r distinct real roots of the level-0 members, which are
   pairwise coprime, so their roots are distinct) times one plus the number
   of level-1 members, each of which is lifted over every one of those
   cells.  On a stochastic Horn reading of 25 polynomials, the four
   orderings it ranks first to last took 11, 14 (an equal estimate), 22 and
   66 s, in that order. *)
let plane_cost ps =
  let b = basis 2 ps in
  let r0 =
    List.fold_left (fun acc p -> acc + List.length (Ran.roots p)) 0 b.(0)
  in
  ((2 * r0) + 1) * (1 + List.length b.(1))

(* [plane_coords ps]: for polynomials in the variables 0 and 1, a change of
   coordinates whose decomposition of [ps] (in the new coordinates) the
   estimate [plane_cost] puts below half of that in the given ones, the
   cheapest such; [None] when there is none, or when some polynomial has a
   variable above 1.  Candidates: the two variables swapped, and for the
   linear form l = x1 + c x0 (c <> 0) that is the homogeneous part of the
   most first-degree polynomials of [ps] (at least two), the four planes
   (x0, l), (l, x0), (x1, l/c), (l/c, x1) in that variable order.
   Why: such a reading's polynomials are often shifts of a few polynomials
   of one linear form (a callee's bound composed with an affine argument);
   in coordinates where that form is a variable, their resultants are
   resultants of polynomials of that one variable, and the fibre over an
   algebraic base point is cut by polynomials with rational coefficients.
   Any decomposition is exact: a caller reads the transformed formula and
   maps its pieces back by [up], so only the cost decides. *)
let plane_coords ps =
  if List.exists (fun p -> Poly.level p > 1) ps then None
  else
    let x0 = Poly.var 0 and x1 = Poly.var 1 in
    let q c = Poly.const c in
    let ( +: ) = Poly.add and ( *: ) = Poly.mul in
    let form p =
      if Poly.degree 1 p <> 1 || Poly.degree 0 p > 1 then None
      else
        match Poly.coeffs_in 1 p with
        | [| b; Poly.C a1 |] -> (
            match Poly.coeffs_in 0 b with
            | [| _; Poly.C a0 |] when not (Q.equal a0 Q.zero) ->
                Some (Q.div a0 a1)
            | _ -> None)
        | _ -> None
    in
    let counts =
      List.fold_left
        (fun acc p ->
          match form p with
          | None -> acc
          | Some c -> (
              match List.assoc_opt c acc with
              | Some n -> (c, n + 1) :: List.remove_assoc c acc
              | None -> acc @ [ (c, 1) ]))
        [] ps
    in
    let best_form =
      List.fold_left
        (fun best (c, n) ->
          match best with Some (_, m) when m >= n -> best | _ -> Some (c, n))
        None counts
    in
    let swap = { down = [| x1; x0 |]; up = [| x1; x0 |] } in
    let sheared =
      match best_form with
      | Some (c, n) when n >= 2 ->
          let ci = Q.inv c in
          let z0 = x0 and z1 = x1 in
          [
            (* z = (x0, x1 + c x0) *)
            {
              down = [| z0; z1 +: (q (Q.neg c) *: z0) |];
              up = [| x0; x1 +: (q c *: x0) |];
            };
            (* z = (x1 + c x0, x0) *)
            {
              down = [| z1; z0 +: (q (Q.neg c) *: z1) |];
              up = [| x1 +: (q c *: x0); x0 |];
            };
            (* z = (x1, x0 + x1 / c) *)
            {
              down = [| z1 +: (q (Q.neg ci) *: z0); z0 |];
              up = [| x1; x0 +: (q ci *: x1) |];
            };
            (* z = (x0 + x1 / c, x1) *)
            {
              down = [| z0 +: (q (Q.neg ci) *: z1); z1 |];
              up = [| x0 +: (q ci *: x1); x1 |];
            };
          ]
      | _ -> []
    in
    let cost_in k = plane_cost (List.map (compose (fun v -> k.down.(v))) ps) in
    let base = plane_cost ps in
    List.fold_left
      (fun best k ->
        let c = cost_in k in
        match best with
        | Some (_, cb) when cb <= c -> best
        | _ -> if 2 * c < base then Some (k, c) else best)
      None (swap :: sheared)
    |> Option.map fst

(* A cost estimate of [make nvars ps] read off its basis alone, as
   [plane_cost]: the level-0 cells times one plus the number of members of
   each higher level (each is lifted over every cell below it). *)
let space_cost nvars ps =
  let b = basis nvars ps in
  let r0 =
    List.fold_left (fun acc p -> acc + List.length (Ran.roots p)) 0 b.(0)
  in
  Array.fold_left
    (fun acc l -> acc * (1 + List.length l))
    ((2 * r0) + 1)
    (Array.sub b 1 (nvars - 1))

(* [pair_coords nvars ps]: for polynomials in the variables 0 .. nvars-1
   (nvars >= 2), a change of the first two coordinates by two linear forms,
   z0 = x1 + c x0 and z1 = x1 + d x0 (c <> d, both nonzero), the other
   variables kept, whose decomposition of [ps] [space_cost] puts below half
   of that in the given coordinates, the cheaper of the two orders; [None]
   when there is none.  The forms are the homogeneous parts shared by the
   most polynomials of degree one in x0 and in x1 that mention no other
   variable (each by at least two).
   Why: a reading's polynomials are often the boundaries of a union of
   parallelograms, two families of parallel lines; in the given coordinates
   every pair of lines of different families meets at a point of its own
   abscissa, so the level-0 basis grows with the product of the families'
   sizes and every cell above is lifted over all of them, while with the
   two forms as variables each line is a coordinate hyperplane.  On a
   reading of 56 polynomials in three variables (two families of 20-odd
   lines and products of one line of each) the level-0 basis went from 1130
   members to 504, and the decomposition from more than 8 GB unfinished
   after 20 min to 1.4 million cells in 173 s.  Exact whatever the choice:
   the caller reads the transformed formula and maps the pieces back.
   With [skip_base] the given coordinates are not costed and the cheaper
   order is taken whenever the two families exist. *)
let pair_coords ?(skip_base = false) ?(skip_cost = false) nvars ps =
  if nvars < 2 then None
  else
    let form p =
      if Poly.level p <> 1 || Poly.degree 1 p <> 1 || Poly.degree 0 p > 1 then
        None
      else
        match Poly.coeffs_in 1 p with
        | [| b; Poly.C a1 |] -> (
            match Poly.coeffs_in 0 b with
            | [| _; Poly.C a0 |] when not (Q.equal a0 Q.zero) ->
                Some (Q.div a0 a1)
            | _ -> None)
        | _ -> None
    in
    let counts =
      List.fold_left
        (fun acc p ->
          match form p with
          | None -> acc
          | Some c -> (
              match List.find_opt (fun (c', _) -> Q.equal c c') acc with
              | Some _ ->
                  List.map
                    (fun (c', m) -> if Q.equal c c' then (c', m + 1) else (c', m))
                    acc
              | None -> acc @ [ (c, 1) ]))
        [] ps
    in
    let ranked =
      List.stable_sort (fun (_, n) (_, m) -> Int.compare m n) counts
      |> List.filter (fun (_, n) -> n >= 2)
    in
    match ranked with
    | (c, _) :: (d, _) :: _ ->
        let x0 = Poly.var 0 and x1 = Poly.var 1 in
        let q c = Poly.const c in
        let ( +: ) = Poly.add and ( *: ) = Poly.mul in
        (* z0 = x1 + c x0, z1 = x1 + d x0; x0 = (z0 - z1) / (c - d),
           x1 = (c z1 - d z0) / (c - d) *)
        let change c d =
          let e = Q.inv (Q.sub c d) in
          let z0 = x0 and z1 = x1 in
          let keep = Array.init (nvars - 2) (fun i -> Poly.var (i + 2)) in
          {
            down =
              Array.append
                [|
                  (q e *: z0) +: (q (Q.neg e) *: z1);
                  (q (Q.mul c e) *: z1) +: (q (Q.neg (Q.mul d e)) *: z0);
                |]
                keep;
            up = Array.append [| x1 +: (q c *: x0); x1 +: (q d *: x0) |] keep;
          }
        in
        (* with [skip_base] the given coordinates are not costed: their
           basis is the expensive one exactly when the change pays (a product
           of one line of each family projects, with every other polynomial,
           to resultants of high degree there and to products of coordinates
           in the forms), so the cheaper order is taken unconditionally *)
        (* with [skip_cost] neither order is costed and the first is taken:
           for a caller that builds no decomposition of the result (a
           covering by models), where the estimate itself -- a projection
           basis of every polynomial -- was the cost (283 s on a covered
           formula of 327 kB) *)
        if skip_cost then Some (change c d)
        else
        let base = if skip_base then max_int else space_cost nvars ps in
        List.fold_left
          (fun best k ->
            let cost =
              space_cost nvars (List.map (compose (fun v -> k.down.(v))) ps)
            in
            match best with
            | Some (_, cb) when cb <= cost -> best
            | _ -> if skip_base || 2 * cost < base then Some (k, cost) else best)
          None
          [ change c d; change d c ]
        |> Option.map fst
    | _ -> None

(* [form_coords nkeep ps]: for polynomials in variables 0 .. n-1, an
   invertible linear change of the variables 0 .. nkeep-1 (every variable
   from nkeep on kept as it is) under which fewer (polynomial, variable)
   incidences remain, or [None] when no step below lowers that count.
   Each step makes one linear form a coordinate: for i < j < nkeep and
   c <> 0 it puts z = x_i + c x_j either in place of x_i (x_i = z - c x_j,
   so x_j leaves every polynomial that depends on x_i and x_j only through
   the form) or in place of x_j (x_j = (z - x_i) / c, so x_i leaves them);
   it takes the step that removes the most incidences net of those it adds
   (a polynomial that mentions the replaced variable but not the other gains
   the other), and repeats while that net is positive.  The candidate forms
   are read off the polynomials' linear parts at the origin (the
   coefficients of x_i and x_j when every other variable is 0), so a form
   that is the argument of a callee's bound -- (16 x0^2 - 16 x0 + 3)(x1 + x2),
   or a cubic in x1 + x2 beside the line x1 + x2 > 0 -- is found from its
   linear neighbours.  Each step lowers the total number of incidences (the
   replaced variable stays in every polynomial that mentioned it, but for
   cancellation, and the other leaves or enters exactly as counted), so the
   loop ends.
   Exact whatever the choice: [down] and [up] are each other's inverse
   (checked on the result) and fix every variable from nkeep on, so a caller
   that keeps a prefix containing 0 .. nkeep-1 may decompose the transformed
   polynomials and map its result back by [up].
   Why: a covering's decomposition projects every polynomial onto the
   variables below it, and a cubic of x0, x1, x2 that is a cubic of x0 and
   x1 + x2 projects, with its neighbours, to resultants of high degree in the
   given coordinates; with x1 + x2 a coordinate it is a plane curve. *)
let form_coords nkeep ps =
  let nv = 1 + List.fold_left (fun m p -> max m (Poly.level p)) (nkeep - 1) ps in
  if nkeep < 2 then None
  else
    let q c = Poly.const c in
    let ( +: ) = Poly.add and ( *: ) = Poly.mul in
    let id () = Array.init nv Poly.var in
    let mentions v p = Poly.degree v p > 0 in
    (* the coefficient of x_v in p's restriction to the x_v axis *)
    let lin p v =
      let a =
        Poly.coeffs_in v (compose (fun w -> if w = v then Poly.var v else Poly.zero) p)
      in
      if Array.length a < 2 then None
      else match a.(1) with Poly.C c when not (Q.equal c Q.zero) -> Some c | _ -> None
    in
    (* z = x_i + c x_j placed at [i], or at [j] when [at_j] *)
    let step i j c at_j =
      let k = { down = id (); up = id () } in
      let xi = Poly.var i and xj = Poly.var j in
      (if not at_j then (
         k.down.(i) <- xi +: (q (Q.neg c) *: xj);
         k.up.(i) <- xi +: (q c *: xj))
       else
         let ci = Q.inv c in
         k.down.(j) <- (q ci *: xj) +: (q (Q.neg ci) *: xi);
         k.up.(j) <- xi +: (q c *: xj));
      k
    in
    (* the incidences a step removes net of those it adds: [gone] is the
       variable a polynomial may lose, [repl] the replaced one *)
    let net ps i j at_j k =
      let gone, repl = if at_j then (i, j) else (j, i) in
      List.fold_left
        (fun acc p ->
          let p' = compose (fun v -> k.down.(v)) p in
          let before = mentions gone p and after = mentions gone p' in
          if before && not after then acc + 1
          else if (not before) && after && mentions repl p then acc - 1
          else acc)
        0 ps
    in
    let best_step ps =
      let cands = (* global-ok: local to one call *) ref [] in
      List.iter
        (fun p ->
          for i = 0 to nkeep - 2 do
            for j = i + 1 to nkeep - 1 do
              if mentions i p && mentions j p then
                match (lin p i, lin p j) with
                | Some a, Some b ->
                    let c = Q.div b a in
                    if not (List.exists (fun (i', j', c') -> i = i' && j = j' && Q.equal c c') !cands)
                    then cands := (i, j, c) :: !cands
                | _ -> ()
            done
          done)
        ps;
      List.fold_left
        (fun best (i, j, c) ->
          List.fold_left
            (fun best at_j ->
              let k = step i j c at_j in
              let n = net ps i j at_j k in
              match best with
              | Some (_, m) when m >= n -> best
              | _ -> if n > 0 then Some (k, n) else best)
            best [ false; true ])
        None (List.rev !cands)
      |> Option.map fst
    in
    let rec loop ps acc rounds =
      if rounds > nkeep * nkeep then acc
      else
        match best_step ps with
        | None -> acc
        | Some k ->
            let ps' = List.map (compose (fun v -> k.down.(v))) ps in
            let acc' =
              match acc with
              | None -> k
              | Some a ->
                  (* x = a.down (k.down z) and z = k.up (a.up x) *)
                  {
                    down = Array.map (compose (fun v -> k.down.(v))) a.down;
                    up = Array.map (compose (fun v -> a.up.(v))) k.up;
                  }
            in
            loop ps' (Some acc') (rounds + 1)
    in
    match loop ps None 0 with
    | None -> None
    | Some k ->
        Array.iteri
          (fun v d ->
            if not (Poly.equal (compose (fun w -> k.up.(w)) d) (Poly.var v)) then
              failwith "Decomp.form_coords: the change is not inverted by its inverse")
          k.down;
        Some k
