(* Exact stochastic SMT by cylindrical algebraic decomposition: the bottom-up
   quantifier elimination of Lin, Su, Jiang and Unno, "Exact Symbolic
   Reasoning for Nonlinear Stochastic SMT via Cylindrical Algebraic
   Decomposition" (SAT 2026, Algorithm 1), on CoAR's own exact CAD library.

   The value of a closed prenex formula Q_0 x_0 ... Q_{n-1} x_{n-1}. phi is
   defined innermost first: 1 or 0 at the matrix, the supremum over an
   existential variable, the infimum over a universal one and the
   expectation over a random one.  A *probability expression* over
   x_0 .. x_{k-1} is a list of branches (guard, piece) with pairwise disjoint
   guards (quantifier-free formulas) and pieces (root terms); a point
   satisfying no guard has value 0.  Eliminating x_{k-1}:
   - random, density pi on [lo, hi]: a CAD of x_0 .. x_{k-1} adapted to the
     guards and the support bounds; over every base cell, the sum over the
     sectors inside the support of the integral, between the sector's
     boundary roots, of the piece of the branch holding there times pi.
     Sections have measure zero.  Exact; refused when a piece is not
     polynomial in x_{k-1} (the integral could leave the semialgebraic
     functions);
   - existential / universal: per branch, a CAD of x_0 .. x_{k-2}, theta,
     x_{k-1} (theta the value variable, placed before the eliminated
     variable) adapted to guard /\ theta = piece; projecting its satisfying
     cells onto (x_0 .. x_{k-2}, theta) gives, over every base cell, the set
     of values the piece takes on the branch's part of the fibre, whose upper
     (lower) boundary is the supremum (infimum).  The branch results are then
     merged by max (min) over a CAD of x_0 .. x_{k-2} adapted to their guards
     and to the differences of their pieces.  For a universal variable a base
     cell over which some value of x_{k-1} satisfies no guard has value 0
     (the paper's uncovered region).
   Guards are written over a few basis members chosen to separate the cells
   of different pieces, not as full cell formulas ([guards_of_cells]).
   The final expression is a constant, compared exactly with the threshold.

   Supported input: real variables only; a matrix of polynomial (in)equalities
   with rational coefficients, division by nonzero constants only; random
   variables drawn from [Uniform lo hi] whose bounds are polynomials in the
   variables bound before (density 1 / (hi - lo)).  Anything else -- integer
   or Boolean variables, a Gaussian, a non-polynomial term, a support whose
   bounds are not provably ordered where it matters, a root of degree > 1
   reaching a supremum or an infimum -- raises [Declined] with the reason,
   never a guess.  The library raises no exception it catches here except
   the named ones, so a timeout passes through. *)

module L = Ast.LogicOld
module P = Cad.Poly
module F = Cad.Formula
module D = Cad.Decomp
module R = Cad.RootTerm

exception Declined of string

(* A route of the strategic elimination that does not apply to a branch;
   the other route is taken. *)
exception Cp_decline of string

let decline fmt = Printf.ksprintf (fun s -> raise (Declined s)) fmt

type quant = Exists | Forall | Random of P.t * P.t  (** support [lo, hi] *)

(* The problem as the engine reads it: x_i is bound by [quants.(i)], every
   support bound of [quants.(i)] mentions variables < i only, and [matrix]
   mentions variables < Array.length quants only. *)
type problem = { quants : quant array; matrix : F.t }

(* ---------- conversion from LogicOld ---------- *)

let rational_of_ground t =
  if not (Core.Set.is_empty (L.Term.tvs_of t)) then None
  else
    match Ast.Evaluator.eval_term t with
    | Ast.Value.Real q -> Some q
    | Ast.Value.Int z -> Some (Q.of_bigint z)
    | _ -> None
    | exception exn when not (Common.Timer.is_async exn) -> None

(* [poly_of_term env t]: [t] as a polynomial, [env] mapping each variable in
   scope to its index.  Raises [Declined] on anything that is not a
   polynomial over Q in real variables. *)
let rec poly_of_term env t =
  match rational_of_ground t with
  | Some q -> P.const q
  | None -> (
      match t with
      | L.Term.Var (x, sort, _) -> (
          (match sort with
          | L.T_real.SReal -> ()
          | _ -> decline "variable %s is not real" (Ast.Ident.name_of_tvar x));
          match List.assoc_opt x env with
          | Some i -> P.var i
          | None -> decline "free variable %s" (Ast.Ident.name_of_tvar x))
      | L.Term.FunApp (L.T_real.RNeg, [ a ], _) -> P.neg (poly_of_term env a)
      | L.Term.FunApp (L.T_real.RAdd, [ a; b ], _) ->
          P.add (poly_of_term env a) (poly_of_term env b)
      | L.Term.FunApp (L.T_real.RSub, [ a; b ], _) ->
          P.sub (poly_of_term env a) (poly_of_term env b)
      | L.Term.FunApp (L.T_real.RMul, [ a; b ], _) ->
          P.mul (poly_of_term env a) (poly_of_term env b)
      | L.Term.FunApp (L.T_real.RDiv, [ a; b ], _) -> (
          match rational_of_ground b with
          | Some q when not (Q.equal q Q.zero) ->
              P.scale (Q.inv q) (poly_of_term env a)
          | _ -> decline "division by a non-constant or zero term")
      | L.Term.FunApp (L.T_real.RPower, [ a; b ], _) -> (
          match rational_of_ground b with
          | Some q
            when Z.equal (Q.den q) Z.one
                 && Q.sign q >= 0
                 && Z.fits_int (Q.num q) ->
              P.pow (poly_of_term env a) (Z.to_int (Q.num q))
          | _ -> decline "a power with a non-natural exponent")
      | _ -> decline "non-polynomial term %s" (L.Term.str_of t))

let rec formula_of env phi =
  match phi with
  | L.Formula.Atom (L.Atom.True _, _) -> F.True
  | L.Formula.Atom (L.Atom.False _, _) -> F.False
  | L.Formula.Atom (L.Atom.App (L.Predicate.Psym sym, [ a; b ], _), _) ->
      let rel =
        match sym with
        | L.T_bool.Eq -> F.Eq
        | L.T_bool.Neq -> F.Ne
        | L.T_real.RLeq -> F.Le
        | L.T_real.RGeq -> F.Ge
        | L.T_real.RLt -> F.Lt
        | L.T_real.RGt -> F.Gt
        | _ -> decline "unsupported atom %s" (L.Formula.str_of phi)
      in
      (match L.Term.sort_of a with
      | L.T_real.SReal -> ()
      | _ -> decline "a comparison of non-real terms: %s" (L.Formula.str_of phi));
      F.atom (P.sub (poly_of_term env a) (poly_of_term env b)) rel
  | L.Formula.UnaryOp (L.Formula.Not, p, _) -> F.not_ (formula_of env p)
  | L.Formula.BinaryOp (op, p, q, _) -> (
      let p = formula_of env p and q = formula_of env q in
      match op with
      | L.Formula.And -> F.and_ [ p; q ]
      | L.Formula.Or -> F.or_ [ p; q ]
      | L.Formula.Imply -> F.imply p q
      | L.Formula.Iff -> F.and_ [ F.imply p q; F.imply q p ]
      | L.Formula.Xor ->
          F.or_ [ F.and_ [ p; F.not_ q ]; F.and_ [ F.not_ p; q ] ])
  | _ -> decline "unsupported formula %s" (L.Formula.str_of phi)

(* [convert quantifiers matrix]: the engine's problem from MuCyc's prenex
   split (blocks in prefix order, the matrix quantifier-free). *)
let convert quantifiers matrix =
  let env = (* global-ok: local to one call *) ref [] and quants = ref [] in
  List.iter
    (fun (binder, senv) ->
      List.iter
        (fun (x, sort) ->
          (match sort with
          | L.T_real.SReal -> ()
          | _ ->
              decline
                "variable %s is not real (the CAD engine reads reals only)"
                (Ast.Ident.name_of_tvar x));
          let q =
            match binder with
            | L.Formula.Exists -> Exists
            | L.Formula.Forall -> Forall
            | L.Formula.Random (L.Rand.Uniform (lo, hi)) ->
                Random (poly_of_term !env lo, poly_of_term !env hi)
            | L.Formula.Random _ ->
                decline "a distribution other than a real uniform one"
          in
          env := (x, List.length !env) :: !env;
          quants := q :: !quants)
        senv)
    quantifiers;
  if !quants = [] then decline "no quantified variable";
  { quants = Array.of_list (List.rev !quants); matrix = formula_of !env matrix }

(* ---------- probability expressions ---------- *)

type branch = { guard : F.t; piece : R.t }

(* The piece with common factors of numerator and denominator cancelled and
   the denominator's rational leading coefficient made 1: the same function
   wherever the denominator does not vanish. *)
let normalize (t : R.t) =
  if P.is_zero t.num then { t with num = P.zero; den = P.one }
  else
    let g = P.gcd t.num t.den in
    let num = P.div_exact t.num g and den = P.div_exact t.den g in
    let c = Q.inv (P.lc_rat den) in
    { t with num = P.scale c num; den = P.scale c den }

let same_piece (a : R.t) (b : R.t) =
  Array.length a.atoms = Array.length b.atoms
  && Array.for_all2 R.atom_equal a.atoms b.atoms
  && P.equal a.num b.num && P.equal a.den b.den

(* Drop zero pieces (absent and zero agree: an uncovered point has value 0)
   and join the guards of syntactically equal pieces. *)
let group branches =
  let rec go acc = function
    | [] -> List.rev acc
    | b :: rest ->
        let b = { b with piece = normalize b.piece } in
        if P.is_zero b.piece.num then go acc rest
        else
          let same, others =
            List.partition
              (fun c -> same_piece (normalize c.piece) b.piece)
              rest
          in
          go
            ({
               b with
               guard = F.or_ (b.guard :: List.map (fun c -> c.guard) same);
             }
            :: acc)
            others
  in
  go [] branches

let rec map_formula f = function
  | F.Atom (p, r) -> F.atom (f p) r
  | F.And l -> F.and_ (List.map (map_formula f) l)
  | F.Or l -> F.or_ (List.map (map_formula f) l)
  | F.Not p -> F.not_ (map_formula f p)
  | (F.True | F.False) as c -> c

(* The cells of level [m] of a CAD, in path order. *)
let cells_at (cad : D.t) m =
  let rec go (c : D.cell) =
    if Array.length c.path = m + 1 then [ c ]
    else List.concat_map go (Array.to_list c.children)
  in
  List.concat_map go (Array.to_list cad.cells)

let base_point = function None -> [||] | Some (c : D.cell) -> c.sample

let find_branch branches pt =
  List.find_opt (fun b -> F.eval_at pt b.guard) branches

(* ---------- guards over few polynomials ---------- *)

(* The (polynomial, sign) atoms of a cell formula of [Decomp], which is a
   nested conjunction of exact sign conditions, one per basis member of each
   level up to the cell's, in basis order. *)
let rec cell_signs acc = function
  | F.Atom (p, F.Lt) -> (p, -1) :: acc
  | F.Atom (p, F.Eq) -> (p, 0) :: acc
  | F.Atom (p, F.Gt) -> (p, 1) :: acc
  | F.And l -> List.fold_left cell_signs acc l
  | F.True -> acc
  | f -> failwith ("SsmtCad.cell_signs: not a cell formula: " ^ F.to_string f)

(* [guards_of_cells ~inputs labelled]: the branches of an expression given
   cell by cell.  [labelled] lists every base cell of one level of a CAD
   (all of them, in any order) with its piece, [None] or a zero piece
   meaning value 0.  The guard of a piece is a disjunction, over the cells
   carrying it, of sign conditions on a subset S of the basis members of
   those levels, chosen so that cells with different pieces (zero included)
   have different sign vectors on S: then a guard holds exactly on the cells
   of its piece, because every basis member has a constant sign on every
   cell.  S is found greedily, dropping first the members that divide no
   polynomial of [inputs] (those the projection and the derivative closure
   added), then the others, highest degree first; each conjunction is then
   shortened the same way against the cells of other pieces.  Why: a cell
   formula names every basis member, so a guard written with cell formulas
   hands the next decomposition the whole projection closure of this one,
   and the closure of a closure grows until the next step no longer
   finishes. *)
let guards_of_cells ~inputs (labelled : (D.cell * R.t option) list) =
  match labelled with
  | [] -> []
  | (c0, _) :: _ ->
      let polys = Array.of_list (List.rev_map fst (cell_signs [] c0.formula)) in
      let npos = Array.length polys in
      let key_of = function
        | None -> "0"
        | Some t ->
            let t = normalize t in
            if P.is_zero t.num then "0" else R.to_string t
      in
      let rows =
        List.map
          (fun ((c : D.cell), piece) ->
            let signs =
              Array.of_list (List.rev_map snd (cell_signs [] c.formula))
            in
            if Array.length signs <> npos then
              failwith "SsmtCad.guards_of_cells: cells of different levels";
            (signs, key_of piece, piece))
          labelled
      in
      let rows = Array.of_list rows in
      let separates mask =
        let tbl = Hashtbl.create 64 in
        Array.for_all
          (fun (signs, key, _) ->
            let k =
              String.concat ""
                (List.filter_map
                   (fun i ->
                     if mask.(i) then Some (string_of_int (signs.(i) + 1))
                     else None)
                   (List.init npos Fun.id))
            in
            match Hashtbl.find_opt tbl k with
            | None ->
                Hashtbl.add tbl k key;
                true
            | Some key' -> String.equal key key')
          rows
      in
      let is_input q =
        List.exists
          (fun p ->
            match P.div_exact p q with
            | _ -> true
            | exception P.Not_divisible -> false)
          inputs
      in
      let order =
        List.sort
          (fun i j ->
            let a = (is_input polys.(i), -P.degree (P.level polys.(i)) polys.(i))
            and b =
              (is_input polys.(j), -P.degree (P.level polys.(j)) polys.(j))
            in
            compare a b)
          (List.init npos Fun.id)
      in
      let mask = Array.make npos true in
      List.iter
        (fun i ->
          mask.(i) <- false;
          if not (separates mask) then mask.(i) <- true)
        order;
      let kept = List.filter (fun i -> mask.(i)) order in
      (* shorten one conjunction against the rows of other pieces *)
      (* Whether a conjunction excludes the cells of other pieces depends only
         on their signs at the kept positions, so those cells are compared as
         distinct kept-position sign vectors, computed once per piece. *)
      let project signs = List.map (fun i -> signs.(i)) kept in
      let others_of = Hashtbl.create 16 in
      let others_for key =
        match Hashtbl.find_opt others_of key with
        | Some o -> o
        | None ->
            let seen = Hashtbl.create 64 in
            Array.iter
              (fun (s, k, _) ->
                if not (String.equal k key) then
                  Hashtbl.replace seen (project s) s)
              rows;
            let o = Hashtbl.fold (fun _ s acc -> s :: acc) seen [] in
            Hashtbl.add others_of key o;
            o
      in
      let conj (signs, key, _) =
        let others = others_for key in
        let excludes atoms =
          List.for_all
            (fun s -> List.exists (fun i -> s.(i) <> signs.(i)) atoms)
            others
        in
        let atoms =
          List.fold_left
            (fun atoms i ->
              let without = List.filter (fun j -> j <> i) atoms in
              if excludes without then without else atoms)
            kept kept
        in
        F.and_
          (List.map
             (fun i -> F.atom polys.(i) (F.rel_of_sign signs.(i)))
             (List.sort compare atoms))
      in
      let by_key = Hashtbl.create 16 in
      let keys = ref [] in
      let done_rows = Hashtbl.create 64 in
      Array.iter
        (fun ((signs, key, piece) as row) ->
          let dk = (key, project signs) in
          if (not (String.equal key "0")) && not (Hashtbl.mem done_rows dk) then (
            Hashtbl.add done_rows dk ();
            if not (Hashtbl.mem by_key key) then
              keys := (key, Option.get piece) :: !keys;
            let c = conj row in
            let prev = Option.value ~default:[] (Hashtbl.find_opt by_key key) in
            if not (List.exists (fun d -> d = c) prev) then
              Hashtbl.replace by_key key (c :: prev)))
        rows;
      List.rev_map
        (fun (key, piece) ->
          { guard = F.or_ (List.rev (Hashtbl.find by_key key)); piece })
        !keys

(* How a draw from a support with [hi <= lo] is valued.  Such a draw is no
   distribution, and an input reaches one when a domain constraint was folded
   into the matrix so that the draw also happens outside the domain.  It is
   read as an unknown distribution: where no guard holds anywhere on the
   fibre the event is impossible (value 0), where every point of the fibre
   lies in a branch whose piece is 1 it is certain (value 1), and elsewhere
   [Low] takes 0 and [High] takes 1.  Every elimination step is monotone in
   the values it combines, so the [Low] and [High] results bound the value
   under any reading of such draws; [solve] answers only when both give the
   same verdict. *)
type empty_reading = Low | High

(* Decompositions built during one [value] run, keyed by the dimension and
   the polynomial list as given (order included).  [D.make] is a function of
   exactly these (the basis, the samples and the cell formulas are computed
   deterministically from them), and a decomposition is never modified after
   it is built, so a repeated request returns the same value it would
   recompute.  Repeats are common: branches with equal guards and denominators ask for the same
   critical-point decomposition.  Cleared at the start of every run.  Per
   domain, as is every piece of run state below, so that runs in parallel
   domains neither race on the table nor read each other's flags. *)
let cad_memo_key : (int * string list, D.t) Hashtbl.t Domain.DLS.key =
  Domain.DLS.new_key (fun () -> Hashtbl.create 32)

let cad_memo () = Domain.DLS.get cad_memo_key

let make_cad nvars polys =
  let key = (nvars, List.map P.to_string polys) in
  match Hashtbl.find_opt (cad_memo ()) key with
  | Some c -> c
  | None ->
      let c = D.make nvars polys in
      Hashtbl.add (cad_memo ()) key c;
      c

(* Set when a [Low]/[High] choice was made during one [value] run. *)
let ambiguous_key = Domain.DLS.new_key (fun () -> ref false)
let ambiguous () = Domain.DLS.get ambiguous_key

(* Diagnostic trace on stderr, enabled by SSMT_CAD_TRACE (any value). *)
let tracing = Sys.getenv_opt "SSMT_CAD_TRACE" <> None
let trace fmt = Printf.ksprintf (fun s -> if tracing then prerr_endline s) fmt

(* Phase timers of the random elimination, read only by the trace. *)
let prof_key = Domain.DLS.new_key (fun () -> Array.make 4 0.)

let prof_slabs = 0
and prof_eval = 1
and prof_int = 2
and prof_add = 3

let prof i = (Domain.DLS.get prof_key).(i)
let clock () = if tracing then Sys.time () else 0.

let tick i t0 =
  if tracing then
    let a = Domain.DLS.get prof_key in
    a.(i) <- a.(i) +. (Sys.time () -. t0)

let describe_cad what (cad : D.t) t0 =
  if tracing then
    trace "  %s: basis sizes [%s] max deg [%s], %d leaves, %.2fs" what
      (String.concat ";"
         (Array.to_list
            (Array.map (fun l -> string_of_int (List.length l)) cad.basis)))
      (String.concat ";"
         (Array.to_list
            (Array.mapi
               (fun v l ->
                 string_of_int
                   (List.fold_left (fun m p -> max m (P.degree v p)) 0 l))
               cad.basis)))
      (List.length (D.leaves cad))
      (Sys.time () -. t0)

let is_one (t : R.t) = Array.length t.atoms = 0 && P.equal t.num t.den

(* The branches of an expression given base cell by base cell; over no
   variable ([None] base) the single piece needs no guard. *)
let finish ~inputs (labelled : (D.cell option * R.t option) list) =
  match labelled with
  | [ (None, Some t) ] -> [ { guard = F.True; piece = t } ]
  | [ (None, None) ] -> []
  | _ ->
      guards_of_cells ~inputs
        (List.map
           (fun (b, t) ->
             match b with
             | Some c -> (c, t)
             | None ->
                 failwith "SsmtCad.finish: a base cell at level -1 among others")
           labelled)

(* Eliminate the random variable x_v, density 1 / (hi - lo) on [lo, hi]. *)
let eliminate_random ~empty n v lo hi branches =
  let xv = P.var v in
  let polys =
    P.sub xv lo :: P.sub xv hi
    :: List.concat_map (fun b -> F.polys b.guard) branches
  in
  let t0 = Sys.time () in
  let cad = make_cad (v + 1) polys in
  describe_cad "random CAD" cad t0;
  let density : R.t =
    { nvars = n; atoms = [||]; num = P.one; den = P.sub hi lo }
  in
  let bases =
    if v = 0 then [ None ] else List.map Option.some (cells_at cad (v - 1))
  in
  (* The integral of a piece over a sector depends only on the piece and on
     the sector's two boundaries as root descriptions (a basis member and a
     root index, or an infinity), which are the same over many base cells;
     it is computed once per (branch, lower, upper) and reused.  Exact: the
     cached term is the very term [R.integrate] returns for those arguments. *)
  let memo = (* global-ok: local to one call *) Hashtbl.create 64 in
  let integral bi (b : branch) (s : D.slab) =
    let key = (bi, D.string_of_bound s.lo, D.string_of_bound s.hi) in
    match Hashtbl.find_opt memo key with
    | Some t -> t
    | None ->
        let t =
          try
            R.integrate ~var:v ~lo:(R.bound_of_decomp v s.lo)
              ~hi:(R.bound_of_decomp v s.hi) ~density b.piece
          with R.Not_polynomial_in _ ->
            decline
              "a piece is not polynomial in a random variable, so its integral \
               may leave the semialgebraic functions"
        in
        Hashtbl.add memo key t;
        t
  in
  let indexed = List.mapi (fun i b -> (i, b)) branches in
  let labelled =
    List.map
      (fun base ->
        let ts = clock () in
        let slabs = D.slabs cad v base in
        tick prof_slabs ts;
        let width = Cad.Ran.sign_at (base_point base) (P.sub hi lo) in
        let total = ref (R.zero n) and used = ref false in
        List.iter
          (fun (s : D.slab) ->
            if not s.section then (
              let pt = s.cell.sample in
              let te = clock () in
              let inside =
                Cad.Ran.sign_at pt (P.sub xv lo) > 0
                && Cad.Ran.sign_at pt (P.sub xv hi) < 0
              in
              (* the branch is looked up only inside the support, the only
                 place its piece is integrated *)
              let found =
                if inside then
                  List.find_opt (fun (_, b) -> F.eval_at pt b.guard) indexed
                else None
              in
              tick prof_eval te;
              match found with
              | Some (bi, b) ->
                  used := true;
                  let ti = clock () in
                  let piece = integral bi b s in
                  tick prof_int ti;
                  let ta = clock () in
                  total := R.add !total piece;
                  tick prof_add ta
              | None -> ()))
          slabs;
        if width <= 0 then
          (* an empty or degenerate support: see [empty_reading] *)
          let at (s : D.slab) = find_branch branches s.cell.sample in
          if List.for_all (fun s -> Option.is_none (at s)) slabs then
            (base, None)
          else if
            List.for_all
              (fun s ->
                match at s with Some b -> is_one b.piece | None -> false)
              slabs
          then (base, Some (R.const n Q.one))
          else (
            ambiguous () := true;
            match empty with
            | Low -> (base, None)
            | High -> (base, Some (R.const n Q.one)))
        else if !used then (base, Some !total)
        else (base, None))
      bases
  in
  trace
    "  random integration over %d base cells: %.2fs (slabs %.2f, eval %.2f, \
     integrals %.2f, sums %.2f)"
    (List.length bases)
    (Sys.time () -. t0)
    (prof prof_slabs) (prof prof_eval) (prof prof_int) (prof prof_add);
  let t1 = Sys.time () in
  let r = finish ~inputs:polys labelled in
  trace "  random guards: %.2fs" (Sys.time () -. t1);
  r

(* The root term of a theta-boundary [D.Root (q, j)] read over a base cell,
   theta being the variable [v] of [q]: a rational function when [q] is
   linear in theta, else the indexed root itself as an atom (the j-th root in
   x_v of q, a function of the variables below v). *)
let term_of_bound n v = function
  | D.Root (q, j) ->
      let cs = P.coeffs_in v q in
      if Array.length cs = 2 then
        ({ nvars = n; atoms = [||]; num = P.neg cs.(0); den = cs.(1) } : R.t)
      else
        {
          nvars = n;
          atoms = [| { R.q; var = v; index = j } |];
          num = P.var n;
          den = P.one;
        }
  | D.Minus_inf | D.Plus_inf -> decline "an unbounded supremum or infimum"

(* Whether, over the base point [pt] (length v), every value of x_v satisfies
   some guard. *)
let covered v branches pt =
  let polys =
    List.filter
      (fun p -> P.level p = v)
      (List.concat_map (fun b -> F.polys b.guard) branches)
  in
  let roots =
    List.concat_map
      (fun p ->
        match Cad.Ran.lift pt p with
        | rs -> rs
        | exception Cad.Ran.Nullified -> []
        | exception Cad.Ran.Degenerate -> decline "a degenerate lifting step")
      polys
  in
  let roots = List.sort_uniq Cad.Ran.compare roots in
  List.for_all
    (fun a -> find_branch branches (Array.append pt [| a |]) <> None)
    (D.fibre_samples roots)

(* Eliminate the existential ([sup = true]) or universal variable x_v, as
   in the paper: first, per branch, the supremum (infimum) of its piece over
   the part of the fibre its guard covers, read off a decomposition of
   x_0 .. x_{v-1}, theta, x_v (theta the value variable, placed before the
   eliminated variable) adapted to guard /\ theta = piece; then, over a
   decomposition of x_0 .. x_{v-1} adapted to the resulting guards and to
   the differences of the pieces, the largest (smallest) of the branch values
   present at each cell, compared exactly at the cell's sample (the
   differences being sign-invariant on the cell, the comparison holds over
   the whole cell).  For a universal variable a base point over which some
   value of x_v satisfies no guard has value 0; that region is computed once,
   from a decomposition adapted to the guards alone.  Why per branch: one
   decomposition over all branches at once projects every pair of the
   branches' theta-equations against each other, although the branches'
   guards are disjoint, and that pairwise projection is what made the
   decomposition too large to build. *)
let eliminate_strategic n v ~sup branches =
  if List.exists (fun b -> Array.length b.piece.atoms > 0) branches then
    decline "a root of degree > 1 under a supremum or an infimum";
  (* x_v moves to v + 1; theta takes v *)
  let move p = P.subst v (P.var (v + 1)) p in
  let theta = P.var v in
  let bases_of cad =
    if v = 0 then [ None ] else List.map Option.some (cells_at cad (v - 1))
  in
  let same_base a b =
    match (a, b) with
    | None, None -> true
    | Some (c : D.cell), Some (d : D.cell) -> c.path = d.path
    | _ -> false
  in
  let per_branch b =
    let num = move b.piece.num and den = move b.piece.den in
    let phi =
      F.and_
        [
          map_formula move b.guard;
          F.atom (P.sub (P.mul theta den) num) F.Eq;
          F.atom den F.Ne;
        ]
    in
    if tracing then
      trace "  branch piece %s under %s" (R.to_string b.piece)
        (F.to_string b.guard);
    let t0 = Sys.time () in
    let cad = make_cad (v + 2) (F.polys phi) in
    let leaves =
      List.filter (fun (c : D.cell) -> F.eval_at c.sample phi) (D.leaves cad)
    in
    describe_cad (if sup then "sup theta-CAD" else "inf theta-CAD") cad t0;
    let found =
      List.filter_map
        (fun (base, slabs) ->
          if slabs = [] then None
          else
            let bound, _ =
              if sup then D.upper_reading slabs else D.lower_reading slabs
            in
            Some (base, term_of_bound n v bound))
        (D.projection cad v leaves)
    in
    finish ~inputs:(F.polys phi)
      (List.map
         (fun base ->
           ( base,
             List.find_map
               (fun (b, t) -> if same_base b base then Some t else None)
               found ))
         (bases_of cad))
  in
  (* The critical-point route, tried first for each branch: the supremum
     (infimum) of a rational piece f = num / den over the part of the x_v
     fibre its guard covers, without a value variable.  On a decomposition of
     x_0 .. x_v adapted to the guard, to den and to the numerator
     dnum = num' den - num den' of the derivative in x_v, f is continuous
     and monotone on every sector where den <> 0 (the sign of f' is the sign
     of dnum, which is constant there), so over one fibre the supremum of f
     on the guard is the largest of: its values on the sections inside the
     guard, and, on each sector inside the guard, its limit at the end
     towards which it increases (the other end for an infimum; either end
     where dnum vanishes).  A finite end is a root of a basis member; when
     den does not vanish on the section at that end, the limit is f at the
     end, written as a rational function of x_0 .. x_{v-1} when the end is
     the root of a polynomial linear in x_v.  An infinite end gives the
     ratio of the leading coefficients in x_v when the degrees agree, and 0
     when the denominator's degree is larger.  Every such candidate is
     valid on the whole base cell, since the basis members are
     sign-invariant on every cell; the candidates of one base cell are
     returned as branches with that cell's guard, and the merge below takes
     the largest (smallest) one where several hold.  Anything else (a root
     of degree > 1 at an end, a denominator vanishing at a finite end or in
     its leading coefficient, a numerator of larger degree at an infinite
     end) declines this route for the branch, which then takes the
     value-variable decomposition [per_branch].  Why: a value variable makes
     the decomposition project theta * den - num, whose degree in x_v is the
     piece's, and a cubic piece in x_v projected that way gave hundreds of
     polynomials of degree up to 18 in the base variables; the derivative's
     numerator has lower degree in the base and no theta. *)
  let per_branch_cp b =
    let cp_decline fmt = Printf.ksprintf (fun s -> raise (Cp_decline s)) fmt in
    let num = b.piece.num and den = b.piece.den in
    let dnum = P.sub (P.mul (P.deriv v num) den) (P.mul num (P.deriv v den)) in
    let polys =
      List.filter (fun p -> not (P.is_const p)) (F.polys b.guard @ [ den; dnum ])
    in
    let t0 = Sys.time () in
    let cad = make_cad (v + 1) polys in
    describe_cad
      (if sup then "sup critical-point CAD" else "inf critical-point CAD")
      cad t0;
    let pad pt =
      Array.append pt
        (Array.make (max 0 (n - Array.length pt)) (Cad.Ran.of_q Q.zero))
    in
    let sign_of p pt = R.sign_at (pad pt) (R.of_poly n p) in
    let at_root q j =
      let cs = P.coeffs_in v q in
      if Array.length cs <> 2 then
        cp_decline "an end at a root of degree %d" (Array.length cs - 1);
      let bnd = R.At_root { R.q; var = v; index = j } in
      let _, nn, dn = R.eval_at_bound [||] n v bnd num in
      let _, nd, dd = R.eval_at_bound [||] n v bnd den in
      ({ nvars = n; atoms = [||]; num = P.mul nn dd; den = P.mul nd dn } : R.t)
    in
    let at_infinity base_pt =
      let dn = P.degree v num and dd = P.degree v den in
      let ld = P.lcoeff_in v den in
      if sign_of ld base_pt = 0 then
        cp_decline "a denominator whose leading coefficient vanishes";
      if dn < dd then R.zero n
      else if dn = dd then
        ({ nvars = n; atoms = [||]; num = P.lcoeff_in v num; den = ld } : R.t)
      else cp_decline "a numerator of larger degree at an infinite end"
    in
    let candidates_of base =
      let base_pt = base_point base in
      let sl = Array.of_list (D.slabs cad v base) in
      let k = Array.length sl in
      (* the value at the end of sector [i] on side [-1] (lo) or [+1] (hi) *)
      let at_end i side =
        let j = i + side in
        if j < 0 || j >= k then at_infinity base_pt
        else
          let sec = sl.(j) in
          if sign_of den sec.cell.sample = 0 then
            cp_decline "a denominator vanishing at a sector's end";
          match sec.lo with
          | D.Root (q, jj) -> at_root q jj
          | _ -> cp_decline "internal: a section without a root"
      in
      List.concat
        (List.mapi
           (fun i (s : D.slab) ->
             let pt = s.cell.sample in
             if not (F.eval_at pt b.guard) then []
             else if s.section then
               if sign_of den pt = 0 then []
               else
                 match s.lo with
                 | D.Root (q, j) -> [ at_root q j ]
                 | _ -> cp_decline "internal: a section without a root"
             else if sign_of den pt = 0 then
               cp_decline "a denominator vanishing on a sector"
             else
               let d = sign_of dnum pt in
               let towards = if sup then d else -d in
               if towards > 0 then [ at_end i 1 ]
               else if towards < 0 then [ at_end i (-1) ]
               else if i + 1 < k then [ at_end i 1 ]
               else [ at_end i (-1) ])
           (Array.to_list sl))
    in
    let bases = bases_of cad in
    let per_base = List.map (fun base -> (base, candidates_of base)) bases in
    let distinct =
      List.fold_left
        (fun acc (_, cs) ->
          List.fold_left
            (fun acc c ->
              let c = normalize c in
              if List.exists (fun d -> same_piece d c) acc then acc
              else c :: acc)
            acc cs)
        [] per_base
      |> List.rev
    in
    List.concat_map
      (fun piece ->
        finish ~inputs:polys
          (List.map
             (fun (base, cs) ->
               ( base,
                 if List.exists (fun c -> same_piece (normalize c) piece) cs
                 then Some piece
                 else None ))
             per_base))
      distinct
  in
  let parts =
    List.concat_map
      (fun b ->
        match per_branch_cp b with
        | parts -> parts
        | exception Cp_decline why ->
            trace "  critical-point route declined (%s); value variable" why;
            per_branch b)
      branches
  in
  trace "  branch parts: %d" (List.length parts);
  let t_unc = Sys.time () in
  (* the region of x_0 .. x_{v-1} over which some x_v satisfies no guard *)
  let uncovered =
    if sup then F.False
    else
      let polys = List.concat_map (fun b -> F.polys b.guard) branches in
      let cad = make_cad (v + 1) polys in
      let marked =
        List.map
          (fun base ->
            ( base,
              if covered v branches (base_point base) then None
              else Some (R.const n Q.one) ))
          (bases_of cad)
      in
      F.or_ (List.map (fun b -> b.guard) (finish ~inputs:polys marked))
  in
  trace "  uncovered region: %.2fs" (Sys.time () -. t_unc);
  let better a b =
   (* whether [a] is to be preferred to [b] at the point [pt] *)
   fun pt ->
    (* the pieces mention x_0 .. x_{v-1} only (and atoms read no more), so
         the coordinates from v on are padding *)
    let pt =
      Array.append pt
        (Array.make (max 0 (n - Array.length pt)) (Cad.Ran.of_q Q.zero))
    in
    let s = R.sign_at pt (R.sub a b) in
    if sup then s > 0 else s < 0
  in
  let pick pt candidates =
    match candidates with
    | [] -> None
    | c :: rest ->
        Some
          (List.fold_left
             (fun best x -> if better x best pt then x else best)
             c rest)
  in
  if v = 0 then
    if (not sup) && F.eval_at [||] uncovered then []
    else
      match pick [||] (List.map (fun b -> b.piece) parts) with
      | None -> []
      | Some t -> [ { guard = F.True; piece = t } ]
  else
    let diffs =
      let rec go acc = function
        | [] -> acc
        | a :: rest ->
            let acc =
              List.fold_left
                (fun acc b ->
                  let d = R.sub a.piece b.piece in
                  if Array.length d.atoms > 0 then
                    decline
                      "comparing branch values that are roots of degree > 1";
                  (normalize d).num :: a.piece.den :: b.piece.den :: acc)
                acc rest
            in
            go acc rest
      in
      go [] parts
    in
    let polys =
      F.polys uncovered @ diffs
      @ List.concat_map (fun b -> F.polys b.guard @ [ b.piece.den ]) parts
    in
    let t0 = Sys.time () in
    let cad = make_cad v polys in
    describe_cad "merge CAD" cad t0;
    let labelled =
      List.map
        (fun (c : D.cell) ->
          let pt = c.sample in
          if (not sup) && F.eval_at pt uncovered then (c, None)
          else
            ( c,
              pick pt
                (List.filter_map
                   (fun b ->
                     if F.eval_at pt b.guard then Some b.piece else None)
                   parts) ))
        (cells_at cad (v - 1))
    in
    trace "  merge labelling: %.2fs" (Sys.time () -. t0);
    let t2 = Sys.time () in
    let r = guards_of_cells ~inputs:polys labelled in
    trace "  merge guards: %.2fs" (Sys.time () -. t2);
    r

(* [value ?empty p]: the exact value of the problem as a root term with no
   real variable (only atoms of level 0 may remain), draws from empty
   supports read by [empty] where they matter; [ambiguous] says afterwards
   whether they did. *)
let value ?(empty = Low) p =
  ambiguous () := false;
  Hashtbl.reset (cad_memo ());
  let n = Array.length p.quants in
  let branches =
    ref (group [ { guard = p.matrix; piece = R.const n Q.one } ])
  in
  for v = n - 1 downto 0 do
    let t0 = Sys.time () in
    if tracing then
      trace "eliminate x%d: %d branches, %d distinct guard polynomials" v
        (List.length !branches)
        (List.length
           (List.sort_uniq P.compare
              (List.concat_map (fun b -> F.polys b.guard) !branches)));
    let next =
      match p.quants.(v) with
      | Random (lo, hi) -> eliminate_random ~empty n v lo hi !branches
      | Exists -> eliminate_strategic n v ~sup:true !branches
      | Forall -> eliminate_strategic n v ~sup:false !branches
    in
    branches := group next;
    trace "  done x%d in %.2fs, %d branches" v
      (Sys.time () -. t0)
      (List.length !branches)
  done;
  match !branches with
  | [] -> R.zero n
  | [ b ] -> b.piece
  | _ -> decline "internal: several branches over no variable"

let dummy_point n = Array.make n (Cad.Ran.of_q Q.zero)

(* The sign of value - c, exactly. *)
let compare_value n (t : R.t) c = R.sign_minus (dummy_point n) t c

(* A decimal approximation of the value in [0, 1] by exact bisection, for
   the diagnostic line only. *)
let approx n t =
  let lo = (* global-ok: local to one call *) ref Q.zero and hi = ref Q.one in
  for _ = 1 to 40 do
    let mid = Q.div (Q.add !lo !hi) (Q.of_int 2) in
    if compare_value n t mid >= 0 then lo := mid else hi := mid
  done;
  Q.to_float !lo

(* [exact_string n t]: the value [t] (a root term with no real variable),
   printed exactly: a rational as [p/q]; an irrational algebraic number as
   [root(m, k, [lo, hi])], [m] its minimal polynomial over Q in [x], [k] the
   index (from 0, increasing) of the number among the real roots of [m], and
   [lo, hi] rational ends of an interval holding no other root of [m],
   followed by a decimal marked approximate.  The defining polynomial comes
   from eliminating the root atoms one by one: with t = num(y) / den(y) and
   the atom y_i a root of q_i, the resultants of z * den - num with the q_i
   in the y_i leave a polynomial in z that vanishes at the value; the
   value's root among its roots is singled out by exact bisection of the
   value against rationals. *)
let exact_string n (t : R.t) =
  let t = normalize t in
  let k = Array.length t.atoms in
  if k = 0 then
    match (t.num, t.den) with
    | P.C a, P.C b -> Q.to_string (Q.div a b)
    | _ -> decline "internal: a value that still mentions a variable"
  else
    let z = n + k in
    let e = ref (P.sub (P.mul (P.var z) t.den) t.num) in
    Array.iteri
      (fun i (a : R.atom) ->
        if P.level a.q > a.var || List.exists (fun w -> w <> a.var) (P.vars a.q)
        then decline "internal: a value atom over a variable";
        let qi = P.subst a.var (P.var (n + i)) a.q in
        e := P.resultant (n + i) !e qi)
      t.atoms;
    if P.is_zero !e then decline "internal: no defining polynomial for a value";
    let roots = Cad.Ran.roots !e in
    let lo = ref Q.zero and hi = ref Q.one in
    let inside () =
      List.filter
        (fun r ->
          Cad.Ran.compare r (Cad.Ran.of_q !lo) >= 0
          && Cad.Ran.compare r (Cad.Ran.of_q !hi) <= 0)
        roots
    in
    let rec narrow steps =
      if steps > 100_000 then decline "internal: a value root not isolated"
      else
        match inside () with
        | [ r ] -> `Root r
        | [] -> decline "internal: the value is no root of its polynomial"
        | _ ->
            let mid = Q.div (Q.add !lo !hi) (Q.of_int 2) in
            let c = compare_value n t mid in
            if c = 0 then `Rational mid
            else (
              if c > 0 then lo := mid else hi := mid;
              narrow (steps + 1))
    in
    match narrow 0 with
    | `Rational q -> Q.to_string q
    | `Root r -> (
        match Cad.Ran.norm r with
        | Cad.Ran.Rat q -> Q.to_string q
        | Cad.Ran.Alg al ->
            let index =
              let rec find i = function
                | [] -> decline "internal: a root missing from its polynomial"
                | s :: rest ->
                    if Cad.Ran.equal s r then i else find (i + 1) rest
              in
              find 0 (Cad.Ran.roots_u al.p)
            in
            let poly =
              (* the polynomial has one variable, printed as x0 *)
              let s = P.to_string (Cad.Ran.of_u 0 al.p) in
              let rec split i acc =
                match String.index_from_opt s i 'x' with
                | Some j when j + 1 < String.length s && s.[j + 1] = '0' ->
                    split (j + 2) (String.sub s i (j - i) :: acc)
                | _ -> List.rev (String.sub s i (String.length s - i) :: acc)
              in
              String.concat "x" (split 0 [])
            in
            Printf.sprintf "root(%s, %d, [%s, %s]) (approx %.6f)" poly index
              (Q.to_string al.lo) (Q.to_string al.hi) (Cad.Ran.to_float r))

(* [solve_value quantifiers matrix]: [`Value s] with [s] the exact value as
   [exact_string] prints it, or [`Declined reason].  Where draws from empty
   supports matter, the value is printed only if both readings give the same
   number. *)
let solve_value ~report quantifiers matrix =
  let guarded f =
    match f () with
    | exception Declined r -> `Declined r
    | exception D.Degenerate_lift -> `Declined "a degenerate lifting step"
    | exception R.Outside_cell ->
        `Declined "internal: a root atom read outside its cell"
    | x -> x
  in
  match convert quantifiers matrix with
  | exception Declined r -> `Declined r
  | p ->
      let n = Array.length p.quants in
      guarded (fun () ->
          let t = value p in
          if not !(ambiguous ()) then `Value (exact_string n t)
          else
            let u = value ~empty:High p in
            if R.sign_at (dummy_point n) (R.sub t u) = 0 then
              `Value (exact_string n t)
            else (
              report
                (Printf.sprintf
                   "the value lies between %s and %s, depending on how draws \
                    from empty supports are read"
                   (exact_string n t) (exact_string n u));
              `Declined
                "the value depends on how draws from empty supports are read"))

(* [solve quantifiers matrix threshold]: [`Sat] iff the value is strictly
   greater than [threshold], [`Unsat] iff it is at most [threshold],
   [`Declined reason] when the input is outside what the engine reads.  The
   value is reported through [report]. *)
let solve ~report quantifiers matrix threshold =
  match convert quantifiers matrix with
  | exception Declined r -> `Declined r
  | p -> (
      let n = Array.length p.quants in
      match value p with
      | exception Declined r -> `Declined r
      | exception D.Degenerate_lift -> `Declined "a degenerate lifting step"
      | exception R.Outside_cell ->
          `Declined "internal: a root atom read outside its cell"
      | t -> (
          let verdict t = compare_value n t threshold > 0 in
          if not !(ambiguous ()) then (
            report
              (Printf.sprintf "exact value %s (about %.6f)" (R.to_string t)
                 (approx n t));
            if verdict t then `Sat else `Unsat)
          else
            match value ~empty:High p with
            | exception Declined r -> `Declined r
            | exception D.Degenerate_lift ->
                `Declined "a degenerate lifting step"
            | exception R.Outside_cell ->
                `Declined "internal: a root atom read outside its cell"
            | u ->
                report
                  (Printf.sprintf
                     "the value lies between %s (about %.6f) and %s (about \
                      %.6f), depending on how draws from empty supports are \
                      read"
                     (R.to_string t) (approx n t) (R.to_string u) (approx n u));
                if verdict t = verdict u then if verdict t then `Sat else `Unsat
                else
                  `Declined
                    "the verdict depends on how draws from empty supports are \
                     read"))
