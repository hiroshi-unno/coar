(* A LASSO of a termination problem found by a LINEAR (bounded-model-checking)
   encoding of a path of the received problem, for the cases the unfolding
   search of [Violation.search_lasso] cannot reach: that search unfolds every
   application of every body, so the question it asks grows with the number
   of paths of the given depth (exponentially in the depth for a loop body
   with two exits), and a lasso whose stem or round is a hundred steps long
   is out of its reach.

   The question asked here has one copy of the program side's bodies per
   STEP: step [i] holds a configuration [(P_i, a_i)] of a SPINE predicate
   (one from which a least fixpoint can be reached in the application graph,
   and itself no greatest fixpoint), and [P_i]'s body at [a_i] must be false
   when exactly one spine application of it, the one at [(P_{i+1}, a_{i+1})],
   is read as false, any applications of non-spine predicates (return
   summaries: none of them reaches a least fixpoint) are read as false or
   true as the solver chooses, and every other application as true; it must
   also be TRUE with every spine application read true (so the step does not
   end the execution by its own atoms).  The last step's chosen application
   equals the configuration of some earlier step [j] (the back edge), and
   steps [j..k-1] visit a least fixpoint.  The question has size linear in
   the number of steps.  A model is a lasso candidate in which every
   return-summary application read as false is an OBLIGATION: the summary
   must be refuted by a finite tree (the callee returns those values), which
   is found by [Violation.search] on the summary alone; when one cannot be
   found, that application is excluded and the question asked again.

   Nothing found here is trusted: the candidate (the spine, with each step's
   obligations' trees as further children) is handed out only after
   [Violation.replay_lasso] has checked it by ground evaluation on the received
   problem, which accepts it only with exactly one back edge on a chain with
   a least fixpoint and no greatest one (the lasso theorem of the caller). *)
open Core
open Common.Ext
open Ast
open Ast.LogicOld
module V = Violation

exception Unreadable of string

(* the spine predicates: no greatest fixpoint, and a least fixpoint reachable
   (itself included) through applications in bodies *)
let spine (received : MuCLP.Problem.t) =
  let apps (q : MuCLP.Pred.t) = Set.to_list (Formula.pvs_of q.body) in
  let is_nu (q : MuCLP.Pred.t) = Stdlib.( = ) q.kind Predicate.Nu in
  let s = Hash_set.Poly.create () in
  List.iter received.preds ~f:(fun q ->
      if Stdlib.( = ) q.kind Predicate.Mu then Hash_set.add s q.name);
  let changed = ref true in
  while !changed do
    changed := false;
    List.iter received.preds ~f:(fun q ->
        if
          (not (is_nu q))
          && (not (Hash_set.mem s q.name))
          && List.exists (apps q) ~f:(Hash_set.mem s)
        then (
          Hash_set.add s q.name;
          changed := true))
  done;
  s

(* an application occurrence of an encoded body: its predicate, its argument
   terms, and how it was read: [`Spine o] (false iff the step's choice is
   [o]) or [`Summary d] (false iff the Boolean [d]) *)
type occ = {
  opred : Ident.pvar;
  osorts : Sort.t list;
  oargs : Term.t list;
  oread : [ `Spine of int | `Summary of Ident.tvar ];
}

(* [fold_consts phi]: [phi] with the Boolean constants [true] and [false]
   propagated through negations, conjunctions, disjunctions and
   implications (and an implication with a [false] conclusion written as the
   negation of its premise); every other node, an atom included, is kept as
   it is.  Guarantee: the result is logically equivalent to [phi] -- each
   rewrite is a propositional identity -- and is never larger than it; it is
   [true] or [false] exactly when the folding reached the root, otherwise it
   contains neither constant except inside atoms.  Only the representation
   changes: the variables of the result are among those of [phi], so a model
   of one, restricted or extended by arbitrary values, is a model of the
   other. *)
let rec fold_consts phi =
  match phi with
  | Formula.UnaryOp (Not, a, info) ->
      let a = fold_consts a in
      if Formula.is_true a then Formula.mk_false ()
      else if Formula.is_false a then Formula.mk_true ()
      else Formula.mk_unop ~info Not a
  | Formula.BinaryOp (And, a, b, info) ->
      let a = fold_consts a and b = fold_consts b in
      if Formula.is_false a || Formula.is_false b then Formula.mk_false ()
      else if Formula.is_true a then b
      else if Formula.is_true b then a
      else Formula.mk_binop ~info And a b
  | Formula.BinaryOp (Or, a, b, info) ->
      let a = fold_consts a and b = fold_consts b in
      if Formula.is_true a || Formula.is_true b then Formula.mk_true ()
      else if Formula.is_false a then b
      else if Formula.is_false b then a
      else Formula.mk_binop ~info Or a b
  | Formula.BinaryOp (Imply, a, b, info) ->
      let a = fold_consts a and b = fold_consts b in
      if Formula.is_false a || Formula.is_true b then Formula.mk_true ()
      else if Formula.is_true a then b
      else if Formula.is_false b then Formula.mk_unop Not a
      else Formula.mk_binop ~info Imply a b
  | _ -> phi

(* [encode received spine ~ch sub phi]: [phi] under [sub] with its universal
   binders renamed apart and each application replaced by the literal that
   reads it ([not (ch = o)] for the [o]th spine occurrence, [not d] for a
   summary one, [true] for one of a predicate that is neither or not
   received, and [true] for a summary predicate whose body is [true]);
   returns the binders (received name, fresh name, sort), the occurrences,
   the formula (applications read as above) and the same formula with every
   spine application read as true, both with their Boolean constants folded
   ([fold_consts]).

   Why the two readings to [true] and the folding are exact.  A predicate
   whose body is the constant [true] (a program's exit location in a
   termination problem) holds at every argument under either fixpoint, so
   reading its application false is never part of a lasso: such an
   obligation has no refutation tree, and before, every model that chose it
   was rejected (and spent one of the [max_refinements] exclusions) after a
   search for that tree.  Reading it true removes only those candidates.
   The folding keeps each formula equivalent.  Why they matter: with every
   spine application read true, a body whose applications all sit under
   guards ([guard => P(args)] per transition) folds to little more than its
   summary literals, where before that second copy of the body was as large
   as the first (a generated termination program, a loop body of 400,000
   nodes after the optimizer's pass-through inlining: its depth-8 question
   was 4.5 million nodes, half of them in these copies, over
   [max_formula_nodes]). *)
let encode (received : MuCLP.Problem.t) spine ~ch sub phi =
  let binders = ref [] in
  let occs = ref [] in
  let next = ref 0 in
  let rec go sub = function
    | Formula.Atom (Atom.App (Predicate.Var (q, sorts), args, _), _) -> (
        let args = List.map args ~f:(Term.subst sub) in
        match V.find_pred received q with
        | None -> (Formula.mk_true (), Formula.mk_true ())
        | Some (qd : MuCLP.Pred.t) ->
            if
              (not (Hash_set.mem spine q))
              && Formula.is_true qd.body
            then (Formula.mk_true (), Formula.mk_true ())
            else if Hash_set.mem spine q then (
              let o = !next in
              incr next;
              occs := { opred = q; osorts = sorts; oargs = args; oread = `Spine o } :: !occs;
              ( Formula.mk_neg (Formula.eq ch (T_int.from_int o)),
                Formula.mk_true () ))
            else (
              ignore qd;
              (* a predicate that reaches no least fixpoint: a return summary
                 (or a block of one); the solver may read it false, which is an
                 obligation on the candidate *)
              let d = Ident.mk_fresh_tvar () in
              occs := { opred = q; osorts = sorts; oargs = args; oread = `Summary d } :: !occs;
              let lit = Formula.mk_neg (Formula.of_bool_var d) in
              (lit, lit)))
    | Formula.Atom (_, _) as a ->
        let a = Formula.subst sub a in
        if V.has_pvar a then raise (Unreadable "an application inside an atom")
        else (a, a)
    | Formula.UnaryOp (Not, a, _) ->
        let a' = Formula.subst sub a in
        if V.has_pvar a' then raise (Unreadable "an application under a negation")
        else (Formula.mk_neg a', Formula.mk_neg a')
    | Formula.BinaryOp (((And | Or) as op), a, b, info) ->
        let a1, a2 = go sub a and b1, b2 = go sub b in
        (Formula.mk_binop ~info op a1 b1, Formula.mk_binop ~info op a2 b2)
    | Formula.BinaryOp (Imply, a, b, info) ->
        let a' = Formula.subst sub a in
        if V.has_pvar a' then raise (Unreadable "an application in a premise")
        else
          let b1, b2 = go sub b in
          ( Formula.mk_binop ~info Imply a' b1,
            Formula.mk_binop ~info Imply a' b2 )
    | Formula.BinaryOp (((Iff | Xor) as op), a, b, info) ->
        let a' = Formula.subst sub a and b' = Formula.subst sub b in
        if V.has_pvar a' || V.has_pvar b' then
          raise (Unreadable "an application under an equivalence")
        else
          let f = Formula.mk_binop ~info op a' b' in
          (f, f)
    | Formula.Bind (Forall, xs, body, _) ->
        let sub =
          List.fold xs ~init:sub ~f:(fun sub (x, s) ->
              let x' = Ident.mk_fresh_tvar () in
              binders := (x, x', s) :: !binders;
              Map.Poly.set sub ~key:x ~data:(Term.mk_var x' s))
        in
        go sub body
    | Formula.LetFormula (x, _, def, body, _) ->
        go (Map.Poly.set sub ~key:x ~data:(Term.subst sub def)) body
    | _ -> raise (Unreadable "an existential or a recursive definition")
  in
  let phi, phi_true = go sub phi in
  (List.rev !binders, List.rev !occs, fold_consts phi, fold_consts phi_true)

(* one step's encoding of one predicate *)
type step_pred = {
  pred : MuCLP.Pred.t;
  args : Term.t list; (* the step's argument variables of [pred] *)
  sbinders : (Ident.tvar * Ident.tvar * Sort.t) list;
  soccs : occ list;
}

let query_timeout_ms = 30_000

(* the depths asked, and the budget of the whole search: the certificate is
   written before the verdict line, so the search must stay well inside the
   time a competition run leaves after the verdict; past the budget no new
   question or obligation is started, so it is exceeded by one Z3 question at
   most *)
(* Doubling is enough: if a lasso has a stem of [s] steps and a round of
   [p], then for every [k >= s + p] the question of depth [k] is satisfiable
   too (unroll the round and close the back edge on the step [p] earlier,
   whose configuration is the same), so a depth between two asked ones is
   never the only one that has a lasso. *)
let depths = [ 1; 2; 4; 8; 16; 32; 64; 128; 256; 512 ]
let budget_s = 60.
let subtree_max_depth = 16
let max_refinements = 12
let max_formula_nodes = 4_000_000

let any_value =
  let rec go = function
    | T_int.SInt -> Some (Value.Int Z.zero)
    | T_bool.SBool -> Some (Value.Bool false)
    | T_bv.SBV (Some n) -> Some (Value.BV (Some n, Z.zero))
    | T_array.SArray (si, se) -> (
        match (go si, go se) with
        | Some i, Some e -> Some (Value.Arr (i, e, Map.Poly.empty))
        | _ -> None)
    | _ -> None
  in
  go

(* ---- The range of a havocked array, asked at the indices the question reads ----

   A frontend that draws an array's cells in a type's range [lo, lo + n)
   writes the drawn array as [lambda j. lo + erem(x[j] - lo, n)] over a fresh
   universally read array [x] (every integer maps onto the range, and a value
   of the range maps to itself).  Z3 reads that lambda as a universally
   quantified equation [forall j. A[j] = wrap(x[j])], and with a few dozen such
   arrays in one question of this search it returns no answer at all (a
   non-termination benchmark with 48 of them: no answer within 600 s, also with
   the wraps removed and a universally quantified range axiom per array kept),
   while the same question with each range stated only at the indices it reads
   is answered in seconds.

   [wrap_of t]: [Some (x, s, j, lo, n)] when [t] is [lo + erem(x[j] - lo, n)]
   (either operand order of the addition, [x[j] + (-lo)] for the
   subtraction, or [erem(x[j], n)] when [lo = 0]) for an array variable [x]
   of sort [s], an index variable [j] and a constant [n > 0]. *)
let wrap_of t =
  let const = function
    | Term.FunApp (T_int.Int c, [], _) -> Some c
    | Term.FunApp (T_int.Neg, [ Term.FunApp (T_int.Int c, [], _) ], _) ->
        Some (Z.neg c)
    | _ -> None
  in
  let is_const c t =
    match const t with Some c' -> Z.equal c c' | None -> false
  in
  let cell = function
    | Term.FunApp
        (T_array.ASelect _, [ Term.Var (x, s, _); Term.Var (j, _, _) ], _) ->
        Some (x, s, j)
    | _ -> None
  in
  let rem = function
    | Term.FunApp (T_int.Rem Value.Euclidean, [ a; m ], _) -> (
        match const m with
        | Some n when Z.gt n Z.zero -> Some (a, n)
        | _ -> None)
    | _ -> None
  in
  (* [a] is [x[j] - lo] *)
  let shifted lo a =
    match a with
    | Term.FunApp (T_int.Sub, [ c; l ], _) when is_const lo l -> cell c
    | Term.FunApp (T_int.Add, [ c; l ], _) when is_const (Z.neg lo) l -> cell c
    | _ when Z.equal lo Z.zero -> cell a
    | _ -> None
  in
  let with_lo lo r =
    match rem r with
    | None -> None
    | Some (a, n) ->
        Option.map (shifted lo a) ~f:(fun (x, s, j) -> (x, s, j, lo, n))
  in
  match t with
  | Term.FunApp (T_int.Add, [ l; r ], _) -> (
      match (const l, const r) with
      | Some lo, _ -> with_lo lo r
      | _, Some lo -> with_lo lo l
      | _ -> None)
  | _ -> with_lo Z.zero t

(* [relax_ranges_of phis]: [(phis', relaxed)], where [relaxed] maps (by name)
   each free array variable [x] that occurs in [phis] ONLY as
   [lambda j. wrap_{lo,n}(x[j])], always with the same [lo] and [n], to
   [(lo, n)], and [phis'] is [phis] with every such lambda replaced by [x]
   itself and, for each such [x], the conjuncts [lo <= x[t] < lo + n] for
   every index term [t] of a [select] in [phis'] of [x]'s index sort that
   mentions no variable a lambda of [phis] binds (the question's read
   indices).

   Guarantee: [phis'] is a RELAXATION of [phis] -- every model of [phis]
   gives one of [phis'] (keep every other variable, and set [x] to the
   array [wrap(x)], which equals the lambda, lies in the range at every
   index and so meets every added conjunct) -- so an unsatisfiable [phis']
   says [phis] is unsatisfiable.  The converse fails: a model of [phis'] may
   hold, at a cell no [select] of the question reads, a value outside the
   range, which no model of [phis] holds.  So a model of [phis'] is only a
   candidate; it is made a candidate of [phis] by mapping each such [x]'s
   value through [wrap] ([wrap_value]), which changes no cell the question
   reads (each of those lies in the range, where [wrap] is the identity), and
   it is trusted only after the replay by ground evaluation that every
   candidate of this search passes before an answer.  [relaxed] is empty and
   [phis'] is [phis] when no variable qualifies. *)
let relax_ranges_of phis =
  let wraps = Hashtbl.Poly.create () in
  let conflicting = Hash_set.Poly.create () in
  let occurrences = Hashtbl.Poly.create () in
  let bound = Hash_set.Poly.create () in
  let count tbl x =
    Hashtbl.Poly.update tbl x ~f:(function None -> 1 | Some c -> c + 1)
  in
  List.iter phis
    ~f:
      (Formula.iter_term ~f:(function
        | Term.Var (x, _, _) -> count occurrences x
        | Term.FunApp (T_array.ALambda ((j, _), _), [ body ], _) -> (
            Hash_set.add bound j;
            match wrap_of body with
            | Some (x, s, j', lo, n) when Ident.tvar_equal j j' -> (
                match Hashtbl.Poly.find wraps x with
                | None -> Hashtbl.Poly.set wraps ~key:x ~data:(s, lo, n, 1)
                | Some (s', lo', n', c) ->
                    if Z.equal lo lo' && Z.equal n n' then
                      Hashtbl.Poly.set wraps ~key:x ~data:(s', lo, n, c + 1)
                    else Hash_set.add conflicting x)
            | _ -> ())
        | _ -> ()));
  let relaxed =
    Hashtbl.Poly.to_alist wraps
    |> List.filter_map ~f:(fun (x, (s, lo, n, c)) ->
           match s with
           | T_array.SArray (si, T_int.SInt)
             when (not (Hash_set.mem conflicting x))
                  && Option.equal Int.equal
                       (Hashtbl.Poly.find occurrences x)
                       (Some c) ->
               Some (x, (s, si, lo, n))
           | _ -> None)
    |> List.sort ~compare:(fun (x, _) (y, _) -> Ident.tvar_compare x y)
  in
  if List.is_empty relaxed then (phis, Map.Poly.empty)
  else
    let is_relaxed x = List.Assoc.mem relaxed ~equal:Ident.tvar_equal x in
    let phis =
      List.map phis
        ~f:
          (Formula.map_term ~f:(function
            | Term.FunApp (T_array.ALambda ((j, _), _), [ body ], _) as t -> (
                match wrap_of body with
                | Some (x, s, j', _, _)
                  when Ident.tvar_equal j j' && is_relaxed x ->
                    Term.mk_var x s
                | _ -> t)
            | t -> t))
    in
    (* the read indices, in the order first met, without repeats *)
    let seen = Hash_set.Poly.create () in
    let indices = ref [] in
    List.iter phis
      ~f:
        (Formula.iter_term ~f:(function
          | Term.FunApp (T_array.ASelect (si, _), [ _; t ], _)
            when not (Set.exists (Term.tvs_of t) ~f:(Hash_set.mem bound)) ->
              let key = (Term.str_of_sort si, Term.str_of t) in
              if not (Hash_set.mem seen key) then (
                Hash_set.add seen key;
                indices := (fst key, t) :: !indices)
          | _ -> ()));
    let indices = List.rev !indices in
    let ranges =
      List.concat_map relaxed ~f:(fun (x, (s, si, lo, n)) ->
          let ssi = Term.str_of_sort si in
          let se = T_int.SInt in
          List.filter_map indices ~f:(fun (st, t) ->
              if String.equal st ssi then
                let c = T_array.mk_select si se (Term.mk_var x s) t in
                Some
                  (Formula.and_of
                     [
                       Formula.mk_atom (T_int.mk_leq (T_int.mk_int lo) c);
                       Formula.mk_atom
                         (T_int.mk_lt c (T_int.mk_int (Z.add lo n)));
                     ])
              else None))
    in
    ( phis @ ranges,
      Map.Poly.of_alist_exn
      @@ List.map relaxed ~f:(fun (x, (_, _, lo, n)) ->
          (Ident.name_of_tvar x, (lo, n))) )

(* [wrap_value (lo, n) v]: the array value [v] with every integer it holds
   (its default and each stored cell) mapped onto [lo, lo + n) by
   [lo + erem(c - lo, n)]; the identity on a cell already in the range *)
let wrap_value (lo, n) v =
  let wrap = function
    | Value.Int c -> Value.Int (Z.add lo (Z.erem (Z.sub c lo) n))
    | v -> v
  in
  match v with
  | Value.Arr (d, e, cells) -> Value.Arr (d, wrap e, Map.Poly.map cells ~f:wrap)
  | v -> v

(* ---- A counter of a loop, and the back edges it rules out ----

   A program that counts its rounds in a machine integer passes, at every
   call of its loop, the counter position a term such as
   [erem(g + 1, 2^32)] or [erem(g + 2^31 + 1, 2^32) - 2^31]: the formal [g]
   plus a constant, modulo a power of two.  The back edge of a question of
   depth [k] equates the counter at step [k] with the counter at step [j],
   which over a round of [k - j] steps of increments [c_i] says
   [sum c_i = 0 (mod M)]; Z3 decides that through the 72 nested remainders of
   a depth-16 question of a generated termination program only after
   30 s or more (the depth-8 and depth-16 questions of a 3,700-node
   question timed out, and the same questions with the lemma below were
   answered unsatisfiable in 0.2-0.5 s).  When every increment has one sign
   and [k * max |c_i| < M], the sum is [0] exactly, so every step of the round
   takes a call whose increment is [0]: a conjunct implied by the question,
   stated per back-edge disjunct (see [search]).

   [int_const t]: [Some c] when [t] is a ground integer expression of
   literals, negation, addition, subtraction and multiplication whose value
   is [c]. *)
let rec int_const = function
  | Term.FunApp (T_int.Int c, [], _) -> Some c
  | Term.FunApp (T_int.Neg, [ a ], _) -> Option.map (int_const a) ~f:Z.neg
  | Term.FunApp (T_int.Add, [ a; b ], _) ->
      Option.map2 (int_const a) (int_const b) ~f:Z.add
  | Term.FunApp (T_int.Sub, [ a; b ], _) ->
      Option.map2 (int_const a) (int_const b) ~f:Z.sub
  | Term.FunApp (T_int.Mul, [ a; b ], _) ->
      Option.map2 (int_const a) (int_const b) ~f:Z.mul
  | _ -> None

(* [multiple_of t]: [Some m] with [m > 0] when [t] is [m' * u] or [u * m']
   for a nonzero ground [m'] with [|m'| = m] and an integer term [u]: then
   [t = 0 (mod m)] whatever value [u] takes (an underspecified [u], a
   division by zero, is still an integer) *)
let multiple_of = function
  | Term.FunApp (T_int.Mul, [ a; b ], _) -> (
      match (int_const a, int_const b) with
      | Some m, _ when not (Z.equal m Z.zero) -> Some (Z.abs m)
      | _, Some m when not (Z.equal m Z.zero) -> Some (Z.abs m)
      | _ -> None)
  | _ -> None

(* [shift_of x t]: [Some (c, m)] with [m >= 0] when [t = x + c (mod m)] for
   every value of every variable, recognised syntactically ([m = 0]: [t = x +
   c] exactly).  Accepted: the variable [x] itself; a ground constant added
   or subtracted; a multiple of [m'] (above) added or subtracted, and a
   remainder of any rounding mode by a nonzero ground [m'] (each [a - m' * q]
   for an integer [q], so congruent to [a] modulo [m']), each of which turns
   [m] into [gcd(m, |m'|)] (congruence modulo [m'] gives it modulo every
   divisor).  Nesting is allowed.  [c] is not reduced. *)
let rec shift_of x t =
  let add c = Option.map ~f:(fun (c', m) -> (Z.add c c', m)) in
  let modulo m' = Option.map ~f:(fun (c, m) -> (c, Z.gcd m m')) in
  match t with
  | Term.Var (y, T_int.SInt, _) when Ident.tvar_equal x y -> Some (Z.zero, Z.zero)
  | Term.FunApp (T_int.Add, [ a; b ], _) -> (
      match (int_const a, int_const b) with
      | Some c, _ -> add c (shift_of x b)
      | _, Some c -> add c (shift_of x a)
      | None, None -> (
          match (multiple_of a, multiple_of b) with
          | _, Some m' -> modulo m' (shift_of x a)
          | Some m', _ -> modulo m' (shift_of x b)
          | None, None -> None))
  | Term.FunApp (T_int.Sub, [ a; b ], _) -> (
      match int_const b with
      | Some c -> add (Z.neg c) (shift_of x a)
      | None -> Option.bind (multiple_of b) ~f:(fun m' -> modulo m' (shift_of x a)))
  | Term.FunApp (T_int.Rem _, [ a; d ], _) -> (
      match int_const d with
      | Some m' when not (Z.equal m' Z.zero) -> modulo (Z.abs m') (shift_of x a)
      | _ -> None)
  | _ -> None

(* a counter found for one depth's question: the predicates it covers (a
   strongly connected part of the spine's call graph), per predicate its
   position, its modulus ([0]: exact), the increments seen, and per step and
   predicate the occurrence numbers of the calls inside the part whose
   increment is [0] *)
type counter = {
  cpreds : Ident.pvar list;
  cpos : (Ident.pvar, int) Hashtbl.t;
  cmod : Z.t;
  cshifts : Z.t list;
  czero : (int * Ident.pvar, int list) Hashtbl.t;
}

(* [search ?from ~id ~print received]: a replayed lasso, or the reason none
   was found within the depths and the budget.

   With [~from:(p, vals, wrap)] the path starts at the configuration
   [(p, vals)] instead of at the query: step 0 is that configuration, and the
   candidate handed to the replay is [wrap nodes], where [nodes] is the
   path's tree from that configuration on; [wrap] must put a stem in front of
   it that leads from the query to [(p, vals)] (the caller's: a deterministic
   simulation reaches a configuration cheaply where this search, starting at
   the query, needs one copy of every reachable body per step of the stem).
   The replay checks the whole candidate, stem included, so a wrong stem is
   rejected and never trusted.  [p] must be a spine predicate.

   [?budget_s] (default [budget_s], the certificate step's) bounds the
   search's wall time as described at [budget_s]; [Float.infinity] leaves it
   bounded by the depths and [max_formula_nodes] only (a search raced beside
   the solver, which ends with the race).  [?max_depth] asks only the
   depths up to it (all of [depths] when absent).

   [?relax_ranges] (default [false]): each question is asked as
   [relax_ranges_of] makes it, the range of an array drawn in a range stated
   only at the indices the question reads, and the values of a model are read
   through [wrap_value] for every array so relaxed.  An unsatisfiable relaxed
   question says the question is unsatisfiable, so no depth is skipped that
   has a lasso; a lasso found is still handed out only after the replay.

   [?too_large] is set when a depth's question was over [max_formula_nodes]
   and so not asked (the depths below it that fit were asked instead): the
   search ended on the size of the question, not on its answers, and a
   smaller encoding of the same problem may still find a lasso. *)
let search ?from ?(budget_s = budget_s) ?max_depth ?(relax_ranges = false)
    ?(too_large = ref false) ~id ~print (received : MuCLP.Problem.t) =
  let too_large_seen = too_large in
  let depths =
    match max_depth with
    | None -> depths
    | Some m -> List.filter depths ~f:(fun k -> k <= m)
  in
  let start = Core_unix.gettimeofday () in
  let spine = spine received in
  let bad_start =
    match from with
    | Some (p, _, _) when not (Hash_set.mem spine p) -> Some p
    | _ -> None
  in
  let spine_preds =
    List.filter received.preds ~f:(fun (q : MuCLP.Pred.t) -> Hash_set.mem spine q.name)
  in
  let ids =
    List.mapi spine_preds ~f:(fun i (q : MuCLP.Pred.t) -> (q.name, i))
    |> Map.Poly.of_alist_exn
  in
  let id_of q = Map.Poly.find_exn ids q in
  let fenv = LogicOld.get_fenv () in
  let ask phis =
    (* a conjunct that is the constant [false] (the back edge, when the
       counter lemma rules out every disjunct) answers without a Z3 call *)
    if List.exists phis ~f:Formula.is_false then `Unsat
    else
    let phis, relaxed =
      if relax_ranges then relax_ranges_of phis else (phis, Map.Poly.empty)
    in
    if not (Map.Poly.is_empty relaxed) then (
      Common.PhaseTime.event "lasso-path-ranges-at-reads";
      print
      @@ lazy
           (sprintf
              "lasso path: %d drawn arrays asked with their range at the read \
               indices"
              (Map.Poly.length relaxed)));
    let phi = Formula.and_of phis in
    if Z3Smt.Z3interface.may_not_return phi then `Unknown "may not return"
    else
      try
        match
          Z3Smt.Z3interface.check_sat ~id ~timeout:(Some query_timeout_ms) fenv
            [ phi ]
        with
        | `Sat model -> `Sat (model, relaxed)
        | `Unsat -> `Unsat
        | `Timeout -> `Unknown "timeout"
        | `Unknown r -> `Unknown r
      with exn_ when not (Common.Timer.is_async exn_) ->
        `Unknown (Exn.to_string exn_)
  in
  (* the step variables: location, choice, and per predicate its arguments *)
  let loc i = Term.mk_var (Ident.Tvar (sprintf "lp_loc_%d" i)) T_int.SInt in
  let ch i = Term.mk_var (Ident.Tvar (sprintf "lp_ch_%d" i)) T_int.SInt in
  let arg_vars i (q : MuCLP.Pred.t) =
    List.mapi q.args ~f:(fun m (_, s) ->
        Term.mk_var
          (Ident.Tvar (sprintf "lp_a_%d_%d_%d" i (id_of q.name) m))
          s)
  in
  let at i q = Formula.eq (loc i) (T_int.from_int (id_of q)) in
  let args_eq ts us = Formula.and_of (List.map2_exn ts us ~f:Formula.eq) in
  (* the query: its binders, occurrences and its reading *)
  let qch = Term.mk_var (Ident.Tvar "lp_qch") T_int.SInt in
  let qbinders, qoccs, qphi, qphi_true =
    match from with
    | Some _ -> ([], [], Formula.mk_false (), Formula.mk_true ())
    | None -> encode received spine ~ch:qch Map.Poly.empty received.query
  in
  let qspine =
    List.filter_map qoccs ~f:(fun o ->
        match o.oread with `Spine n -> Some (n, o) | `Summary _ -> None)
  in
  (* the predicates a step can be at: forward reachability from the query *)
  let succs =
    List.map spine_preds ~f:(fun (q : MuCLP.Pred.t) ->
        ( q.name,
          List.filter (Set.to_list (Formula.pvs_of q.body)) ~f:(Hash_set.mem spine) ))
    |> Map.Poly.of_alist_exn
  in
  (* the predicates reachable at step [i], memoised (the sets grow) *)
  let reach = Hashtbl.Poly.create () in
  let rec reach_list i =
    match Hashtbl.Poly.find reach i with
    | Some r -> r
    | None ->
        let r =
          if i = 0 then
            match from with
            | Some (p, _, _) -> [ p ]
            | None ->
                List.dedup_and_sort ~compare:Ident.pvar_compare
                  (List.map qspine ~f:(fun (_, o) -> o.opred))
          else
            let prev = reach_list (i - 1) in
            List.dedup_and_sort ~compare:Ident.pvar_compare
              (prev @ List.concat_map prev ~f:(Map.Poly.find_exn succs))
        in
        Hashtbl.Poly.set reach ~key:i ~data:r;
        r
  in
  let reachable i q = List.mem (reach_list i) q ~equal:Ident.pvar_equal in
  (* step [i]'s encoding, cached: every predicate reachable at step [i] *)
  let cache = Hashtbl.Poly.create () in
  let step i =
    match Hashtbl.Poly.find cache i with
    | Some s -> s
    | None ->
        let ps = reach_list i in
        let s =
          List.map ps ~f:(fun qn ->
              let q = Option.value_exn (V.find_pred received qn) in
              let args = arg_vars i q in
              let sub =
                Map.Poly.of_alist_exn
                @@ List.map2_exn q.args args ~f:(fun (x, _) t -> (x, t))
              in
              let binders, occs, phi, phi_true =
                encode received spine ~ch:(ch i) sub q.body
              in
              ({ pred = q; args; sbinders = binders; soccs = occs }, phi, phi_true))
        in
        Hashtbl.Poly.set cache ~key:i ~data:s;
        s
  in
  (* the transition of step [i] into the configuration [next q ts] *)
  let transition i ~next =
    let s = step i in
    Formula.and_of
      [
        Formula.or_of (List.map s ~f:(fun (sp, _, _) -> at i sp.pred.name));
        Formula.and_of
        @@ List.map s ~f:(fun (sp, phi, phi_true) ->
            let spines =
              List.filter_map sp.soccs ~f:(fun o ->
                  match o.oread with `Spine n -> Some (n, o) | `Summary _ -> None)
            in
            Formula.mk_imply (at i sp.pred.name)
              (Formula.and_of
                 [
                   Formula.mk_neg phi;
                   phi_true;
                   Formula.or_of
                     (List.map spines ~f:(fun (n, _) ->
                          Formula.eq (ch i) (T_int.from_int n)));
                   Formula.and_of
                     (List.map spines ~f:(fun (n, o) ->
                          Formula.mk_imply
                            (Formula.eq (ch i) (T_int.from_int n))
                            (next o.opred o.oargs)));
                 ]));
      ]
  in
  let next_at j q ts =
    match V.find_pred received q with
    | Some qd when reachable j q ->
        Formula.and_of [ at j q; args_eq (arg_vars j qd) ts ]
    | _ -> Formula.mk_false ()
  in
  (* [mu i]: a least fixpoint is visited at one of the steps [i..k-1]
     (a Boolean of its own per step, defined by a chain of equivalences, so
     the back edge's condition stays linear in the depth) *)
  let mu i = Formula.of_bool_var (Ident.Tvar (sprintf "lp_mu_%d" i)) in
  let is_mu i =
    Formula.or_of
      (List.filter_map (reach_list i) ~f:(fun p ->
           match V.find_pred received p with
           | Some pd when Stdlib.( = ) pd.kind Predicate.Mu -> Some (at i p)
           | _ -> None))
  in
  (* ---- the counter lemma (see [shift_of]) ----

     [parts]: the strongly connected parts of the spine's call graph that
     hold a call (a round of a lasso, the steps [j..k-1] with the back edge,
     is a cycle of that graph and so lies inside one of them) *)
  let parts =
    let reach_from p =
      let seen = Hash_set.Poly.create () in
      let rec go q =
        List.iter (Map.Poly.find_exn succs q) ~f:(fun r ->
            if not (Hash_set.mem seen r) then (
              Hash_set.add seen r;
              go r))
      in
      go p;
      seen
    in
    let rs =
      List.map spine_preds ~f:(fun (q : MuCLP.Pred.t) -> (q.name, reach_from q.name))
      |> Map.Poly.of_alist_exn
    in
    let calls p q = Hash_set.mem (Map.Poly.find_exn rs p) q in
    let placed = Hash_set.Poly.create () in
    List.filter_map spine_preds ~f:(fun (q : MuCLP.Pred.t) ->
        if Hash_set.mem placed q.name || not (calls q.name q.name) then None
        else
          let part =
            List.filter_map spine_preds ~f:(fun (r : MuCLP.Pred.t) ->
                if calls q.name r.name && calls r.name q.name then Some r.name
                else None)
          in
          List.iter part ~f:(Hash_set.add placed);
          Some part)
  in
  let spine_occs (sp : step_pred) =
    List.filter_map sp.soccs ~f:(fun o ->
        match o.oread with `Spine n -> Some (n, o) | `Summary _ -> None)
  in
  let enc_at i p =
    List.find_map (step i) ~f:(fun (sp, _, _) ->
        if Ident.pvar_equal sp.pred.name p then Some sp else None)
  in
  let int_positions (sp : step_pred) =
    List.filter_mapi sp.pred.args ~f:(fun m (_, s) ->
        match s with T_int.SInt -> Some m | _ -> None)
  in
  let formal (sp : step_pred) m =
    match List.nth_exn sp.args m with
    | Term.Var (x, _, _) -> x
    | _ -> raise (Unreadable "an argument term")
  in
  (* [counter_of k part]: a counter of [part] valid for the question of depth
     [k], or [None].  Positions are chosen on step [k - 1]'s encoding (its
     predicates include those of every earlier step, the reachable sets only
     grow), greedily from each integer position of the part's first
     predicate there; a choice is accepted only when, at EVERY step
     [i < k], every call from a covered predicate to a covered one passes its
     callee's position a term [shift_of] reads as the caller's position plus
     [c], the increments reduced to [(-M/2, M/2]] modulo [M = gcd] of the
     moduli all have one sign, one is nonzero, and [M = 0] or
     [k * max |c| < M].  The covered predicates are those of [part] present
     at step [k - 1] and reached from the seed; a call from a covered
     predicate to an uncovered one has no increment and is never a
     zero-increment call. *)
  let counter_of k part =
    let present = List.filter part ~f:(fun p -> Option.is_some (enc_at (k - 1) p)) in
    let try_seed p0 m0 =
      let pos = Hashtbl.Poly.create () in
      Hashtbl.Poly.set pos ~key:p0 ~data:m0;
      let in_part q = List.mem present q ~equal:Ident.pvar_equal in
      let rec visit p =
        let sp = Option.value_exn (enc_at (k - 1) p) in
        let x = formal sp (Hashtbl.Poly.find_exn pos p) in
        List.for_all (spine_occs sp) ~f:(fun (_, o) ->
            if not (in_part o.opred) then true
            else
              let ok m' = Option.is_some (shift_of x (List.nth_exn o.oargs m')) in
              match Hashtbl.Poly.find pos o.opred with
              | Some m' -> ok m'
              | None -> (
                  match
                    List.find (int_positions (Option.value_exn (enc_at (k - 1) o.opred))) ~f:ok
                  with
                  | None -> false
                  | Some m' ->
                      Hashtbl.Poly.set pos ~key:o.opred ~data:m';
                      visit o.opred))
      in
      if not (visit p0) then None
      else
        (* every step's calls inside the covered part, with their shifts *)
        let covered q = Hashtbl.Poly.mem pos q in
        let shifts =
          List.concat_map (List.init k ~f:Fn.id) ~f:(fun i ->
              List.concat_map (step i) ~f:(fun (sp, _, _) ->
                  if not (covered sp.pred.name) then []
                  else
                    let x = formal sp (Hashtbl.Poly.find_exn pos sp.pred.name) in
                    List.filter_map (spine_occs sp) ~f:(fun (n, o) ->
                        match Hashtbl.Poly.find pos o.opred with
                        | None -> None
                        | Some m' ->
                            Some
                              ( (i, sp.pred.name, n),
                                shift_of x (List.nth_exn o.oargs m') ))))
        in
        if List.is_empty shifts || List.exists shifts ~f:(fun (_, s) -> Option.is_none s)
        then None
        else
          let shifts = List.map shifts ~f:(fun (key, s) -> (key, Option.value_exn s)) in
          let m = List.fold shifts ~init:Z.zero ~f:(fun m (_, (_, m')) -> Z.gcd m m') in
          let norm c =
            if Z.equal m Z.zero then c
            else
              let r = Z.erem c m in
              if Z.gt (Z.mul (Z.of_int 2) r) m then Z.sub r m else r
          in
          let shifts = List.map shifts ~f:(fun (key, (c, _)) -> (key, norm c)) in
          let cs = List.map shifts ~f:snd in
          let maxabs = List.fold cs ~init:Z.zero ~f:(fun a c -> Z.max a (Z.abs c)) in
          if Z.equal maxabs Z.zero
             || not
                  (List.for_all cs ~f:(fun c -> Z.geq c Z.zero)
                  || List.for_all cs ~f:(fun c -> Z.leq c Z.zero))
             || not (Z.equal m Z.zero || Z.lt (Z.mul (Z.of_int k) maxabs) m)
          then None
          else
            let czero = Hashtbl.Poly.create () in
            List.iter shifts ~f:(fun ((i, p, n), c) ->
                Hashtbl.Poly.update czero (i, p) ~f:(fun ns ->
                    let ns = Option.value ns ~default:[] in
                    if Z.equal c Z.zero then n :: ns else ns));
            Some
              {
                cpreds = Hashtbl.Poly.keys pos;
                cpos = pos;
                cmod = m;
                cshifts = List.dedup_and_sort ~compare:Z.compare cs;
                czero;
              }
    in
    match present with
    | [] -> None
    | p0 :: _ ->
        let sp0 = Option.value_exn (enc_at (k - 1) p0) in
        List.find_map (int_positions sp0) ~f:(try_seed p0)
  in
  (* [counter_lemma k]: the counters of the question of depth [k] (with an
     index each), their definitions, and per back-edge disjunct [j] either
     [None], when the disjunct is false by the lemma alone (some counter's
     part holds every predicate reachable at each step [j..k-1] and at one of
     them no covered predicate has a zero-increment call), or the conjuncts
     to add to it.  With [cs_i] "every step [i..k-1] is at a covered
     predicate" and [cz_i] "every step [i..k-1] takes a zero-increment call",
     each a chain of fresh Booleans defined by equivalences (so the lemma
     stays linear in [k], as the least-fixpoint chain does), disjunct [j]
     gains [cs_j => cz_j].

     Why it is implied (the lemma's proof, for one counter of modulus [M],
     positions [m_P]).  Let a model satisfy the steps, the back edge's
     disjunct [j] and [cs_j]: every step [i] in [j..k-1] is at a covered
     predicate.  For [i < k - 1] step [i + 1] is at the callee of step [i]'s
     chosen call, so that call is inside the covered part; for [i = k - 1]
     the callee is the location of step [k], which the back edge equates with
     step [j]'s, covered too.  So each step's chosen call has an increment
     [c_i], and the step's transition gives [g_{i+1} = g_i + c_i (mod M)]
     with [g_i] the argument at the position of step [i]'s predicate.  The
     back edge gives [g_k = g_j], so [sum_{i=j}^{k-1} c_i = 0 (mod M)].  The
     [c_i] have one sign and [|sum| <= k * max |c| < M] (or [M = 0]), so the
     sum is [0], hence every [c_i = 0]: [cz_j] holds.  The definitions of the
     fresh Booleans are equivalences, so every model of the question extends
     to one of the question with the lemma, and a model of the latter
     restricts to one of the former: the answer, and the candidate read from
     a model, are those of the question alone. *)
  let counter_lemma k =
    let counters =
      List.filter_mapi parts ~f:(fun s part ->
          Option.map (counter_of k part) ~f:(fun c -> (s, c)))
    in
    let covered (c : counter) p = Hashtbl.Poly.mem c.cpos p in
    let zeros (c : counter) i p =
      Option.value (Hashtbl.Poly.find c.czero (i, p)) ~default:[]
    in
    let inside c i = List.filter (reach_list i) ~f:(covered c) in
    let all_inside c i = List.length (inside c i) = List.length (reach_list i) in
    let no_zero c i = List.for_all (inside c i) ~f:(fun p -> List.is_empty (zeros c i p)) in
    let cs s i = Formula.of_bool_var (Ident.Tvar (sprintf "lp_cs_%d_%d" s i)) in
    let cz s i = Formula.of_bool_var (Ident.Tvar (sprintf "lp_cz_%d_%d" s i)) in
    let defs =
      List.concat_map counters ~f:(fun (s, c) ->
          List.concat_map (List.init k ~f:Fn.id) ~f:(fun i ->
              let at_c =
                if all_inside c i then Formula.mk_true ()
                else Formula.or_of (List.map (inside c i) ~f:(at i))
              in
              let zero_c =
                Formula.or_of
                  (List.filter_map (inside c i) ~f:(fun p ->
                       match zeros c i p with
                       | [] -> None
                       | ns ->
                           Some
                             (Formula.and_of
                                [
                                  at i p;
                                  Formula.or_of
                                    (List.map ns ~f:(fun n ->
                                         Formula.eq (ch i) (T_int.from_int n)));
                                ])))
              in
              let rest f = if i = k - 1 then Formula.mk_true () else f s (i + 1) in
              [
                Formula.mk_iff (cs s i) (Formula.and_of [ at_c; rest cs ]);
                Formula.mk_iff (cz s i) (Formula.and_of [ zero_c; rest cz ]);
              ]))
    in
    let disjunct j =
      if
        List.exists counters ~f:(fun (_, c) ->
            List.for_all (List.range j k) ~f:(all_inside c)
            && List.exists (List.range j k) ~f:(no_zero c))
      then None
      else
        Some
          (List.map counters ~f:(fun (s, _) -> Formula.mk_imply (cs s j) (cz s j)))
    in
    (counters, defs, disjunct)
  in
  (* the question of depth [k]: steps 0..k-1 each falsified into the next,
     and the configuration [k] the last one reaches equal to that of some
     step [j] with a least fixpoint among the steps [j..k-1]; with the
     counter lemma of [counter_lemma] *)
  let question k =
    let query_part =
      match from with
      | Some (p, vals, _) ->
          next_at 0 p (List.map vals ~f:V.term_of_value)
      | None ->
      Formula.and_of
        [
          Formula.mk_neg qphi;
          qphi_true;
          Formula.or_of
            (List.map qspine ~f:(fun (n, _) -> Formula.eq qch (T_int.from_int n)));
          Formula.and_of
            (List.map qspine ~f:(fun (n, o) ->
                 Formula.mk_imply
                   (Formula.eq qch (T_int.from_int n))
                   (next_at 0 o.opred o.oargs)));
        ]
    in
    let steps = List.init k ~f:(fun i -> transition i ~next:(next_at (i + 1))) in
    let mus =
      Formula.mk_iff (mu (k - 1)) (is_mu (k - 1))
      :: List.init (k - 1) ~f:(fun i ->
          Formula.mk_iff (mu i) (Formula.mk_or (is_mu i) (mu (i + 1))))
    in
    let counters, cdefs, cdisj = counter_lemma k in
    let dropped = ref 0 in
    let back =
      Formula.or_of
        (List.init k ~f:(fun j ->
             match cdisj j with
             | None ->
                 incr dropped;
                 Formula.mk_false ()
             | Some lemma ->
                 Formula.and_of
                   ((mu j :: Formula.eq (loc k) (loc j)
                    :: List.filter_map (reach_list j) ~f:(fun p ->
                        match V.find_pred received p with
                        | Some pd when reachable k p ->
                            Some
                              (Formula.mk_imply (at j p)
                                 (args_eq (arg_vars k pd) (arg_vars j pd)))
                        | _ -> None))
                   @ lemma)))
    in
    (match counters with
    | [] -> print @@ lazy (sprintf "lasso-counter: none (depth %d)" k)
    | _ ->
        Common.PhaseTime.event "lasso-counter-found";
        List.iter counters ~f:(fun (_, (c : counter)) ->
            print
            @@ lazy
                 (sprintf
                    "lasso-counter: found M=%s c={%s} on %d predicates (depth %d, \
                     %d of %d back-edge disjuncts false by the lemma)"
                    (Z.to_string c.cmod)
                    (String.concat ~sep:"," (List.map c.cshifts ~f:Z.to_string))
                    (List.length c.cpreds) k !dropped k)));
    (query_part :: steps) @ mus @ cdefs @ [ back ]
  in
  (* reading a model *)
  let read (model, relaxed) k =
    let tbl = Hashtbl.Poly.create () in
    List.iter model ~f:(fun ((x, _), t) ->
        Option.iter t ~f:(fun t -> Hashtbl.Poly.set tbl ~key:(Ident.name_of_tvar x) ~data:t));
    let eval_model t s =
      try Some (Evaluator.eval_term t)
      with exn_ when not (Common.Timer.is_async exn_) -> any_value s
    in
    let value_of x s =
      match Hashtbl.Poly.find tbl (Ident.name_of_tvar x) with
      | Some t -> (
          let v = eval_model t s in
          (* an array whose range was asked only at the read indices: its
             cells mapped into the range (see [relax_ranges_of]) *)
          match Map.Poly.find relaxed (Ident.name_of_tvar x) with
          | Some r ->
              let w = Option.map v ~f:(wrap_value r) in
              print
              @@ lazy
                   (sprintf "lasso path: relaxed %s: model %s, wrapped %s"
                      (Ident.name_of_tvar x)
                      (Option.value_map v ~default:"-" ~f:Value.str_of)
                      (Option.value_map w ~default:"-" ~f:Value.str_of));
              w
          | None -> v)
      | None -> any_value s
    in
    let ivalue_of t =
      match t with
      | Term.Var (x, s, _) -> (
          match value_of x s with Some (Value.Int n) -> Some (Z.to_int n) | _ -> None)
      | _ -> None
    in
    let bmap bs =
      Map.Poly.of_alist_reduce ~f:(fun a _ -> a)
      @@ List.filter_map bs ~f:(fun (x, x', s) ->
          Option.map (value_of x' s) ~f:(fun v -> (x, v)))
    in
    let env_of bs =
      Map.Poly.of_alist_reduce ~f:(fun a _ -> a)
      @@ List.filter_map bs ~f:(fun (_, x', s) ->
          Option.map (value_of x' s) ~f:(fun v -> (x', v)))
    in
    (* the obligations of an occurrence list: summary applications read false *)
    let obligations env occs =
      List.filter_map occs ~f:(fun o ->
          match o.oread with
          | `Summary d -> (
              match value_of d T_bool.SBool with
              | Some (Value.Bool true) -> (
                  try Some (o, List.map o.oargs ~f:(Evaluator.eval_term ~env))
                  with exn_ when not (Common.Timer.is_async exn_) -> None)
              | _ -> None)
          | `Spine _ -> None)
    in
    (* With arrays relaxed, the arguments of step [i + 1] are not read from
       the model but computed from step [i]: its chosen occurrence's argument
       terms evaluated at its values and its (wrapped) binders.  The relaxed
       question equates the next step's argument with the relaxed array where
       the original passed the lambda over it, so the model gives that
       argument the array's raw value, which differs from the wrapped one at
       the cells no read constrains (a default of 1789 against a wrapped 253
       for a drawn byte array), and so would every array computed from it
       later; the replay evaluates each step from its parent and rejected
       every such candidate.  Computing forward gives the values the replay
       computes, so only the model's choices (locations, branches, binders)
       are taken from it.  An occurrence whose arguments cannot be evaluated
       falls back to the model's values (the replay then decides). *)
    let forward prev sp =
      if Map.Poly.is_empty relaxed then None
      else
        Option.bind prev ~f:(fun (psp, penv, pch) ->
            List.find_map psp.soccs ~f:(fun o ->
                match o.oread with
                | `Spine n
                  when n = pch && Ident.pvar_equal o.opred sp.pred.name -> (
                    try Some (List.map o.oargs ~f:(V.eval_term penv))
                    with exn_ when not (Common.Timer.is_async exn_) -> None)
                | _ -> None))
    in
    let steps =
      List.folding_map (List.init k ~f:Fn.id) ~init:None ~f:(fun prev i ->
          match ivalue_of (loc i) with
          | None -> raise (Unreadable (sprintf "step %d has no location" i))
          | Some l ->
              let sp, _, _ =
                List.find_exn (step i) ~f:(fun (sp, _, _) -> id_of sp.pred.name = l)
              in
              let vals =
                match forward prev sp with
                | Some vals -> vals
                | None ->
                    List.map2_exn sp.args sp.pred.args ~f:(fun t (_, s) ->
                        match t with
                        | Term.Var (x, _, _) -> (
                            match value_of x s with
                            | Some v -> v
                            | None -> raise (Unreadable "an argument without a value"))
                        | _ -> raise (Unreadable "an argument term"))
              in
              let env =
                Map.Poly.merge_skewed (env_of sp.sbinders)
                  (Map.Poly.of_alist_exn
                  @@ List.map2_exn sp.args vals ~f:(fun t v ->
                      match t with Term.Var (x, _, _) -> (x, v) | _ -> assert false))
                  ~combine:(fun ~key:_ a _ -> a)
              in
              let next =
                Option.map (ivalue_of (ch i)) ~f:(fun c -> (sp, env, c))
              in
              (next, (sp, vals, bmap sp.sbinders, obligations env sp.soccs)))
    in
    let qenv = env_of qbinders in
    (steps, bmap qbinders, obligations qenv qoccs)
  in
  (* a finite refutation tree of one summary application at ground values *)
  let subtree_cache = Hashtbl.Poly.create () in
  let elapsed () = Core_unix.gettimeofday () -. start in
  let subtree (o : occ) vals =
    let key = (Ident.name_of_pvar o.opred, List.map vals ~f:Value.str_of) in
    match Hashtbl.Poly.find subtree_cache key with
    | Some r -> r
    | None when Float.(elapsed () > budget_s) -> None
    | None ->
        let q =
          Formula.mk_atom
            (Atom.mk_app
               (Predicate.Var (o.opred, o.osorts))
               (List.map vals ~f:V.term_of_value))
        in
        let sub = MuCLP.Problem.make received.preds q in
        let r =
          match
            V.search ~id ~print ~max_depth:subtree_max_depth sub (Hashtbl.Poly.create ())
          with
          | Some { roots = [ c ]; _ } when Ident.pvar_equal c.cpred o.opred -> Some c
          | _ -> None
        in
        Hashtbl.Poly.set subtree_cache ~key ~data:r;
        r
  in
  let build (steps, qb, qobl) =
    (* returns the candidate or the first obligation that failed *)
    let failed = ref None in
    let kids obl =
      List.filter_map obl ~f:(fun (o, vals) ->
          match subtree o vals with
          | Some c -> Some c
          | None ->
              if Option.is_none !failed then failed := Some (o, vals);
              None)
    in
    let rec node = function
      | [] -> []
      | (sp, vals, binders, obl) :: rest ->
          let ks = kids obl in
          [ V.{ cpred = sp.pred.name; cvals = vals; binders; children = ks @ node rest } ]
    in
    match from with
    | Some (_, _, wrap) ->
        (* no query part: [qobl] is empty *)
        let nodes = node steps in
        (wrap nodes, !failed)
    | None ->
        let roots = kids qobl @ node steps in
        (V.{ qbinders = qb; roots }, !failed)
  in
  let rec deepen ?(prev = 0) last_why = function
    | [] -> Error last_why
    | k :: rest ->
        if Float.(elapsed () > budget_s) then
          Error (sprintf "%s; the budget of %.0f s ran out before depth %d" last_why budget_s k)
        else
          let base = question k in
          let size = List.sum (module Int) base ~f:Formula.ast_size in
          if size > max_formula_nodes then (
            let why_large =
              sprintf "%s; depth %d: the question is too large (%d nodes)" last_why k size
            in
            too_large_seen := true;
            (* the depths between the last one asked, [prev], and [k]: the
               doubling argument covers them only through [k]'s question (a
               lasso of stem plus round [s + p <= k] shows at [k]), and that
               question is not asked, so a lasso with [prev < s + p < k]
               would be missed.  The largest of them whose question fits
               shows every such lasso with [s + p] up to it, by the same
               argument.  It is found by bisection: a question's size does
               not decrease with its depth (one more step, and the step sets
               only grow).  (A loop whose round takes two steps, a location
               split into a guard and an update, has its smallest lasso at
               depth 3 and none at 2, and its depth-4 question can be just
               over the cap.) *)
            let size_of k' =
              let n = List.sum (module Int) (question k') ~f:Formula.ast_size in
              print
              @@ lazy
                   (sprintf "lasso path: depth %d too large; skipped depth %d: %d nodes" k
                      k' n);
              n
            in
            let rec largest lo hi =
              (* [lo] fits or is [prev], [hi] is over the cap *)
              if hi - lo <= 1 then lo
              else
                let mid = (lo + hi) / 2 in
                if size_of mid > max_formula_nodes then largest lo mid
                else largest mid hi
            in
            let k' = largest prev k in
            if k' <= prev then Error why_large
            else (
              Common.PhaseTime.event "lasso-path-skipped-depth";
              match deepen ~prev:k' why_large [ k' ] with
              | Ok v -> Ok v
              | Error why ->
                  Error
                    (sprintf "%s; depth %d: the question is too large (%d nodes)" why k
                       size)))
          else
            let rec refine blocked n =
              if Float.(elapsed () > budget_s) then `Undecided "the budget ran out"
              else
              match ask (base @ blocked) with
              | `Unsat -> `None
              | `Unknown r -> `Undecided r
              | `Sat model -> (
                  match read model k with
                  | exception Unreadable why -> `Bad why
                  | r -> (
                      (if not (Map.Poly.is_empty (snd model)) then
                         let steps, _, _ = r in
                         List.iteri steps ~f:(fun i (sp, vals, binders, _) ->
                             if i <= 1 then
                               print
                               @@ lazy
                                    (sprintf
                                       "lasso path: step %d %s: args %s; binders %s"
                                       i
                                       (Ident.name_of_pvar sp.pred.name)
                                       (String.concat ~sep:" ; "
                                          (List.map vals ~f:Value.str_of))
                                       (String.concat ~sep:" ; "
                                          (List.map (Map.Poly.to_alist binders)
                                             ~f:(fun (x, v) ->
                                               Ident.name_of_tvar x ^ " = "
                                               ^ Value.str_of v))))));
                      let cand, failed = build r in
                      let source =
                        match from with
                        | Some _ -> "walk-lasso-path"
                        | None -> "lasso-path"
                      in
                      match V.replay_lasso ~source received cand with
                      | Ok v -> `Found v
                      | Error why -> (
                          print @@ lazy (sprintf "lasso path: depth %d: not replayed: %s" k why);
                          match failed with
                          | Some (o, vals) when n < max_refinements -> (
                              (* exclude this summary application at these
                                 values anywhere in the question *)
                              let excl =
                                Formula.and_of
                                @@ List.concat_map (List.init k ~f:Fn.id) ~f:(fun i ->
                                    List.concat_map (step i) ~f:(fun (sp, _, _) ->
                                        List.filter_map sp.soccs ~f:(fun o' ->
                                            match o'.oread with
                                            | `Summary d when Ident.pvar_equal o'.opred o.opred ->
                                                Some
                                                  (Formula.mk_imply
                                                     (Formula.and_of
                                                        [
                                                          at i sp.pred.name;
                                                          Formula.of_bool_var d;
                                                        ])
                                                     (Formula.mk_neg
                                                        (args_eq o'.oargs
                                                           (List.map vals ~f:V.term_of_value))))
                                            | _ -> None)))
                              in
                              refine (excl :: blocked) (n + 1))
                          | _ -> `Bad why)))
            in
            let r = refine [] 0 in
            print
            @@ lazy
                 (sprintf "lasso path: depth %d (%d nodes, %.1f s): %s" k size (elapsed ())
                    (match r with
                    | `Found _ -> "found"
                    | `None -> "none"
                    | `Undecided r -> "undecided: " ^ r
                    | `Bad why -> "candidate rejected: " ^ why));
            match r with
            | `Found v ->
                Common.PhaseTime.event (sprintf "lasso-path-found-depth-%d" k);
                Ok v
            | `None -> deepen ~prev:k (sprintf "none up to depth %d" k) rest
            | `Undecided r -> deepen ~prev:k (sprintf "depth %d undecided (%s)" k r) rest
            | `Bad why -> deepen ~prev:k (sprintf "depth %d: %s" k why) rest
  in
  match bad_start with
  | Some p ->
      Error
        (sprintf "the start %s is not a spine predicate" (Ident.name_of_pvar p))
  | None -> (
      try deepen "no depth asked" depths
      with Unreadable why -> Error ("the problem's shape: " ^ why))
