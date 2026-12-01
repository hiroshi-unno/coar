(* The candidate atoms a muCLP input declared for its predicates
   ([MuCLP.Pred.t]'s [candidates]), read as the declared candidate atoms of
   the unknowns the reduction makes of those predicates
   ([PCSP.Params.candidate_atoms]), where the constraint solver's Houdini
   pre-pass and qualifier generator read them.

   They are hints: nothing asserts them, so no answer depends on them, and
   every use the constraint solver makes of one is checked against the clauses
   like any other candidate.  A declared invariant of a greatest fixpoint [P]
   is in particular a candidate for the unknown [U_<P>_] of the primal: a
   solution of the primal is a post-fixpoint of [P]'s equation, so the
   unknown's solutions are exactly the inductive invariants the atom may be a
   conjunct of.  The dual's unknowns stand for the complement of a predicate,
   for which an invariant is not a candidate, so only the primal reads them.

   The atoms are kept by the NAMES of a predicate's parameters, which the
   muCLP optimizer's argument removals keep, and read on the problem the
   reduction receives, before it renames every parameter apart: an atom whose
   free variables are all parameters still present is carried, over the
   predicate's parameter list as it is then, and one that mentions a removed
   parameter is not carried (and is returned, so that the caller can say so).
   The reduction keeps a greatest fixpoint's parameters as its unknown's, in
   order; a least fixpoint's unknown gains arguments, so the caller keeps only
   the entries whose unknown has exactly the entry's sorts. *)
open Core
open Common.Ext
open Ast
open Ast.LogicOld

(* [of_muclp muclp]: per predicate of [muclp] with declared atoms, the entry
   for the unknown the reduction names after it ([U_<name>_]): the
   predicate's parameters and the atoms over them alone; and the atoms that
   mention anything else, by predicate.  Guarantees: every entry's atoms
   mention only its parameters; no entry is empty. *)
let of_muclp (muclp : MuCLP.Problem.t) :
    (Ident.tvar, PCSP.Params.candidate_atoms) Map.Poly.t
    * (Ident.pvar * Formula.t list) list =
  List.fold muclp.preds ~init:(Map.Poly.empty, [])
    ~f:(fun (entries, lost) (q : MuCLP.Pred.t) ->
      if List.is_empty q.candidates then (entries, lost)
      else
        let params = Set.Poly.of_list (List.map q.args ~f:fst) in
        let kept, dropped =
          List.partition_tf q.candidates ~f:(fun phi ->
              Set.is_subset (Formula.tvs_of phi) ~of_:params)
        in
        let lost = if List.is_empty dropped then lost else (q.name, dropped) :: lost in
        if List.is_empty kept then (entries, lost)
        else
          ( Map.Poly.set entries
              ~key:(Ident.pvar_to_tvar (Ident.uninterp_pvar q.name))
              ~data:(q.args, kept),
            lost ))

(* Reading a predicate body for generated candidates.

   [body_literals body]: the literals of [body] as written (an atom and the
   negations directly above it), in order, each with the variables bound
   above it ([Some s] a quantified variable of sort [s], [None] a let-bound
   one) and the polarity of its atom: [`Neg] where the atom is a hypothesis
   (under one negation or on the left of an implication), [`Pos] where it is
   a conclusion, [`Both] under an equivalence.  Predicate applications are
   literals too. *)
let flip = function `Pos -> `Neg | `Neg -> `Pos | `Both -> `Both

let rec walk bound pol acc = function
  | Formula.Atom (atm, _) -> (bound, atm, false, pol) :: acc
  | Formula.UnaryOp (Formula.Not, Formula.Atom (atm, _), _) ->
      (bound, atm, true, flip pol) :: acc
  | Formula.UnaryOp (Formula.Not, phi, _) -> walk bound (flip pol) acc phi
  | Formula.BinaryOp (Formula.Imply, phi1, phi2, _) ->
      walk bound pol (walk bound (flip pol) acc phi1) phi2
  | Formula.BinaryOp ((Formula.Iff | Formula.Xor), phi1, phi2, _) ->
      walk bound `Both (walk bound `Both acc phi1) phi2
  | Formula.BinaryOp (_, phi1, phi2, _) ->
      walk bound pol (walk bound pol acc phi1) phi2
  | Formula.Bind (_, senv, body, _) ->
      walk
        (List.fold senv ~init:bound ~f:(fun m (x, s) ->
             Map.Poly.set m ~key:x ~data:(Some s)))
        pol acc body
  | Formula.LetFormula (x, _, _, body, _) ->
      walk (Map.Poly.set bound ~key:x ~data:None) pol acc body
  | Formula.LetRec _ -> acc

let body_literals body = List.rev (walk Map.Poly.empty `Pos [] body)

(* an index: an integer variable bound in the body *)
let is_index bound x =
  match Map.Poly.find bound x with
  | Some (Some s) -> Term.is_int_sort s
  | _ -> false

(* the sort of [x] if it is a parameter (in [params]) not shadowed in [bound] *)
let param_sort params bound x =
  if Map.Poly.mem bound x then None else Map.Poly.find params x

(* every occurrence of [i] in [t] is the index of a select of an array
   parameter *)
let rec only_index params bound i = function
  | Term.Var (x, _, _) -> not (Ident.tvar_equal x i)
  | Term.FunApp (T_array.ASelect _, [ Term.Var (a, _, _); Term.Var (j, _, _) ], _)
    when Ident.tvar_equal j i ->
      Option.value_map (param_sort params bound a) ~default:false
        ~f:T_array.is_sarray
  | Term.FunApp (_, ts, _) -> List.for_all ts ~f:(only_index params bound i)
  | Term.LetTerm _ -> false

let lit_formula atm neg =
  let phi = Formula.mk_atom atm in
  if neg then Formula.mk_neg phi else phi

(* the complement of a literal: the atom itself under one negation, or the
   atom [Atom.negate] gives ([=] for [<>], [<=] for [>], ...) and its
   negation where it has none *)
let complement_of atm neg =
  if neg then lit_formula atm false
  else
    match Atom.negate atm with
    | Some atm' -> Formula.mk_atom atm'
    | None -> lit_formula atm true

(* a literal as written, then its complement *)
let closure atm neg = [ lit_formula atm neg; complement_of atm neg ]

let dedup key xs =
  List.rev @@ snd
  @@ List.fold xs ~init:(Set.Poly.empty, []) ~f:(fun (seen, acc) x ->
      let k = key x in
      if Set.mem seen k then (seen, acc) else (Set.add seen k, x :: acc))

(* the cell literals of [lits], each as [(i, L)]: a literal over one index
   [i] and array parameters, [i] occurring only as the index of a [select]
   of a parameter, followed by its complement; deduplicated by the printed
   form with the index renamed to one name, in the order of the body *)
let cell_literals params lits =
  let canon = Ident.Tvar "gsd_x" in
  dedup (fun (i, phi) ->
      Formula.str_of
      @@ Formula.subst (Map.Poly.singleton i (Term.mk_var canon T_int.SInt)) phi)
  @@ List.concat_map lits ~f:(fun (bound, atm, neg, _) ->
      match atm with
      | Atom.App (Predicate.Psym _, ts, _) -> (
          let fvs = Atom.tvs_of atm in
          let idx, rest = Set.partition_tf fvs ~f:(is_index bound) in
          match Set.to_list idx with
          | [ i ]
            when Set.for_all rest ~f:(fun x ->
                     Option.value_map (param_sort params bound x)
                       ~default:false ~f:T_array.is_sarray)
                 && (not (Set.is_empty rest))
                 && List.for_all ts ~f:(only_index params bound i) ->
              List.map (closure atm neg) ~f:(fun phi -> (i, phi))
          | _ -> [])
      | _ -> [])

(* the scalar literals of [lits]: a literal over parameters only, none of
   sort array and none in [excluded], followed by its complement;
   deduplicated by printed form *)
let scalar_literals params ~excluded lits =
  dedup Formula.str_of
  @@ List.concat_map lits ~f:(fun (bound, atm, neg, _) ->
      match atm with
      | Atom.App (Predicate.Psym _, _, _) ->
          let fvs = Atom.tvs_of atm in
          if
            (not (Set.is_empty fvs))
            && Set.for_all fvs ~f:(fun x ->
                (not (Set.mem excluded x))
                && Option.value_map (param_sort params Map.Poly.empty x)
                     ~default:false ~f:(fun s -> not (T_array.is_sarray s)))
            && Set.for_all fvs ~f:(fun x -> not (Map.Poly.mem bound x))
          then closure atm neg
          else []
      | _ -> [])

(* Generated split disjunctions: for a greatest fixpoint [P(xs)] with body
   [phi], candidates of the shapes
     up(s)   = (forall i. lo <= i <= hi /\ s < i => L1(i))
               \/ (exists j. lo <= j <= hi /\ j <= s /\ L2(j)) \/ S
     down(s) = (forall i. lo <= i <= hi /\ i < s => L1(i))
               \/ (exists j. lo <= j <= hi /\ s <= j /\ L2(j)) \/ S
   for s one of p, p - 1, p + 1, where
   - an index is an integer variable bound in [phi];
   - a range (lo, hi) is read off guards [lo <= i] and [i <= hi] of one
     index [i] (or their [>=], [<], [>] forms), with [lo] and [hi] over the
     parameters only; a guard is a comparison that is a hypothesis in [phi],
     or the complement of one that is a conclusion, since MuVal's optimizer
     hands over each clause as a disjunction [i > hi \/ i < lo \/ ...];
   - a pivot [p] is an integer parameter that [phi] compares with an index
     by [=] or [<>] (the optimizer writes the guard [p = i] as [i <> p]);
   - a cell literal [L(i)] is a literal as written in [phi] (an atom and the
     negations directly above it; the polarity of the context is not
     applied) over one index [i] and array parameters, [i] occurring only as
     the index of a [select] of a parameter, or the complement of one;
   - [S] is a scalar literal as written in [phi] (over non-array parameters,
     mentioning no pivot and no variable of a range), the complement of one,
     or absent.
   The complements are there because the optimizer writes the body in
   negation normal form: a literal an invariant needs ([color[j] = 0]) may
   occur only as its complement ([0 <> color[i]]).  The complement of [A] is
   [Atom.negate A] where it exists, else [not A]; of [not A], [A].  Each
   literal is followed by its complement, then the list is deduplicated by
   its printed form (a cell with its index renamed to one name), so the
   closure at most doubles each list and keeps the order of [phi].
   Why: a universal on one side of a moving pointer, excused by a witness on
   the other side or by a flag, is the shape of token-ring invariants
   (Dijkstra, Feijen and van Gasteren's termination detection: every machine
   above the token is passive, or one at or below it is black, or the token
   is black).  No conjunction of the three disjuncts is inductive there, so
   the disjunction must be offered as one candidate, and a hypothesis space
   that keeps them apart does not reach it.
   The candidates are hints like the declared ones (nothing asserts them).
   The family is finite (every piece is read off the finite [phi]); at most
   [limit] are returned, in the order range, pivot, split (p first),
   orientation (up first), scalar (absent last), L1, L2.  [[]] for a least
   fixpoint, whose unknown the reduction extends.  The bound variables are
   named [gsd_i] and [gsd_j] (renamed apart from the parameters), so the
   result is deterministic and draws no fresh name. *)
let split_disjunctions ~limit (q : MuCLP.Pred.t) : Formula.t list =
  match q.kind with
  | Predicate.Mu | Predicate.MuOrNu -> []
  | Predicate.Nu when limit <= 0 -> []
  | Predicate.Nu ->
      let params = Map.Poly.of_alist_reduce q.args ~f:(fun s _ -> s) in
      let lits = body_literals q.body in
      let param_sort = param_sort params in
      let over_params bound t =
        Set.for_all (Term.tvs_of t) ~f:(fun x ->
            Option.is_some (param_sort bound x))
      in
      let cells = cell_literals params lits in
      let pivots =
        dedup Ident.name_of_tvar
        @@ List.filter_map lits ~f:(fun (bound, atm, _, _) ->
            match atm with
            | Atom.App
                ( Predicate.Psym (T_bool.Eq | T_bool.Neq),
                  [ Term.Var (x, _, _); Term.Var (y, _, _) ],
                  _ ) ->
                let int_param z =
                  Option.value_map (param_sort bound z) ~default:false
                    ~f:Term.is_int_sort
                in
                if int_param x && is_index bound y then Some x
                else if int_param y && is_index bound x then Some y
                else None
            | _ -> None)
      in
      (* the bounds of each index, by its name, read off its guards: a
         comparison of the index with a term over the parameters that is a
         hypothesis is a guard as it stands; one that is a conclusion is the
         complement of a guard (the optimizer writes a clause as a
         disjunction, [i > hi \/ i < lo \/ ...]), so its complement is read *)
      let complement = function
        | T_int.Leq -> Some T_int.Gt
        | T_int.Gt -> Some T_int.Leq
        | T_int.Geq -> Some T_int.Lt
        | T_int.Lt -> Some T_int.Geq
        | _ -> None
      in
      let bounds =
        List.concat_map lits ~f:(fun (bound, atm, _, pol) ->
            let one = T_int.one () in
            let side i t f =
              if is_index bound i && over_params bound t then Some (i, f t)
              else None
            in
            let read psym t1 t2 =
              match (psym, t1, t2) with
              | T_int.Leq, t, Term.Var (i, _, _)
              | T_int.Geq, Term.Var (i, _, _), t ->
                  side i t (fun t -> `Lo t)
              | T_int.Leq, Term.Var (i, _, _), t
              | T_int.Geq, t, Term.Var (i, _, _) ->
                  side i t (fun t -> `Hi t)
              | T_int.Lt, t, Term.Var (i, _, _)
              | T_int.Gt, Term.Var (i, _, _), t ->
                  side i t (fun t -> `Lo (T_int.mk_add t one))
              | T_int.Lt, Term.Var (i, _, _), t
              | T_int.Gt, t, Term.Var (i, _, _) ->
                  side i t (fun t -> `Hi (T_int.mk_sub t one))
              | _ -> None
            in
            match atm with
            | Atom.App (Predicate.Psym psym, [ t1; t2 ], _) ->
                let guards =
                  match pol with
                  | `Neg -> [ psym ]
                  | `Pos -> Option.to_list (complement psym)
                  | `Both -> psym :: Option.to_list (complement psym)
                in
                List.filter_map guards ~f:(fun g -> read g t1 t2)
            | _ -> [])
      in
      let ranges =
        dedup (fun (lo, hi) -> Term.str_of lo ^ " .. " ^ Term.str_of hi)
        @@ List.concat_map bounds ~f:(function
          | i, `Lo lo ->
              List.filter_map bounds ~f:(function
                | i', `Hi hi when Ident.tvar_equal i i' -> Some (lo, hi)
                | _ -> None)
          | _, `Hi _ -> [])
      in
      let excluded =
        Set.Poly.union_list
          (Set.Poly.of_list pivots
          :: List.map ranges ~f:(fun (lo, hi) ->
              Set.union (Term.tvs_of lo) (Term.tvs_of hi)))
      in
      let scalars = scalar_literals params ~excluded lits in
      if List.is_empty cells || List.is_empty pivots || List.is_empty ranges
      then []
      else
        let vi = Ident.Tvar "gsd_i" and vj = Ident.Tvar "gsd_j" in
        let ti = Term.mk_var vi T_int.SInt and tj = Term.mk_var vj T_int.SInt in
        let at (i, phi) t = Formula.subst (Map.Poly.singleton i t) phi in
        let in_range (lo, hi) t =
          Formula.mk_and
            (Formula.mk_atom (T_int.mk_leq lo t))
            (Formula.mk_atom (T_int.mk_leq t hi))
        in
        let out = ref [] and count = ref 0 in
        with_return (fun { return } ->
            List.iter ranges ~f:(fun r ->
                List.iter pivots ~f:(fun p ->
                    let tp = Term.mk_var p T_int.SInt in
                    let one = T_int.one () in
                    List.iter
                      [ tp; T_int.mk_sub tp one; T_int.mk_add tp one ]
                      ~f:(fun s ->
                        List.iter [ `Up; `Down ] ~f:(fun dir ->
                            let all_guard, ex_guard =
                              match dir with
                              | `Up -> (T_int.mk_lt s ti, T_int.mk_leq tj s)
                              | `Down -> (T_int.mk_lt ti s, T_int.mk_leq s tj)
                            in
                            List.iter
                              (List.map scalars ~f:Option.some @ [ None ])
                              ~f:(fun sc ->
                                List.iter cells ~f:(fun l1 ->
                                    List.iter cells ~f:(fun l2 ->
                                        if !count >= limit then return ();
                                        let all =
                                          Formula.mk_forall [ (vi, T_int.SInt) ]
                                          @@ Formula.mk_imply
                                               (Formula.mk_and (in_range r ti)
                                                  (Formula.mk_atom all_guard))
                                               (at l1 ti)
                                        in
                                        let ex =
                                          Formula.mk_exists [ (vj, T_int.SInt) ]
                                          @@ Formula.mk_and
                                               (Formula.mk_and (in_range r tj)
                                                  (Formula.mk_atom ex_guard))
                                               (at l2 tj)
                                        in
                                        let phi = Formula.mk_or all ex in
                                        let phi =
                                          match sc with
                                          | Some s -> Formula.mk_or phi s
                                          | None -> phi
                                        in
                                        out := phi :: !out;
                                        incr count))))))));
        List.rev !out

(* Generated universal clauses: for a greatest fixpoint [P(xs)] with body
   [phi], the candidates
     X1 \/ ... \/ Xm                                   (m = 1, 2)
     forall i. D(i) => L1(i) \/ Y                       (Y absent, an X, or
                                                        X1 \/ X2)
     forall i. D(i) => L1(i) \/ L2(i)
     forall i j. D(i) /\ D(j) => L1(i) \/ L2(j)
     forall i j. D(i) /\ D(j) => i = j \/ L1(i) \/ L2(j)
   where
   - a cell literal [L(i)] is as for [split_disjunctions] (a literal of
     [phi] over one integer index and array parameters, or its complement),
     except that a literal over domain arrays only is not one;
   - a domain [D] is a parameter of sort [Int -> Bool] that every recursive
     application of [P] in [phi] passes unchanged at its own position and
     that [phi] reads at an index: a set fixed for the whole run (the
     processes or nodes of a protocol), which bounds the quantifiers; with
     none, the quantifiers are unguarded;
   - an index-free literal [X] is a scalar literal (over parameters of no
     array sort, as for [split_disjunctions], with its complement), or an
     emptiness literal [A = const false] or [A <> const false] of a
     parameter [A] of sort [Int -> Bool], not a domain, that a cell literal
     reads.
   Why: these are the universal clauses of at most three literals over at
   most two indices that inductive invariants of message-passing protocols
   are made of (the lemmas the Endive tool infers for lockserv and
   two-phase commit are all of these shapes): "no node holds a grant while another holds an unlock"
   ([L1(i) \/ L2(j)] across two arrays), "at most one grant message"
   ([i = j \/ L(i) \/ L(j)]), "no abort was sent if a commit was"
   (two emptiness literals), "every node voted yes unless no commit was
   sent" ([L(i) \/ X]).  A template whose cells index one array at a time,
   and whose qualifiers are cell atoms only, cannot write the first two and
   has no atom for the others.
   Pairs are unordered (the second literal after the first in list order;
   [i = j \/ L(i) \/ L(j)] also with one literal twice), and a pair of a
   literal and its complement over one index or none (a tautology) is left
   out.  The candidates are hints like the declared ones (nothing asserts
   them).  The family is finite (every piece is read off the finite
   [phi]); at most [limit] are returned, in the order of the list above
   (one literal, two, three), domains in parameter order, literals in the
   order of [phi].  [[]] for a least fixpoint.  The bound variables are
   named [guc_i] and [guc_j], so the result is deterministic and draws no
   fresh name. *)
let universal_clauses ~limit (q : MuCLP.Pred.t) : Formula.t list =
  match q.kind with
  | Predicate.Mu | Predicate.MuOrNu -> []
  | Predicate.Nu when limit <= 0 -> []
  | Predicate.Nu ->
      let params = Map.Poly.of_alist_reduce q.args ~f:(fun s _ -> s) in
      let lits = body_literals q.body in
      let cells = cell_literals params lits in
      let arrays_of (i, phi) = Set.remove (Formula.tvs_of phi) i in
      let set_sort = function
        | T_array.SArray (si, T_bool.SBool) -> Term.is_int_sort si
        | _ -> false
      in
      let rec_apps =
        List.filter_map lits ~f:(fun (_, atm, _, _) ->
            match atm with
            | Atom.App (Predicate.Var (p, _), ts, _)
              when Ident.pvar_equal p q.name ->
                Some ts
            | _ -> None)
      in
      let domains =
        if List.is_empty rec_apps then []
        else
          List.filter_mapi q.args ~f:(fun k (x, s) ->
              let unchanged ts =
                match List.nth ts k with
                | Some (Term.Var (y, _, _)) -> Ident.tvar_equal x y
                | _ -> false
              in
              if
                set_sort s
                && List.for_all rec_apps ~f:unchanged
                && List.exists cells ~f:(fun c ->
                    Set.equal (arrays_of c) (Set.Poly.singleton x))
              then Some (x, s)
              else None)
      in
      let is_domain x =
        List.exists domains ~f:(fun (d, _) -> Ident.tvar_equal d x)
      in
      let cells =
        List.filter cells ~f:(fun c -> not (Set.for_all (arrays_of c) ~f:is_domain))
      in
      let empty_const () =
        T_array.mk_const_array T_int.SInt T_bool.SBool (T_bool.mk_false ())
      in
      let empties =
        List.concat_map q.args ~f:(fun (a, s) ->
            if
              set_sort s && (not (is_domain a))
              && List.exists cells ~f:(fun c -> Set.mem (arrays_of c) a)
            then
              let ta = Term.mk_var a s in
              [
                Formula.mk_atom (T_bool.mk_eq ta (empty_const ()));
                Formula.mk_atom (T_bool.mk_neq ta (empty_const ()));
              ]
            else [])
      in
      let xs = scalar_literals params ~excluded:Set.Poly.empty lits @ empties in
      if List.is_empty cells && List.length xs < 2 then []
      else
        let vi = Ident.Tvar "guc_i" and vj = Ident.Tvar "guc_j" in
        let ti = Term.mk_var vi T_int.SInt and tj = Term.mk_var vj T_int.SInt in
        let at (i, phi) t = Formula.subst (Map.Poly.singleton i t) phi in
        let key = Formula.str_of in
        (* [l2] is the complement of [l1]; read by printed form, so a
           complement written differently is not caught, which costs a
           tautological candidate and no answer *)
        let complementary l1 l2 =
          let neg = function
            | Formula.UnaryOp (Formula.Not, Formula.Atom (atm, _), _) ->
                complement_of atm true
            | Formula.Atom (atm, _) -> complement_of atm false
            | phi -> Formula.mk_neg phi
          in
          String.equal (key (neg l1)) (key l2)
        in
        (* unordered pairs [(a, b)], [b] after [a] in [l] ([~same]: also
           [(a, a)]) *)
        let pairs ?(same = false) l =
          let rec go = function
            | [] -> []
            | a :: rest ->
                (if same then [ (a, a) ] else [])
                @ List.map rest ~f:(fun b -> (a, b))
                @ go rest
          in
          go l
        in
        let xpairs = List.filter (pairs xs) ~f:(fun (a, b) -> not (complementary a b)) in
        let guards =
          match domains with
          | [] -> [ None ]
          | ds -> List.map ds ~f:Option.some
        in
        let guard d t =
          match d with
          | None -> Formula.mk_true ()
          | Some (x, s) ->
              Formula.mk_atom
                (T_bool.mk_eq
                   (T_array.mk_select T_int.SInt T_bool.SBool (Term.mk_var x s) t)
                   (T_bool.mk_true ()))
        in
        let all1 d disj =
          Formula.mk_forall [ (vi, T_int.SInt) ]
          @@ Formula.mk_imply (guard d ti) (Formula.or_of disj)
        in
        let all2 d disj =
          Formula.mk_forall [ (vi, T_int.SInt); (vj, T_int.SInt) ]
          @@ Formula.mk_imply
               (Formula.mk_and (guard d ti) (guard d tj))
               (Formula.or_of disj)
        in
        let out = ref [] and count = ref 0 in
        let emit phi =
          if !count < limit then (
            out := phi :: !out;
            incr count)
        in
        let cell_pairs =
          List.filter (pairs cells) ~f:(fun (c1, c2) ->
              not (complementary (at c1 ti) (at c2 ti)))
        in
        (* one literal *)
        List.iter xs ~f:emit;
        List.iter guards ~f:(fun d ->
            List.iter cells ~f:(fun c -> emit (all1 d [ at c ti ])));
        (* two literals *)
        List.iter xpairs ~f:(fun (a, b) -> emit (Formula.or_of [ a; b ]));
        List.iter guards ~f:(fun d ->
            List.iter cells ~f:(fun c ->
                List.iter xs ~f:(fun x -> emit (all1 d [ at c ti; x ])));
            List.iter cell_pairs ~f:(fun (c1, c2) ->
                emit (all1 d [ at c1 ti; at c2 ti ]));
            List.iter (pairs cells) ~f:(fun (c1, c2) ->
                emit (all2 d [ at c1 ti; at c2 tj ])));
        (* three literals *)
        List.iter guards ~f:(fun d ->
            List.iter (pairs ~same:true cells) ~f:(fun (c1, c2) ->
                emit
                  (all2 d
                     [ Formula.eq ti tj; at c1 ti; at c2 tj ]));
            List.iter cells ~f:(fun c ->
                List.iter xpairs ~f:(fun (a, b) -> emit (all1 d [ at c ti; a; b ]))));
        List.rev !out

(* Generated quorum clauses: for a greatest fixpoint [P(xs)] with body
   [phi], the candidates
     forall v1 .. vk. D1(v1) /\ .. /\ Dk(vk) =>
       forall Q. C[Q] => exists n. Q[n] /\ (L(n, v1 .. vk) \/ X)
   one per *quorum guard* of [phi]: a recursive application of [P] reached
   under hypotheses (the left of implications, and the complements of the
   disjuncts of a disjunction that apply no predicate, above it; [phi] may
   be in negation normal form, where [forall m. Q[m] => G] is read from
   the disjunct [exists m. Q[m] /\ not G]) that contain
   - [C[Q]]: [select C Q = true], with [Q] a universally bound variable of
     sort [Int -> Bool] and [C] a parameter of sort [(Int -> Bool) -> Bool]
     that every recursive application of [P] passes unchanged at its own
     position (a set of sets fixed for the whole run: the quorums);
   - [forall m. Q[m] => G(m, v1 .. vk)], with [G] a conjunction of literals
     each mentioning the integer [m], only as the index of a select of an
     array parameter, and otherwise only parameters and the integer
     variables [v1 .. vk] bound above the application;
   - for each [vi], a domain literal [select Di vi = true], [Di] a parameter
     of sort [Int -> Bool] passed unchanged by every recursive application.
   An *effect* of the guard is a parameter [R] of sort [Int -> Bool] that
   the application passes at [R]'s own position as [store R vi b]; [X]
   ranges over nothing, [R[vi] = true] and its negation, for each effect.
   [L] ranges over each literal of [G] and its negation.  So a guard gives
   exactly [2 * |lits(G)| * (1 + 2 * |effects|)] candidates (fewer once
   duplicates by printed form, or candidates [P] already declares, are
   left out), read off the finite [phi]: no budget is needed and none is
   applied.
   Why: an action guarded by "every member of some quorum agrees with
   [v]" (a vote, a lock grant, a leader election) keeps the invariant
   "every quorum has a member that agrees, or the action's effect has (not)
   happened", which is the lemma the Endive tool infers for such protocols
   (toy_consensus: every quorum has a member that voted [v], or [v] is not
   decided); no candidate of the universal shapes quantifies a set of sets
   or nests an existential, so without this none can be written.  The
   dual-disjunct variant ([X] a second quorum all of whose members satisfy
   a literal) is not generated: it nests [exists Q'. forall n'] under
   [forall Q. exists n].
   Contract: the candidates are hints like the declared ones (nothing
   asserts them, so no answer depends on them); finite; their free
   variables are parameters of [P]; the bound variables are named [gqc_v<k>],
   [gqc_Q] and [gqc_n], so the result is deterministic and draws no fresh
   name ([[]] when a parameter's name starts with [gqc_], which a member
   could capture).  [[]] for a least fixpoint.  Also returns the number of
   guards found. *)
let quorum_clauses (q : MuCLP.Pred.t) : Formula.t list * int =
  let has_reserved_param =
    List.exists q.args ~f:(fun (x, _) ->
        String.is_prefix (Ident.name_of_tvar x) ~prefix:"gqc_")
  in
  match q.kind with
  | Predicate.Mu | Predicate.MuOrNu -> ([], 0)
  | Predicate.Nu when has_reserved_param -> ([], 0)
  | Predicate.Nu ->
      let params = Map.Poly.of_alist_reduce q.args ~f:(fun s _ -> s) in
      let set_sort = function
        | T_array.SArray (si, T_bool.SBool) -> Term.is_int_sort si
        | _ -> false
      in
      let set_of_sets_sort = function
        | T_array.SArray (si, T_bool.SBool) -> set_sort si
        | _ -> false
      in
      let rec_apps =
        List.filter_map (body_literals q.body) ~f:(fun (_, atm, _, _) ->
            match atm with
            | Atom.App (Predicate.Var (p, _), ts, _)
              when Ident.pvar_equal p q.name ->
                Some ts
            | _ -> None)
      in
      (* [x] is a parameter that every recursive application passes
         unchanged at its own position *)
      let fixed x =
        (not (List.is_empty rec_apps))
        && List.for_all rec_apps ~f:(fun ts ->
            match
              List.findi q.args ~f:(fun _ (y, _) -> Ident.tvar_equal x y)
            with
            | Some (k, _) -> (
                match List.nth ts k with
                | Some (Term.Var (y, _, _)) -> Ident.tvar_equal x y
                | _ -> false)
            | None -> false)
      in
      let rec conj acc = function
        | Formula.BinaryOp (Formula.And, a, b, _) -> conj (conj acc a) b
        | Formula.Atom (Atom.True _, _) -> acc
        | phi -> phi :: acc
      in
      let conjuncts phi = List.rev (conj [] phi) in
      let rec disj acc = function
        | Formula.BinaryOp (Formula.Or, a, b, _) -> disj (disj acc a) b
        | phi -> phi :: acc
      in
      (* [complement_nnf phi]: the negation of [phi] pushed through the
         connectives and quantifiers, so that the complement of a negation
         normal form is again one ([not] only on atoms, an existential
         becoming a universal); [true] and [false] swap *)
      let rec complement_nnf = function
        | Formula.UnaryOp (Formula.Not, h, _) -> h
        | Formula.Atom (Atom.True _, _) -> Formula.mk_false ()
        | Formula.Atom (Atom.False _, _) -> Formula.mk_true ()
        | Formula.BinaryOp (Formula.And, a, b, _) ->
            Formula.mk_or (complement_nnf a) (complement_nnf b)
        | Formula.BinaryOp (Formula.Or, a, b, _) ->
            Formula.mk_and (complement_nnf a) (complement_nnf b)
        | Formula.Bind (Formula.Exists, senv, b, _) ->
            Formula.mk_forall senv (complement_nnf b)
        | Formula.Bind (Formula.Forall, senv, b, _) ->
            Formula.mk_exists senv (complement_nnf b)
        | phi -> Formula.mk_neg phi
      in
      (* [as_imply phi]: a universal whose body is a disjunction with
         negated atoms among its disjuncts, written as the implication
         [forall xs. (the atoms) => (the other disjuncts)], [false]
         disjuncts dropped; [phi] itself otherwise.  Equivalent to [phi]. *)
      let as_imply = function
        | Formula.Bind (Formula.Forall, senv, b, _) as phi -> (
            let ds =
              List.filter (List.rev (disj [] b)) ~f:(function
                | Formula.Atom (Atom.False _, _) -> false
                | _ -> true)
            in
            let prem, rest =
              List.partition_map ds ~f:(function
                | Formula.UnaryOp (Formula.Not, (Formula.Atom _ as a), _) ->
                    Either.First a
                | d -> Either.Second d)
            in
            match (prem, rest) with
            | _ :: _, _ :: _ ->
                Formula.mk_forall senv
                  (Formula.mk_imply (Formula.and_of prem) (Formula.or_of rest))
            | _ -> phi)
        | phi -> phi
      in
      (* [as_hypothesis d]: what a disjunct [d] that applies no predicate
         lets the other disjuncts assume -- its complement -- in the shape
         the guard reader below matches.  Why: the problem reaches this
         function in negation normal form whenever the input had an
         implication or a negation anywhere (the reader eliminates them
         then), so an action guard [H => P(..)] arrives as
         [not H \/ P(..)], and its quorum premise [forall m. Q[m] => G] as
         [exists m. Q[m] /\ not G] among the disjuncts *)
      let as_hypothesis d = as_imply (complement_nnf d) in
      (* each recursive application with the universally bound variables
         and the hypotheses above it: the left of an implication, and the
         complement of each disjunct of a disjunction that applies no
         predicate; a binder that rebinds a variable a hypothesis mentions
         ends the walk below it (the hypothesis would read the outer
         variable) *)
      let rec leaves bound hyps acc = function
        | Formula.BinaryOp (Formula.Imply, h, b, _) ->
            leaves bound (hyps @ conjuncts h) acc b
        | Formula.BinaryOp (Formula.And, a, b, _) ->
            leaves bound hyps (leaves bound hyps acc a) b
        | Formula.BinaryOp (Formula.Or, _, _, _) as phi ->
            let negs, others =
              List.partition_map (List.rev (disj [] phi)) ~f:(fun d ->
                  if Set.is_empty (Formula.pvs_of d) then
                    Either.First (as_hypothesis d)
                  else Either.Second d)
            in
            let hyps = hyps @ List.concat_map negs ~f:conjuncts in
            List.fold others ~init:acc ~f:(leaves bound hyps)
        | Formula.Bind (Formula.Forall, senv, b, _) ->
            if
              List.exists senv ~f:(fun (x, _) ->
                  List.exists hyps ~f:(fun h -> Set.mem (Formula.tvs_of h) x))
            then acc
            else
              leaves
                (List.fold senv ~init:bound ~f:(fun m (x, s) ->
                     Map.Poly.set m ~key:x ~data:s))
                hyps acc b
        | Formula.Atom (Atom.App (Predicate.Var (p, _), ts, _), _)
          when Ident.pvar_equal p q.name ->
            (bound, hyps, ts) :: acc
        | _ -> acc
      in
      (* [Some (a, i)] for the literal [select a i = true] *)
      let true_select = function
        | Formula.Atom (Atom.App (Predicate.Psym T_bool.Eq, [ t1; t2 ], _), _)
          -> (
            match (t1, t2) with
            | Term.FunApp (T_array.ASelect _, [ a; i ], _), t
            | t, Term.FunApp (T_array.ASelect _, [ a; i ], _) ->
                if T_bool.is_true t then Some (a, i) else None
            | _ -> None)
        | _ -> None
      in
      let var_of = function Term.Var (x, _, _) -> Some x | _ -> None in
      (* [Some x] when [phi] is [select x i = true] for the parameter [x]
         (not shadowed by [bound]), of a sort [ok], fixed, and the variable
         [i] satisfying [ok_i] *)
      let param_select bound ok ok_i phi =
        match true_select phi with
        | Some (a, i) -> (
            match (var_of a, var_of i) with
            | Some x, Some y
              when (not (Map.Poly.mem bound x))
                   && Option.value_map (Map.Poly.find params x) ~default:false
                        ~f:ok
                   && fixed x && ok_i y ->
                Some x
            | _ -> None)
        | None -> None
      in
      let bound_int bound y =
        Option.value_map (Map.Poly.find bound y) ~default:false
          ~f:Term.is_int_sort
      in
      let is_literal = function
        | Formula.Atom (Atom.App (Predicate.Psym _, _, _), _)
        | Formula.UnaryOp
            (Formula.Not, Formula.Atom (Atom.App (Predicate.Psym _, _, _), _), _)
          ->
            true
        | _ -> false
      in
      let atom_of = function
        | Formula.Atom (atm, _) -> Some atm
        | Formula.UnaryOp (Formula.Not, Formula.Atom (atm, _), _) -> Some atm
        | _ -> None
      in
      let complement = function
        | Formula.UnaryOp (Formula.Not, phi, _) -> phi
        | phi -> Formula.mk_neg phi
      in
      (* the guards at one application: [(c, q, sq, lits, vs, doms, effects)] *)
      let guards_at (bound, hyps, ts) =
        List.concat_map hyps ~f:(fun h ->
            match true_select h with
            | Some (Term.Var (c, _, _), Term.Var (qv, _, _))
              when Option.is_some
                     (param_select bound set_of_sets_sort
                        (fun y ->
                          Option.value_map (Map.Poly.find bound y)
                            ~default:false ~f:set_sort)
                        h)
                ->
                let sq = Map.Poly.find_exn bound qv in
                let sc = Map.Poly.find_exn params c in
                List.filter_map hyps ~f:(function
                  | Formula.Bind
                      ( Formula.Forall,
                        [ (m, sm) ],
                        Formula.BinaryOp (Formula.Imply, hq, g, _),
                        _ )
                    when Term.is_int_sort sm
                         && (match conjuncts hq with
                            | [ x ] -> (
                                match true_select x with
                                | Some (a, i) -> (
                                    match (var_of a, var_of i) with
                                    | Some a, Some i ->
                                        Ident.tvar_equal a qv
                                        && Ident.tvar_equal i m
                                    | _ -> false)
                                | None -> false)
                            | _ -> false) -> (
                      let bound_m = Map.Poly.set bound ~key:m ~data:sm in
                      let lits = conjuncts g in
                      let ok_lit l =
                        is_literal l
                        &&
                        let atm = Option.value_exn (atom_of l) in
                        let fvs = Atom.tvs_of atm in
                        Set.mem fvs m
                        && (match atm with
                           | Atom.App (_, ts, _) ->
                               List.for_all ts ~f:(only_index params bound_m m)
                           | _ -> false)
                        && Set.for_all fvs ~f:(fun x ->
                            Ident.tvar_equal x m
                            || (not (Map.Poly.mem bound x))
                               && Map.Poly.mem params x
                            || (bound_int bound x
                               && not (Ident.tvar_equal x qv)))
                      in
                      if List.is_empty lits || not (List.for_all lits ~f:ok_lit)
                      then None
                      else
                        let vs =
                          Set.to_list
                          @@ Set.filter
                               (Set.Poly.union_list
                                  (List.map lits ~f:Formula.tvs_of))
                               ~f:(fun x ->
                                 (not (Ident.tvar_equal x m))
                                 && Map.Poly.mem bound x)
                        in
                        let doms =
                          List.map vs ~f:(fun v ->
                              List.find_map hyps
                                ~f:
                                  (param_select bound set_sort (fun y ->
                                       Ident.tvar_equal y v)))
                        in
                        if List.exists doms ~f:Option.is_none then None
                        else
                          let effects =
                            List.filter_mapi q.args ~f:(fun k (r, sr) ->
                                if not (set_sort sr) then None
                                else
                                  match List.nth ts k with
                                  | Some
                                      (Term.FunApp
                                         ( T_array.AStore _,
                                           [ Term.Var (r', _, _); Term.Var (i, _, _); _ ],
                                           _ ))
                                    when Ident.tvar_equal r r'
                                         && List.exists vs ~f:(Ident.tvar_equal i) ->
                                      Some (r, i)
                                  | _ -> None)
                          in
                          Some
                            ( (c, sc),
                              (qv, sq),
                              m,
                              lits,
                              List.zip_exn vs (List.filter_opt doms),
                              effects ))
                  | _ -> None)
            | _ -> [])
      in
      let guards = List.concat_map (List.rev (leaves Map.Poly.empty [] [] q.body)) ~f:guards_at in
      let vq = Ident.Tvar "gqc_Q" and vn = Ident.Tvar "gqc_n" in
      let members =
        List.concat_map guards
          ~f:(fun ((c, sc), (qv, sq), m, lits, vds, effects) ->
            let vks =
              List.mapi vds ~f:(fun k (v, d) ->
                  (v, Ident.Tvar (sprintf "gqc_v%d" k), d))
            in
            let sigma =
              Map.Poly.of_alist_exn
              @@ (qv, Term.mk_var vq sq)
                 :: (m, Term.mk_var vn T_int.SInt)
                 :: List.map vks ~f:(fun (v, v', _) -> (v, Term.mk_var v' T_int.SInt))
            in
            let sel a sa i =
              Formula.mk_atom
                (T_bool.mk_eq
                   (T_array.mk_select T_int.SInt T_bool.SBool (Term.mk_var a sa) i)
                   (T_bool.mk_true ()))
            in
            let renamed v =
              List.find_map_exn vks ~f:(fun (v0, v', _) ->
                  if Ident.tvar_equal v0 v then Some (Term.mk_var v' T_int.SInt)
                  else None)
            in
            let xs =
              None
              :: List.concat_map effects ~f:(fun (r, i) ->
                  let x = sel r (Map.Poly.find_exn params r) (renamed i) in
                  [ Some x; Some (Formula.mk_neg x) ])
            in
            let ls =
              List.concat_map lits ~f:(fun l ->
                  let l = Formula.subst sigma l in
                  [ l; complement l ])
            in
            let c_q =
              Formula.mk_atom
                (T_bool.mk_eq
                   (T_array.mk_select sq T_bool.SBool (Term.mk_var c sc)
                      (Term.mk_var vq sq))
                   (T_bool.mk_true ()))
            in
            let q_n = sel vq sq (Term.mk_var vn T_int.SInt) in
            List.concat_map ls ~f:(fun l ->
                List.map xs ~f:(fun x ->
                    let body =
                      Formula.mk_forall [ (vq, sq) ]
                      @@ Formula.mk_imply c_q
                      @@ Formula.mk_exists [ (vn, T_int.SInt) ]
                      @@ Formula.mk_and q_n
                           (match x with
                           | None -> l
                           | Some x -> Formula.mk_or l x)
                    in
                    match vks with
                    | [] -> body
                    | _ ->
                        Formula.mk_forall
                          (List.map vks ~f:(fun (_, v', _) -> (v', T_int.SInt)))
                        @@ Formula.mk_imply
                             (Formula.and_of
                                (List.map vks ~f:(fun (_, v', d) ->
                                     sel d (Map.Poly.find_exn params d)
                                       (Term.mk_var v' T_int.SInt))))
                             body)))
      in
      let declared = Set.Poly.of_list (List.map q.candidates ~f:Formula.str_of) in
      ( List.filter (dedup Formula.str_of members) ~f:(fun phi ->
            not (Set.mem declared (Formula.str_of phi))),
        List.length guards )

(* [quorum_clause_problem muclp]: [muclp] with each greatest fixpoint's
   [quorum_clauses] appended to its declared candidates, so that the
   preprocessing carries them by parameter name as it carries the declared
   atoms (the reduction's caller then takes them apart again with
   [quorum_clauses_apart], into a generated tier of their own that the
   Houdini pre-pass reads after the declared atoms alone; the qualifier
   generator reads every tier), and per predicate with a guard: its name, the
   number of guards and the number of candidates added. *)
let quorum_clause_problem (muclp : MuCLP.Problem.t) :
    MuCLP.Problem.t * (Ident.pvar * int * int) list =
  let preds, counts =
    List.unzip
    @@ List.map muclp.preds ~f:(fun (q : MuCLP.Pred.t) ->
        let added, guards = quorum_clauses q in
        ( { q with candidates = q.candidates @ added },
          if guards > 0 then Some (q.name, guards, List.length added) else None ))
  in
  ({ muclp with preds }, List.filter_opt counts)

(* [quorum_clauses_apart muclp]: [muclp] with each predicate's candidates
   split in two, the quorum clauses (those that bind a variable named
   [gqc_Q], the name [quorum_clauses] gives the quorum it quantifies, at
   any depth) and the others, as two problems of the same predicates: the
   first keeps the others, the second the quorum clauses alone.  Read on the
   problem the reduction receives, after the preprocessing has carried the
   candidates by parameter name (it renames free variables and substitutes
   for parameters, and leaves the bound names of a candidate whose
   parameters start with no [gqc_] as they were).
   Guarantees: each predicate's candidates are the first problem's followed
   by the second's up to order, each part in its order in [muclp]; the two
   in that order are [muclp]'s own order whenever the quorum clauses come
   last, as [quorum_clause_problem] appends them.  Without a quorum clause
   the first problem has [muclp]'s predicates unchanged and the second no
   candidate.  A hand-declared candidate that binds a [gqc_Q] is moved too,
   which changes only the order in which it is tried.
   Why: the quorum clauses are checked in the constraint solver's Houdini
   pre-pass; read with the declared atoms, its first run, which answers on
   its own for problems the declared atoms alone already solve, paid for
   checking them (each nests [exists n] under [forall Q] and decides
   slowly) on every problem they were generated for.  Kept apart they make
   a generated tier of their own, read in the run after the declared atoms
   alone. *)
let quorum_clauses_apart (muclp : MuCLP.Problem.t) :
    MuCLP.Problem.t * MuCLP.Problem.t =
  let rec binds_quorum = function
    | Formula.Bind (_, bounds, body, _) ->
        List.exists bounds ~f:(fun (x, _) ->
            String.equal (Ident.name_of_tvar x) "gqc_Q")
        || binds_quorum body
    | Formula.UnaryOp (_, phi, _) -> binds_quorum phi
    | Formula.BinaryOp (_, phi1, phi2, _) -> binds_quorum phi1 || binds_quorum phi2
    | Formula.Atom _ | Formula.LetRec _ | Formula.LetFormula _ -> false
  in
  let own, quorum =
    List.unzip
    @@ List.map muclp.preds ~f:(fun (q : MuCLP.Pred.t) ->
        let quorum, own = List.partition_tf q.candidates ~f:binds_quorum in
        ({ q with candidates = own }, { q with candidates = quorum }))
  in
  ({ muclp with preds = own }, { muclp with preds = quorum })

(* Generated two-index clauses: for a greatest fixpoint [P(xs)] with body
   [phi], the candidates
     forall i j. D(i) /\ D'(j) => L1(i) \/ L2(i, j)
     forall i j. D(i) /\ D'(j) => L1(j) \/ L2(i, j)
   one family per *binder literal* of [phi]: a literal [A[m] = v] (either
   side first, as written or under one negation, or as [<>]) with [A] a
   parameter of sort [Int -> Int], and [m], [v] two distinct integer
   variables bound in [phi]; [L2(i, j)] is that literal or its complement
   with [i] for [m] and [j] for [v].  Where
   - a domain is a parameter of sort [Int -> Bool] that every recursive
     application of [P] passes unchanged at its own position and that a cell
     literal of [phi] reads alone, as for [universal_clauses];
   - [D] ranges over the domains that [phi] reads at [m] (a literal
     [select D m] compared with a Boolean constant), or over every domain
     when it reads none there; [D'] likewise at [v];
   - [L1] ranges over the cell literals of [phi] (as for
     [universal_clauses], a literal over one integer index and array
     parameters that are not all domains, and its complement), placed at
     [i] and then at [j].
   Why: the inductive invariant of a protocol whose decision reads a map at
   two bound variables (toy_consensus: a value is decided once a quorum
   [Q] has [vote[m] = v] for each member [m]) needs a lemma relating that map
   at one binder to the other ("every node either has voted or its vote is
   not [v]": [Node(i) /\ Value(j) => voted[i] \/ vote[i] <> j]); a cell
   literal has a single free index, so no universal clause can compare a
   cell with a second binder, and no universal clause guards its two
   binders by two different domains.
   Contract: the candidates are hints like the declared ones (nothing
   asserts them, so no answer depends on them); finite and with no budget:
   per binder literal exactly [|D| * |D'| * 2 * 2 * |cells|] before
   duplicates by printed form, and candidates [P] already declares, are left
   out, all read off the finite [phi]; their free variables are parameters
   of [P]; the bound variables are named [gtc_i] and [gtc_j], so the result
   is deterministic and draws no fresh name ([[]] when a parameter's name
   starts with [gtc_], which a member could capture).  [[]] for a least
   fixpoint, and when [phi] has no domain, no cell literal or no binder
   literal (the binders are never left unguarded). *)
let two_index_clauses (q : MuCLP.Pred.t) : Formula.t list =
  let has_reserved_param =
    List.exists q.args ~f:(fun (x, _) ->
        String.is_prefix (Ident.name_of_tvar x) ~prefix:"gtc_")
  in
  match q.kind with
  | Predicate.Mu | Predicate.MuOrNu -> []
  | Predicate.Nu when has_reserved_param -> []
  | Predicate.Nu ->
      let params = Map.Poly.of_alist_reduce q.args ~f:(fun s _ -> s) in
      let lits = body_literals q.body in
      let cells = cell_literals params lits in
      let arrays_of (i, phi) = Set.remove (Formula.tvs_of phi) i in
      let set_sort = function
        | T_array.SArray (si, T_bool.SBool) -> Term.is_int_sort si
        | _ -> false
      in
      let rec_apps =
        List.filter_map lits ~f:(fun (_, atm, _, _) ->
            match atm with
            | Atom.App (Predicate.Var (p, _), ts, _)
              when Ident.pvar_equal p q.name ->
                Some ts
            | _ -> None)
      in
      let domains =
        if List.is_empty rec_apps then []
        else
          List.filter_mapi q.args ~f:(fun k (x, s) ->
              let unchanged ts =
                match List.nth ts k with
                | Some (Term.Var (y, _, _)) -> Ident.tvar_equal x y
                | _ -> false
              in
              if
                set_sort s
                && List.for_all rec_apps ~f:unchanged
                && List.exists cells ~f:(fun c ->
                    Set.equal (arrays_of c) (Set.Poly.singleton x))
              then Some (x, s)
              else None)
      in
      let is_domain x =
        List.exists domains ~f:(fun (d, _) -> Ident.tvar_equal d x)
      in
      let cells =
        List.filter cells ~f:(fun c ->
            not (Set.for_all (arrays_of c) ~f:is_domain))
      in
      (* [Some (d, x)] when the literal reads the domain [d] at the bound
         integer [x]: [select d x] compared with a Boolean constant *)
      (* [Some (a, i)] for the term [select a i], [a] and [i] variables *)
      let select_vars = function
        | Term.FunApp
            (T_array.ASelect _, [ Term.Var (a, _, _); Term.Var (i, _, _) ], _) ->
            Some (a, i)
        | _ -> None
      in
      (* the two sides of an [=] or [<>] literal *)
      let eq_sides = function
        | Atom.App (Predicate.Psym (T_bool.Eq | T_bool.Neq), [ t1; t2 ], _) ->
            Some (t1, t2)
        | _ -> None
      in
      let domain_read (bound, atm, _, _) =
        let reads_at sel t =
          match select_vars sel with
          | Some (d, x)
            when (T_bool.is_true t || T_bool.is_false t)
                 && (not (Map.Poly.mem bound d))
                 && is_domain d && is_index bound x ->
              Some (d, x)
          | _ -> None
        in
        match eq_sides atm with
        | Some (t1, t2) -> (
            match reads_at t1 t2 with
            | Some r -> Some r
            | None -> reads_at t2 t1)
        | None -> None
      in
      let reads = List.filter_map lits ~f:domain_read in
      (* the domains read at [x] (by name: the frontends give every bound
         variable a name of its own), in parameter order; every domain when
         none is *)
      let doms_at x =
        match
          List.filter domains ~f:(fun (d, _) ->
              List.exists reads ~f:(fun (d', y) ->
                  Ident.tvar_equal d d' && Ident.tvar_equal x y))
        with
        | [] -> domains
        | ds -> ds
      in
      let int_map_sort = function
        | T_array.SArray (si, se) -> Term.is_int_sort si && Term.is_int_sort se
        | _ -> false
      in
      let binders =
        List.filter_map lits ~f:(fun (bound, atm, neg, _) ->
            let binder sel t =
              match (select_vars sel, t) with
              | Some (a, m), Term.Var (v, _, _)
                when Option.value_map (param_sort params bound a)
                       ~default:false ~f:int_map_sort
                     && is_index bound m && is_index bound v
                     && not (Ident.tvar_equal m v) ->
                  Some (m, v, atm, neg)
              | _ -> None
            in
            match eq_sides atm with
            | Some (t1, t2) -> (
                match binder t1 t2 with
                | Some b -> Some b
                | None -> binder t2 t1)
            | None -> None)
      in
      if List.is_empty domains || List.is_empty cells then []
      else
        let vi = Ident.Tvar "gtc_i" and vj = Ident.Tvar "gtc_j" in
        let ti = Term.mk_var vi T_int.SInt and tj = Term.mk_var vj T_int.SInt in
        let at (i, phi) t = Formula.subst (Map.Poly.singleton i t) phi in
        let sel (x, s) t =
          Formula.mk_atom
            (T_bool.mk_eq
               (T_array.mk_select T_int.SInt T_bool.SBool (Term.mk_var x s) t)
               (T_bool.mk_true ()))
        in
        let members =
          List.concat_map binders ~f:(fun (m, v, atm, neg) ->
              let sigma = Map.Poly.of_alist_exn [ (m, ti); (v, tj) ] in
              let l2s = List.map (closure atm neg) ~f:(Formula.subst sigma) in
              List.concat_map (doms_at m) ~f:(fun d ->
                  List.concat_map (doms_at v) ~f:(fun d' ->
                      List.concat_map l2s ~f:(fun l2 ->
                          List.concat_map [ ti; tj ] ~f:(fun t ->
                              List.map cells ~f:(fun c ->
                                  Formula.mk_forall
                                    [ (vi, T_int.SInt); (vj, T_int.SInt) ]
                                  @@ Formula.mk_imply
                                       (Formula.mk_and (sel d ti) (sel d' tj))
                                       (Formula.or_of [ at c t; l2 ])))))))
        in
        let declared =
          Set.Poly.of_list (List.map q.candidates ~f:Formula.str_of)
        in
        List.filter (dedup Formula.str_of members) ~f:(fun phi ->
            not (Set.mem declared (Formula.str_of phi)))

(* [two_index_clause_problem muclp]: [muclp] with each greatest fixpoint's
   [two_index_clauses] appended to its declared candidates, carried through
   the preprocessing by parameter name like the quorum clauses (and taken
   apart again by [two_index_clauses_apart]), and per predicate given some:
   its name and the number of candidates added. *)
let two_index_clause_problem (muclp : MuCLP.Problem.t) :
    MuCLP.Problem.t * (Ident.pvar * int) list =
  let preds, counts =
    List.unzip
    @@ List.map muclp.preds ~f:(fun (q : MuCLP.Pred.t) ->
        let added = two_index_clauses q in
        ( { q with candidates = q.candidates @ added },
          if List.is_empty added then None
          else Some (q.name, List.length added) ))
  in
  ({ muclp with preds }, List.filter_opt counts)

(* [two_index_clauses_apart muclp]: as [quorum_clauses_apart], with the
   two-index clauses (those that bind a variable named [gtc_i] at any depth)
   in place of the quorum clauses.  Guarantees: each predicate's candidates
   are the first problem's followed by the second's up to order, each part
   in its order in [muclp]; without a two-index clause the first problem has
   [muclp]'s predicates unchanged and the second no candidate.  A
   hand-declared candidate that binds a [gtc_i] is moved too, which changes
   only the order in which it is tried.  Why: kept apart, the two-index
   clauses make a generated tier of their own that the Houdini pre-pass
   reads only when the tiers before it gave no solution, so a problem those
   solve does not pay for checking them. *)
let two_index_clauses_apart (muclp : MuCLP.Problem.t) :
    MuCLP.Problem.t * MuCLP.Problem.t =
  let rec binds_two_index = function
    | Formula.Bind (_, bounds, body, _) ->
        List.exists bounds ~f:(fun (x, _) ->
            String.equal (Ident.name_of_tvar x) "gtc_i")
        || binds_two_index body
    | Formula.UnaryOp (_, phi, _) -> binds_two_index phi
    | Formula.BinaryOp (_, phi1, phi2, _) ->
        binds_two_index phi1 || binds_two_index phi2
    | Formula.Atom _ | Formula.LetRec _ | Formula.LetFormula _ -> false
  in
  let own, two =
    List.unzip
    @@ List.map muclp.preds ~f:(fun (q : MuCLP.Pred.t) ->
        let two, own = List.partition_tf q.candidates ~f:binds_two_index in
        ({ q with candidates = own }, { q with candidates = two }))
  in
  ({ muclp with preds = own }, { muclp with preds = two })

(* Access-path clauses: the generalisation of [universal_clauses] to cells
   reached through nested selects, datatype selectors and tuple indices, to
   literals over several indices and to clauses over more than two index
   variables.  For a greatest fixpoint [P(xs)] with body [phi], the members
   are the universal clauses
     forall x1 .. xn. G(x1) /\ ... /\ G(xn) => M1 \/ ... \/ ML
   of L <= 3 literals [Mk], each one of
   - an access-path literal: a literal as written in [phi] (or its
     complement, as for [cell_literals]) whose bound variables [i1 .. ik]
     (k >= 1, each of a sort that is neither an array nor a datatype with
     fields) occur only as index positions of access paths
       path ::= A | select(path, idx) | sel(path)
       idx  ::= i | c(i1, .., im) | a term over the parameters alone
     with [A] a parameter, [sel] a selector and [c] the constructor of a
     datatype with one constructor, and whose other variables are
     parameters; its bound variables are replaced by the clause's;
   - an index-free literal: a scalar literal or an emptiness literal
     [A = const false], [A <> const false] of a set parameter [A] (of any
     index sort) that an access-path literal reads and that is not a domain;
   - an index equality [x = y] between two clause variables of one type;
   and the family keeps only the members with at least one FEATURE literal:
   an access-path literal over more than one index, over an index not of
   sort [Int], or reading an index anywhere but directly in [select(A, i)]
   with [A] an array parameter (a tuple index, a nested select, a
   selector), or the emptiness of a set whose index sort is not [Int].  What [universal_clauses] already offers is so
   left to it, and a problem whose body has no such literal gets no member
   at all: the widening costs nothing where its feature is absent.
   The cuts, each exact (it removes only candidates equivalent to a kept one,
   or vacuous ones, so the Houdini fixed point over the family is unchanged):
   - tuple splitting: before the literals are read, every variable bound in
     [phi] of a datatype sort with one constructor (whose fields are not of
     its own sort) is replaced by that constructor over fresh field variables
     ([Evaluator.split_single_cons_binders]); [forall m. phi(m)] is
     equivalent to [forall f1 .. fn. phi(c(f1 .. fn))] (and likewise for
     [exists]), since every value of such a datatype is its constructor
     applied to its fields;
   - typing: each index position (a path from a parameter to an index slot)
     has a type, the class of positions and bound variables that one bound
     variable of [phi] connects (a variable read at two positions makes them
     one type; a domain read [D[i]] with [D] a domain puts [D]'s position in
     the class).  A clause variable is given to slots of one type only, and
     equalities relate variables of one type.  This assumes what the TLA+
     frontend does, that every quantifier of the specification is
     relativised to its type, so that an instance across two types is
     vacuous under the domains or is not written by the specification;
   - arity: a clause has at most as many variables of a type as its
     literals have slots of that type, and a variable occurs in some
     literal, since [forall x. psi] is [psi] when [x] does not occur in it
     (over a non-empty domain);
   - symmetry: variables are numbered in order of first occurrence
     (restricted-growth numbering, per type), literals are taken in pool
     order as a multiset, and a clause equal to an earlier one up to a
     renaming of variables within their types (checked over all such
     renamings while there are at most 720 of them) is not emitted again;
     renaming bound variables and reordering a disjunction give equivalent
     formulas;
   - a clause with a literal twice, or with a literal and its complement at
     the same variables (a tautology), is not emitted.
   A domain is as for [universal_clauses] but of any index sort: a parameter
   of sort [S -> Bool] every recursive application passes unchanged and [phi]
   reads alone at an index; every variable is guarded by each domain of its
   type (a type read under two domains is guarded by both: sound, and
   possibly weaker than the clause needed).
   Result: the members of one or two literals, then those of three (the
   tiers the caller offers one after the other), each list at most [limit]
   long, in the order literal count, number of pool literals, pool multiset,
   numbering.  [([], [])] for a least fixpoint.  The clause variables are
   named [gac_<type>_<n>]; the result is deterministic, save that splitting a
   tuple-sorted bound variable draws fresh names for its fields, which do not
   reach the result. *)

(* [phi] with every variable a [forall] or [exists] of [phi] binds whose sort
   is a datatype with one constructor replaced by that constructor's fields
   (left alone under a [let], where the substitution is not promised to
   respect the binder) *)
let rec split_tuple_binders phi =
  match phi with
  | Formula.Bind (((Formula.Forall | Formula.Exists) as b), senv, body, info) ->
      let body = split_tuple_binders body in
      if not (Formula.is_let_free body) then Formula.mk_bind ~info b senv body
      else
        let senv', body' =
          Evaluator.split_single_cons_binders
            ~max_rounds:(Evaluator.split_rounds_for senv)
            (ref false) senv body 0
        in
        Formula.mk_bind ~info b senv' body'
  | Formula.Bind (b, senv, body, info) ->
      Formula.mk_bind ~info b senv (split_tuple_binders body)
  | Formula.UnaryOp (op, phi1, info) ->
      Formula.mk_unop ~info op (split_tuple_binders phi1)
  | Formula.BinaryOp (op, phi1, phi2, info) ->
      Formula.mk_binop ~info op (split_tuple_binders phi1) (split_tuple_binders phi2)
  | Formula.LetFormula (x, s, t, body, info) ->
      Formula.mk_let_formula ~info x s t (split_tuple_binders body)
  | Formula.Atom _ | Formula.LetRec _ -> phi

(* as [walk], with each bound variable's binder: [Some (s, b)] a variable of
   sort [s] bound by the [b]-th binder met, [None] a let-bound one *)
let rec walk_scoped next bound acc = function
  | Formula.Atom (atm, _) -> (bound, atm, false) :: acc
  | Formula.UnaryOp (Formula.Not, Formula.Atom (atm, _), _) ->
      (bound, atm, true) :: acc
  | Formula.UnaryOp (_, phi, _) -> walk_scoped next bound acc phi
  | Formula.BinaryOp (_, phi1, phi2, _) ->
      walk_scoped next bound (walk_scoped next bound acc phi1) phi2
  | Formula.Bind (_, senv, body, _) ->
      let b = !next in
      incr next;
      walk_scoped next
        (List.fold senv ~init:bound ~f:(fun m (x, s) ->
             Map.Poly.set m ~key:x ~data:(Some (s, b))))
        acc body
  | Formula.LetFormula (x, _, _, body, _) ->
      walk_scoped next (Map.Poly.set bound ~key:x ~data:None) acc body
  | Formula.LetRec _ -> acc

(* a sort an index variable may have: not an array, not a datatype with
   fields (a tuple, which [split_tuple_binders] takes apart) *)
let index_sort s =
  (not (T_array.is_sarray s))
  &&
  match s with
  | T_dt.SDT dt -> (
      try
        List.for_all (Datatype.conses_of dt) ~f:(fun c ->
            List.is_empty (Datatype.sorts_of_cons dt c))
      with e when not (Common.Timer.is_async e) -> false)
  | _ -> true

(* whether [dt] has exactly one constructor *)
let single_cons dt =
  try List.length (Datatype.conses_of dt) = 1
  with e when not (Common.Timer.is_async e) -> false

(* [access_path ~is_param ~is_bound t]: [Some (prefix, occs)] when [t] is an
   access path from a parameter: [prefix] names the path (positions are
   named by it), [occs] lists each bound variable read at an index slot with
   its position, in order *)
let rec access_path ~is_param ~is_bound t =
  match t with
  | Term.Var (a, _, _) when is_param a -> Some (Ident.name_of_tvar a, [])
  | Term.FunApp (T_dt.DTSel (sel, dt, _), [ t1 ], _) when single_cons dt ->
      Option.map (access_path ~is_param ~is_bound t1) ~f:(fun (p, occs) ->
          (p ^ "." ^ sel, occs))
  | Term.FunApp (T_array.ASelect _, [ t1; idx ], _) -> (
      match access_path ~is_param ~is_bound t1 with
      | None -> None
      | Some (p, occs) -> (
          let slot k n = sprintf "%s[%d/%d]" p k n in
          match idx with
          | Term.Var (i, _, _) when is_bound i -> Some (p ^ "[]", occs @ [ (i, slot 0 0) ])
          | Term.FunApp (T_dt.DTCons (_, _, dt), (_ :: _ as args), _)
            when single_cons dt
                 && List.for_all args ~f:(function
                      | Term.Var (i, _, _) -> is_bound i
                      | _ -> false) ->
              let n = List.length args in
              Some
                ( p ^ "[]",
                  occs
                  @ List.mapi args ~f:(fun k -> function
                      | Term.Var (i, _, _) -> (i, slot k n)
                      | _ -> assert false) )
          | _
            when Set.for_all (Term.tvs_of idx) ~f:(fun x ->
                     (not (is_bound x)) && is_param x) ->
              Some (sprintf "%s[%s]" p (Term.str_of idx), occs)
          | _ -> None))
  | _ -> None

(* the occurrences of bound variables in [t], each at an index slot of an
   access path; [None] when one occurs anywhere else *)
let rec index_occurrences ~is_param ~is_bound t =
  match access_path ~is_param ~is_bound t with
  | Some (_, occs) -> Some occs
  | None -> (
      match t with
      | Term.Var (x, _, _) -> if is_param x then Some [] else None
      | Term.FunApp (_, ts, _) ->
          List.fold ts ~init:(Some []) ~f:(fun acc t ->
              Option.bind acc ~f:(fun occs ->
                  Option.map (index_occurrences ~is_param ~is_bound t)
                    ~f:(fun o -> occs @ o)))
      | Term.LetTerm _ -> None)

(* a literal of the pool: [phi] over the placeholders [gap_0 .. gap_{k-1}]
   ([slots] their types and sorts), whether it is a feature literal, and
   the pool index of its complement at the same placeholders *)
type ap_item = {
  ap_phi : Formula.t;
  ap_slots : (int * Sort.t) array;
  ap_feature : bool;
  mutable ap_comp : int option;
}

exception Ap_full

let access_path_clauses ~limit (q : MuCLP.Pred.t) : Formula.t list * Formula.t list =
  match q.kind with
  | Predicate.Mu | Predicate.MuOrNu -> ([], [])
  | Predicate.Nu when limit <= 0 -> ([], [])
  | Predicate.Nu ->
      let params = Map.Poly.of_alist_reduce q.args ~f:(fun s _ -> s) in
      let body = split_tuple_binders q.body in
      let lits = List.rev (walk_scoped (ref 0) Map.Poly.empty [] body) in
      (* union-find over node names: "B<binder>:<var>" for a bound variable,
         "P<position>" for an index position *)
      let parent = Hashtbl.Poly.create () in
      let rec find x =
        match Hashtbl.find parent x with
        | None -> x
        | Some y ->
            let r = find y in
            if not (String.equal r y) then Hashtbl.set parent ~key:x ~data:r;
            r
      in
      let union a b =
        let ra = find a and rb = find b in
        if not (String.equal ra rb) then Hashtbl.set parent ~key:ra ~data:rb
      in
      let rec_apps =
        List.filter_map lits ~f:(fun (_, atm, _) ->
            match atm with
            | Atom.App (Predicate.Var (p, _), ts, _)
              when Ident.pvar_equal p q.name ->
                Some ts
            | _ -> None)
      in
      (* the raw access-path literals: the atom, its polarity, the
         parameters it reads, its bound variables in order of first
         occurrence with their nodes and sorts, and its positions *)
      let raw =
        List.filter_map lits ~f:(fun (bound, atm, neg) ->
            match atm with
            | Atom.App (Predicate.Psym _, ts, _) -> (
                let is_bound x = Map.Poly.mem bound x in
                let is_param x =
                  (not (Map.Poly.mem bound x)) && Map.Poly.mem params x
                in
                let fvs = Atom.tvs_of atm in
                let bvs, others = Set.partition_tf fvs ~f:is_bound in
                if
                  Set.is_empty bvs
                  || (not (Set.for_all others ~f:is_param))
                  || not
                       (Set.for_all bvs ~f:(fun x ->
                            match Map.Poly.find bound x with
                            | Some (Some (s, _)) -> index_sort s
                            | _ -> false))
                then None
                else
                  match
                    List.fold ts ~init:(Some []) ~f:(fun acc t ->
                        Option.bind acc ~f:(fun occs ->
                            Option.map (index_occurrences ~is_param ~is_bound t)
                              ~f:(fun o -> occs @ o)))
                  with
                  | None -> None
                  | Some occs ->
                      let order =
                        dedup Ident.name_of_tvar (List.map occs ~f:fst)
                      in
                      let node x =
                        match Map.Poly.find bound x with
                        | Some (Some (s, b)) ->
                            (sprintf "B%d:%s" b (Ident.name_of_tvar x), s)
                        | _ -> assert false
                      in
                      List.iter occs ~f:(fun (x, pos) ->
                          union (fst (node x)) ("P" ^ pos));
                      Some (atm, neg, others, List.map order ~f:(fun x -> (x, node x)), occs))
            | _ -> None)
      in
      (* domains: parameters of sort [S -> Bool], passed unchanged by every
         recursive application, read alone at one index *)
      let domains =
        if List.is_empty rec_apps then []
        else
          List.filter_mapi q.args ~f:(fun k (x, s) ->
              let unchanged ts =
                match List.nth ts k with
                | Some (Term.Var (y, _, _)) -> Ident.tvar_equal x y
                | _ -> false
              in
              match s with
              | T_array.SArray (si, T_bool.SBool)
                when index_sort si
                     && List.for_all rec_apps ~f:unchanged
                     && List.exists raw ~f:(fun (_, _, others, vs, occs) ->
                         Set.equal others (Set.Poly.singleton x)
                         && List.length vs = 1
                         && List.for_all occs ~f:(fun (_, pos) ->
                             String.equal pos
                               (sprintf "%s[0/0]" (Ident.name_of_tvar x)))) ->
                  Some (x, s, si)
              | _ -> None)
      in
      let is_domain x =
        List.exists domains ~f:(fun (d, _, _) -> Ident.tvar_equal d x)
      in
      (* types: the classes of the union-find, numbered in order of first
         use *)
      let class_ids = Hashtbl.Poly.create () in
      let class_of node =
        let r = find node in
        match Hashtbl.find class_ids r with
        | Some c -> c
        | None ->
            let c = Hashtbl.length class_ids in
            Hashtbl.set class_ids ~key:r ~data:c;
            c
      in
      let placeholder k = Ident.Tvar (sprintf "gap_%d" k) in
      let items = ref [] and seen = Hash_set.Poly.create () in
      let add_item phi slots feature =
        let key =
          Formula.str_of phi ^ "|"
          ^ String.concat_array ~sep:"," (Array.map slots ~f:(fun (c, _) -> string_of_int c))
        in
        if not (Hash_set.mem seen key) then (
          Hash_set.add seen key;
          items :=
            { ap_phi = phi; ap_slots = slots; ap_feature = feature; ap_comp = None }
            :: !items)
      in
      (* a literal [cell_literals] reads as well: one [Int] index, read
         directly in [select(A, i)] of array parameters [A] *)
      let one_index_cell others vs occs =
        match vs with
        | [ (_, (_, s)) ] ->
            Term.is_int_sort s
            && List.for_all occs ~f:(fun (_, pos) ->
                Set.exists others ~f:(fun a ->
                    Option.value_map (Map.Poly.find params a) ~default:false
                      ~f:T_array.is_sarray
                    && String.equal pos (sprintf "%s[0/0]" (Ident.name_of_tvar a))))
        | _ -> false
      in
      let reads = ref Set.Poly.empty in
      (* the access-path literals and their complements, as pairs *)
      let pairs =
        List.filter_map raw ~f:(fun (atm, neg, others, vs, occs) ->
            if Set.for_all others ~f:is_domain then None
            else (
              reads := Set.union !reads others;
              let sub =
                Map.Poly.of_alist_exn
                @@ List.mapi vs ~f:(fun k (x, (_, s)) ->
                    (x, Term.mk_var (placeholder k) s))
              in
              let slots =
                Array.of_list
                @@ List.map vs ~f:(fun (_, (node, s)) -> (class_of node, s))
              in
              let feature = not (one_index_cell others vs occs) in
              Some
                ( List.map (closure atm neg) ~f:(Formula.subst sub),
                  slots,
                  feature )))
      in
      List.iter pairs ~f:(fun (phis, slots, feature) ->
          List.iter phis ~f:(fun phi -> add_item phi slots feature));
      let n_cells = List.length !items in
      (* index-free literals *)
      let scalars =
        scalar_literals
          (Map.Poly.of_alist_reduce q.args ~f:(fun s _ -> s))
          ~excluded:Set.Poly.empty (body_literals q.body)
      in
      List.iter scalars ~f:(fun phi -> add_item phi [||] false);
      List.iter q.args ~f:(fun (a, s) ->
          match s with
          | T_array.SArray (si, T_bool.SBool)
            when index_sort si && (not (is_domain a)) && Set.mem !reads a ->
              let ta = Term.mk_var a s in
              let empty = T_array.mk_const_array si T_bool.SBool (T_bool.mk_false ()) in
              let feature = not (Term.is_int_sort si) in
              add_item (Formula.mk_atom (T_bool.mk_eq ta empty)) [||] feature;
              add_item (Formula.mk_atom (T_bool.mk_neq ta empty)) [||] feature
          | _ -> ());
      let pool = Array.of_list (List.rev !items) in
      let n = Array.length pool in
      if n_cells = 0 || not (Array.exists pool ~f:(fun it -> it.ap_feature)) then ([], [])
      else (
        (* complements, by printed form at the same placeholders *)
        let index_of = Hashtbl.Poly.create () in
        Array.iteri pool ~f:(fun k it ->
            Hashtbl.set index_of ~key:(Formula.str_of it.ap_phi) ~data:k);
        Array.iter pool ~f:(fun it ->
            let neg =
              match it.ap_phi with
              | Formula.UnaryOp (Formula.Not, Formula.Atom (atm, _), _) ->
                  complement_of atm true
              | Formula.Atom (atm, _) -> complement_of atm false
              | phi -> Formula.mk_neg phi
            in
            match Hashtbl.find index_of (Formula.str_of neg) with
            | Some k when Array.equal (fun (c1, _) (c2, _) -> c1 = c2)
                            pool.(k).ap_slots it.ap_slots ->
                it.ap_comp <- Some k
            | _ -> ());
        let class_sort = Hashtbl.Poly.create () in
        Array.iter pool ~f:(fun it ->
            Array.iter it.ap_slots ~f:(fun (c, s) ->
                Hashtbl.set class_sort ~key:c ~data:s));
        let class_domains c =
          List.filter domains ~f:(fun (d, _, _) ->
              match
                Hashtbl.find class_ids
                  (find (sprintf "P%s[0/0]" (Ident.name_of_tvar d)))
              with
              | Some c' -> c = c'
              | None -> false)
        in
        let var c k = Ident.Tvar (sprintf "gac_%d_%d" c k) in
        let build lits eqs counts =
          let tvar c k = Term.mk_var (var c k) (Hashtbl.find_exn class_sort c) in
          let vars =
            List.concat_map (Map.Poly.to_alist counts) ~f:(fun (c, m) ->
                List.init m ~f:(fun k -> (c, k)))
          in
          let disj =
            List.map lits ~f:(fun (i, vs) ->
                let it = pool.(i) in
                Formula.subst
                  (Map.Poly.of_alist_exn
                  @@ List.mapi vs ~f:(fun k (c, v) -> (placeholder k, tvar c v)))
                  it.ap_phi)
            @ List.map eqs ~f:(fun (c, a, b) -> Formula.eq (tvar c a) (tvar c b))
          in
          if List.is_empty vars then Formula.or_of disj
          else
            let guards =
              List.concat_map vars ~f:(fun (c, k) ->
                  List.map (class_domains c) ~f:(fun (d, s, si) ->
                      Formula.mk_atom
                        (T_bool.mk_eq
                           (T_array.mk_select si T_bool.SBool (Term.mk_var d s)
                              (tvar c k))
                           (T_bool.mk_true ()))))
            in
            Formula.mk_forall
              (List.map vars ~f:(fun (c, k) ->
                   (var c k, Hashtbl.find_exn class_sort c)))
            @@ Formula.mk_imply (Formula.and_of guards) (Formula.or_of disj)
        in
        (* the renamings within types of a clause's variables, when there
           are at most 720 *)
        let rec perms = function
          | [] -> [ [] ]
          | l ->
              List.concat_map l ~f:(fun x ->
                  List.map
                    (perms (List.filter l ~f:(fun y -> y <> x)))
                    ~f:(fun p -> x :: p))
        in
        let renamings counts =
          let total =
            Map.Poly.fold counts ~init:1 ~f:(fun ~key:_ ~data:m acc ->
                let rec fact k = if k <= 1 then 1 else k * fact (k - 1) in
                acc * fact m)
          in
          if total > 720 then [ Fn.id ]
          else
            Map.Poly.fold counts ~init:[ Fn.id ] ~f:(fun ~key:c ~data:m acc ->
                List.concat_map acc ~f:(fun f ->
                    List.map (perms (List.init m ~f:Fn.id)) ~f:(fun p ->
                        let arr = Array.of_list p in
                        fun (c', v) -> if c' = c then (c', arr.(v)) else f (c', v))))
        in
        let canon_key lits eqs counts =
          List.map (renamings counts) ~f:(fun r ->
              let lits =
                List.sort ~compare:Stdlib.compare
                  (List.map lits ~f:(fun (i, vs) -> (i, List.map vs ~f:r)))
              in
              let eqs =
                List.sort ~compare:Stdlib.compare
                  (List.map eqs ~f:(fun (c, a, b) ->
                       let _, a' = r (c, a) and _, b' = r (c, b) in
                       (c, min a' b', max a' b')))
              in
              (lits, eqs))
          |> List.min_elt ~compare:Stdlib.compare
          |> Option.value_exn
          |> fun (lits, eqs) ->
          String.concat ~sep:";"
            (List.map lits ~f:(fun (i, vs) ->
                 sprintf "%d(%s)" i
                   (String.concat_map_list ~sep:"," vs ~f:(fun (c, v) ->
                        sprintf "%d.%d" c v)))
            @ List.map eqs ~f:(fun (c, a, b) -> sprintf "=%d.%d.%d" c a b))
        in
        let emitted = Hash_set.Poly.create () in
        let tier_out = Array.create ~len:4 [] and tier_count = Array.create ~len:4 0 in
        let emit tier lits eqs counts =
          let key = canon_key lits eqs counts in
          if not (Hash_set.mem emitted key) then (
            Hash_set.add emitted key;
            if tier_count.(tier) >= limit then raise Ap_full;
            tier_out.(tier) <- build lits eqs counts :: tier_out.(tier);
            tier_count.(tier) <- tier_count.(tier) + 1)
        in
        (* restricted-growth numberings of the slots of [items], per type *)
        let rec numberings counts acc = function
          | [] -> [ (List.rev acc, counts) ]
          | (i, slots) :: rest ->
              let rec slot counts vs = function
                | [] -> [ (List.rev vs, counts) ]
                | (c, _) :: more ->
                    let m = Option.value (Map.Poly.find counts c) ~default:0 in
                    List.concat_map (List.init (m + 1) ~f:Fn.id) ~f:(fun v ->
                        let counts =
                          if v = m then Map.Poly.set counts ~key:c ~data:(m + 1)
                          else counts
                        in
                        slot counts ((c, v) :: vs) more)
              in
              List.concat_map (slot counts [] (Array.to_list slots))
                ~f:(fun (vs, counts) -> numberings counts ((i, vs) :: acc) rest)
        in
        (* multisets of [m] pool indices, non-decreasing, an index repeated
           only when its literal has slots *)
        let rec multisets m from =
          if m = 0 then [ [] ]
          else
            List.concat_map (List.range from n) ~f:(fun i ->
                let next =
                  if Array.is_empty pool.(i).ap_slots then i + 1 else i
                in
                List.map (multisets (m - 1) next) ~f:(fun rest -> i :: rest))
        in
        (* sets of [e] index equalities, increasing, between distinct
           variables of one type *)
        let equalities e counts =
          let pairs =
            List.concat_map (Map.Poly.to_alist counts) ~f:(fun (c, m) ->
                List.concat_map (List.init m ~f:Fn.id) ~f:(fun a ->
                    List.filter_map (List.init m ~f:Fn.id) ~f:(fun b ->
                        if a < b then Some (c, a, b) else None)))
          in
          let rec choose e l =
            if e = 0 then [ [] ]
            else
              match l with
              | [] -> []
              | x :: rest ->
                  List.map (choose (e - 1) rest) ~f:(fun r -> x :: r)
                  @ choose e rest
          in
          choose e pairs
        in
        let tautology lits =
          List.exists lits ~f:(fun (i, vs) ->
              List.count lits ~f:(fun (j, ws) ->
                  i = j && Stdlib.(vs = ws)) > 1
              || Option.value_map pool.(i).ap_comp ~default:false ~f:(fun k ->
                  List.exists lits ~f:(fun (j, ws) -> j = k && Stdlib.(vs = ws))))
        in
        let tier_of l = if l <= 2 then 0 else 1 in
        List.iter [ 1; 2; 3 ] ~f:(fun l ->
            try
              for m = l downto 1 do
                List.iter (multisets m 0) ~f:(fun ms ->
                    if List.exists ms ~f:(fun i -> pool.(i).ap_feature) then
                      List.iter
                        (numberings Map.Poly.empty []
                           (List.map ms ~f:(fun i -> (i, pool.(i).ap_slots))))
                        ~f:(fun (lits, counts) ->
                          if not (tautology lits) then
                            List.iter (equalities (l - m) counts) ~f:(fun eqs ->
                                emit (tier_of l) lits eqs counts)))
              done
            with Ap_full -> ());
        (List.rev tier_out.(0), List.rev tier_out.(1)))

(* [split_disjunction_problem ~limit ~clause_limit ~access_paths muclp]:
   [muclp] with each greatest fixpoint's declared candidates replaced by its
   [split_disjunctions] (at most [limit]) followed by its [universal_clauses]
   (at most [clause_limit]) and, with [access_paths], its [access_path_clauses]
   of one or two literals (at most [clause_limit]), and every other
   predicate's by none; the problems of the later tiers (with
   [access_paths], one: each greatest fixpoint's [access_path_clauses] of
   three literals, at most [clause_limit]; none without, or when no
   predicate has one); and the numbers of each generated per predicate (only
   those with some): split disjunctions, universal clauses, access-path
   clauses of tier 1 and of tier 2.  Read with [of_muclp], they give the
   generated atoms apart from the declared ones, which the caller passes as
   [PCSP.Params.late_candidate_atoms] and [later_candidate_atoms]: the
   Houdini pre-pass tries the declared atoms alone first, then each tier
   added.  No candidate at all when both limits are [<= 0]. *)
let split_disjunction_problem ?(access_paths = false) ~limit ~clause_limit
    (muclp : MuCLP.Problem.t) :
    MuCLP.Problem.t * MuCLP.Problem.t list * (Ident.pvar * int * int * int * int) list =
  let preds, later, counts =
    List.unzip3
    @@ List.map muclp.preds ~f:(fun (q : MuCLP.Pred.t) ->
        let split = if limit <= 0 then [] else split_disjunctions ~limit q in
        let clauses =
          if clause_limit <= 0 then []
          else universal_clauses ~limit:clause_limit q
        in
        let ap1, ap2 =
          if access_paths && clause_limit > 0 then
            access_path_clauses ~limit:clause_limit q
          else ([], [])
        in
        let later = { q with candidates = ap2 } in
        let count =
          ( q.name,
            List.length split,
            List.length clauses,
            List.length ap1,
            List.length ap2 )
        in
        let some = not (List.is_empty split && List.is_empty clauses
                        && List.is_empty ap1 && List.is_empty ap2) in
        ( { q with candidates = split @ clauses @ ap1 },
          later,
          if some then Some count else None ))
  in
  let later =
    if List.for_all later ~f:(fun (q : MuCLP.Pred.t) -> List.is_empty q.candidates)
    then []
    else [ { muclp with preds = later } ]
  in
  ({ muclp with preds }, later, List.filter_opt counts)
