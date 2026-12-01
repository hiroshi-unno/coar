open Core
open Ast
open Ast.Logic
open Kind
open Common.Ext

type random_info = {
  name : Ident.tvar;
  random_ex_bound : int;
  random_ex_size : int;
}

type preds_argnames_map = (Ident.pvar, Ident.tvar list) Map.Poly.t

(* Why the preprocessor gave an eliminated predicate the definition it did.
   The definitions are of two logical kinds and the term alone does not say
   which: [Forced], [LbValid] and [UbUnsat] are *implied* by the original
   clauses, so a checker can re-derive them with one query; the rest only
   preserve satisfiability -- every model of the original problem can be
   *changed* to satisfy them -- which is a forall-exists statement no single
   query expresses, and what a checker can verify instead is the rule's own
   side condition. *)
type elim_reason =
  | Forced  (** [P := lb] because [lb <=> ub] is valid *)
  | LbValid  (** [P := true] because the lower bound is valid *)
  | UbUnsat  (** [P := false] because the upper bound is unsatisfiable *)
  | OneSidedNoLB  (** [P := false]: no positive occurrence, so [P] may shrink *)
  | OneSidedNoUB  (** [P := true]: no negative occurrence, so [P] may grow *)
  | TrivKind  (** [P := true]: an NWF/Parity family member on no cycle *)
  | Underivable
      (** [P := false]: an ordinary or well-founded unknown that no clause can
          derive, read syntactically from the clauses' atoms *)
  | FnOneSided
      (** an [FN] predicate that every clause used only as a premise, replaced
          by an existential over its result: no definition is recorded, because
          the witness is *chosen* per argument tuple and need not be expressible
      *)
  | Unused  (** the residue after the other steps: no constraint mentions it *)
[@@deriving yojson]

let str_of_elim_reason = function
  | Forced -> "lb <=> ub valid"
  | LbValid -> "lower bound valid"
  | UbUnsat -> "upper bound unsatisfiable"
  | OneSidedNoLB -> "no positive occurrence"
  | OneSidedNoUB -> "no negative occurrence"
  | TrivKind -> "family member on no cycle"
  | Underivable -> "no clause derives it"
  | FnOneSided -> "one-sided functional predicate, replaced by an existential"
  | Unused -> "unconstrained residue"

type t = {
  (* unknowns *)
  senv : sort_env_map; (* Identifier -> sort *)
  arg_original_names : preds_argnames_map;
  kind_map : Kind.map;
  (* defined *)
  id : int option;
  fenv : LogicOld.FunEnv.t;
  declared_measures : (Ident.tvar, LogicOld.Term.t) Map.Poly.t;
  dtenv : LogicOld.DTEnv.t;
  sol_space : SolSpace.t;
  messenger : Common.Messenger.t option;
  args_record : (Ident.pvar, bool array * Logic.Sort.t list) Map.Poly.t;
  sol_for_eliminated : Logic.term_subst_map;
  elimination_reasons : (Ident.tvar, elim_reason * int) Map.Poly.t;
  (* why each entry of [sol_for_eliminated] was given its definition, and
         in which order the steps committed: a checker needs the reason to know
         which of the two conditions above to apply, and the order because
         the steps compose -- a one-sided elimination removes every clause
         mentioning its predicate, so the condition of a later one is visible
         only once those clauses are gone.  A missing entry means the step did
         not record one. *)
  (* definitions of the predicates removed by resolution or renamed to their
     complement ([p := fun x. not p'(x)]); unlike [sol_for_eliminated] they
     mention other predicates and are only used to complete the final answer,
     never folded into a candidate, whose entries must be closed formulas *)
  sol_for_resolved : (Ident.tvar, Logic.term Lazy.t) Map.Poly.t;
  complements : (Ident.tvar, Ident.tvar * Logic.term) Map.Poly.t;
      (* each unknown [p] renamed to its complement, with its copy [p'] and
         the definition [fun x. not p'(x)] recorded for it in
         [sol_for_resolved].  Read where a candidate of the renamed problem
         leaves the solver (the partial-solution exchange), which translates
         it back to [p]'s name so that the receiver, which relates unknowns
         to its own predicates by name, sees what it would see without the
         renaming.  Empty for every problem nothing renamed. *)
  erasure_trail : (Ident.pvar, ([ `RAF | `FAR ] * int list) list) Map.Poly.t;
      (* the dimension reducer's committed erasures per predicate, in order:
         the phase (RAF: the predicate is only queried at fresh values there,
         so the reduced predicate is [exists x. P]; FAR: only defined at fresh
         values, [forall x. P]) and the erased positions by original index.
         Lets a checker define the reduced predicate from the original one. *)
  stable_clauses : ClauseSet.t;
  partial_sol_targets : (Ident.tvar, random_info Set.Poly.t) Map.Poly.t;
  dep_graph : (Ident.tvar, Ident.tvar_set) Map.Poly.t;
  candidate_atoms : (Ident.tvar, candidate_atoms) Map.Poly.t;
      (* atoms the input declared as candidates for an unknown (hints for the
         hypothesis space, never constraints); see [candidate_atoms_at] *)
  late_candidate_atoms : (Ident.tvar, candidate_atoms) Map.Poly.t;
      (* atoms a caller generated from the input for an unknown, beside the
         declared ones (hints like them, never constraints): every reader of
         [candidate_atoms_at] sees them after the declared atoms, and only
         [declared_candidate_atoms_at] leaves them out, for a consumer that
         tries the declared atoms alone first (the Houdini pre-pass).  Kept,
         moved and read exactly as [candidate_atoms]; empty for every
         problem no caller generated atoms for *)
  later_candidate_atoms : (Ident.tvar, candidate_atoms) Map.Poly.t list;
      (* further tiers of generated atoms, in order, after
         [late_candidate_atoms] (its tier 1; these are tiers 2, 3, ...):
         hints like them, kept and moved alike, read by [candidate_atoms_at]
         after the tiers before them, and left out by [candidate_atoms_upto]
         below their level, for a consumer that tries the smaller tiers alone
         first (the Houdini pre-pass).  Empty for every problem no caller
         split its generated atoms into tiers *)
  template_tiers : (Ident.tvar, int list) Map.Poly.t;
      (* a tier per argument position of an unknown, lower to be read first by
         the first candidate solutions (a hint for the hypothesis space, never
         a constraint; see [template_tiers_at]).  Empty for every problem no
         caller gave a priority to. *)
  template_shapes : (Ident.tvar, int * int) Map.Poly.t;
      (* for a well-founded unknown, the shape [(nl, np)] -- lexicographic
         components and pieces -- its ranking template starts from instead of
         the configured one when the configured one is smaller (a hint for the
         order in which the hypothesis space is searched, never a constraint;
         see [template_shape_at]).  Empty for every problem no caller gave a
         shape to. *)
  dq_universals : dq_universals;
      (* the dependency structure of a problem built in memory with universal
         symbols (a functor verified against its signature); see
         [dq_universals] *)
  refuted_leaf : (LogicOld.Formula.t * LogicOld.model) option;
      (* the evidence behind a constraint [false] that preprocessing put in
         place of a refuted one, when the refuting step kept it: a formula
         without an unknown, read with its free variables universal, which
         the step found false in every model and had derived from the problem
         by steps that preserve unsatisfiability (resolution, the substitution
         of an eliminated predicate's definition, unfolding), with the
         countermodel the solver gave for it ([[]] when the step kept none, as
         when the eliminator drops a pure clause found not valid).  So it is a
         refutation of the problem it travels with exactly as certain as the
         [unsat] that rests on it.  Set once, by the first step that refutes
         ([with_refuted_leaf]); read only to build the payload of an [unsat]
         answer, never to decide one.  [None] for every problem no such step
         refuted, and a reader may not conclude anything from its absence. *)
}

(* The candidate atoms declared for one unknown: a parameter list and atoms
   over it.  The atoms may also mention symbols the whole problem shares --
   universally quantified functions and constants -- but no other variable.
   They are hints: nothing asserts them, so they cannot change which
   interpretations satisfy the problem, and every use of one (a qualifier, a
   first candidate) is validated against the clauses like anything else the
   synthesizer proposes.

   The parameter list is the unknown's signature when the entry was made.  A
   preprocessing step that drops argument positions of an unknown and keeps its
   name records them in [args_record] and leaves this entry alone;
   [candidate_atoms_at] applies the record.  A step that replaces an unknown by
   a new one over some of its arguments moves the entry
   ([move_candidate_atoms]).  An unknown eliminated outright keeps its entry,
   which then names nothing in [senv] and is never read.  Any other change of
   signature is caught by comparing sorts at the use site, and the atoms are
   then not used rather than read at the wrong positions. *)
and candidate_atoms = LogicOld.sort_env_list * LogicOld.Formula.t list

(* The universal symbols of a problem whose clauses already carry them in
   their solved form, recorded so that the problem can be written back in the
   syntax that states them ([declare-forall-sort], [declare-forall-fun],
   [declare-dep-exists-fun]).

   The clauses do not need this record to mean what they mean: a universal
   function is an ordinary term variable of every clause that mentions it
   (array-sorted when it has arguments), universally quantified there, and an
   unknown that depends on it takes it as a leading argument -- which is the
   form the SMT-LIB2 reader builds from the declarations.  A universal sort is
   a sort variable of the clauses.  What the clauses alone cannot say is which
   leading arguments are dependencies, so a printer without this record writes
   an equivalent plain Horn problem over array-sorted arguments.

   Contract: every unknown [p] in [dep_args] is applied, in every clause, with
   the variables of [dep_args p] (in that order, at the sorts [forall_funs]
   gives them) as its first arguments; every name in [dep_args p] is in
   [forall_funs]; [forall_sorts] are sort variables no step may instantiate.
   A step that changes an unknown's arguments (argument filtering in
   preprocessing) breaks the first clause, and the printer checks it rather
   than trusting it.  Empty for every problem not built that way. *)
and dq_universals = {
  forall_sorts : Ident.svar list;
  forall_funs : LogicOld.sort_env_list;
  dep_args : (Ident.tvar, Ident.tvar list) Map.Poly.t;
}

let empty_dq_universals =
  { forall_sorts = []; forall_funs = []; dep_args = Map.Poly.empty }

let is_empty_dq_universals u =
  List.is_empty u.forall_sorts && List.is_empty u.forall_funs
  && Map.Poly.is_empty u.dep_args

let id = Atomic.make 0
let new_id () = Option.some (Atomic.fetch_and_add id 1 + 1)
let is_kind t is_kind tvar : bool = is_kind @@ Map.Poly.find_exn t.kind_map tvar

(* The unknowns are two maps keyed alike, with [senv ⊆ dom(kind_map)] maintained
   by hand: [make] establishes it and every [{ params with senv = ... }] can
   break it.  The converse is *not* an invariant -- [Kind.kind_map_of_nwf]
   registers every NWF/Parity tag pair up front, most of which never enter
   [senv] -- so this checks the one direction that holds.  Drift in it fails
   in two different ways depending on the reader: [kindpvs_of_aux] filters
   silently, [is_kind] above raises from [find_exn].  This measurement is what
   to have before the two maps are merged into one. *)
let unknowns_without_kind t =
  Set.diff (Map.key_set t.senv) (Map.key_set t.kind_map)
let tvars_of senv : Ident.tvar list = Map.Poly.keys senv

let str_of_arg_original_names ~pvar_sep ~tvar_sep ~pvar_tvar_delim
    arg_original_names =
  arg_original_names |> Map.Poly.to_alist
  |> List.map ~f:(fun (key, data) ->
      Ident.str_of_pvar key ^ pvar_tvar_delim
      ^ Ident.str_of_tvar_list ~sep:tvar_sep data)
  |> String.concat ~sep:pvar_sep

let mk_random_info name random_ex_bound random_ex_size =
  { name; random_ex_bound; random_ex_size }

let empty =
  {
    senv = Map.Poly.empty;
    arg_original_names = Map.Poly.empty;
    id = None;
    messenger = None;
    sol_space = Map.Poly.empty;
    kind_map = Map.Poly.empty;
    fenv = Map.Poly.empty;
    declared_measures = Map.Poly.empty;
    dtenv = Map.Poly.empty;
    args_record = Map.Poly.empty;
    sol_for_eliminated = Map.Poly.empty;
    elimination_reasons = Map.Poly.empty;
    sol_for_resolved = Map.Poly.empty;
    complements = Map.Poly.empty;
    erasure_trail = Map.Poly.empty;
    stable_clauses = Set.Poly.empty;
    partial_sol_targets = Map.Poly.empty;
    dep_graph = Map.Poly.empty;
    candidate_atoms = Map.Poly.empty;
    late_candidate_atoms = Map.Poly.empty;
    later_candidate_atoms = [];
    template_tiers = Map.Poly.empty;
    template_shapes = Map.Poly.empty;
    dq_universals = empty_dq_universals;
    refuted_leaf = None;
  }

let make ?(arg_original_names = Map.Poly.empty) ?(kind_map = Map.Poly.empty)
    ?(fenv = Map.Poly.empty) ?(dtenv = Map.Poly.empty) ?(id = None)
    ?(declared_measures = Map.Poly.empty)
    ?(messenger = None) ?(sol_space = Map.Poly.empty)
    ?(args_record = Map.Poly.empty) ?(sol_for_eliminated = Map.Poly.empty)
    ?(elimination_reasons = Map.Poly.empty) ?(sol_for_resolved = Map.Poly.empty)
    ?(erasure_trail = Map.Poly.empty) ?(stable_clauses = Set.Poly.empty)
    ?(partial_sol_targets = Map.Poly.empty) ?(dep_graph = Map.Poly.empty)
    ?(candidate_atoms = Map.Poly.empty)
    ?(late_candidate_atoms = Map.Poly.empty) ?(later_candidate_atoms = [])
    ?(template_tiers = Map.Poly.empty)
    ?(template_shapes = Map.Poly.empty) ?(dq_universals = empty_dq_universals) ?(refuted_leaf = None) senv =
  let kind_map =
    Map.Poly.fold senv ~init:kind_map ~f:(fun ~key ~data:_ acc ->
        if Map.Poly.mem acc key then acc
        else Map.Poly.add_exn acc ~key ~data:Ord)
  in
  {
    senv;
    arg_original_names;
    kind_map;
    id;
    messenger;
    sol_space;
    fenv;
    declared_measures;
    dtenv;
    args_record;
    sol_for_eliminated;
    elimination_reasons;
    sol_for_resolved;
    complements = Map.Poly.empty;
    erasure_trail;
    stable_clauses;
    partial_sol_targets;
    dep_graph;
    candidate_atoms;
    late_candidate_atoms;
    later_candidate_atoms;
    template_tiers;
    template_shapes;
    dq_universals;
    refuted_leaf;
  }

(* [params] recording [leaf] as the evidence of a refutation
   ([refuted_leaf]), unless an earlier step recorded one: the first refutation
   is the one whose [false] the problem carries.  The caller guarantees that
   [leaf]'s formula was derived from the problem [params] belongs to and is
   false in every model, which [leaf]'s countermodel, when not empty,
   witnesses. *)
let with_refuted_leaf params leaf =
  match params.refuted_leaf with
  | Some _ -> params
  | None -> { params with refuted_leaf = Some leaf }

(* Drop the positions [keep] rejects from a candidate-atom entry: the parameter
   list loses them and so does every atom that mentions one, since an atom about
   an argument the unknown no longer has cannot be read at any position of the
   new signature.  An atom mentioning only kept parameters is unchanged. *)
let restrict_candidate_atoms ((xs, atoms) : candidate_atoms) ~(keep : int -> bool)
    : candidate_atoms =
  let kept, dropped = List.partition_tf (List.mapi xs ~f:(fun i x -> (i, x)))
      ~f:(fun (i, _) -> keep i) in
  let dropped = Set.Poly.of_list @@ List.map dropped ~f:(fun (_, (x, _)) -> x) in
  ( List.map kept ~f:snd,
    List.filter atoms ~f:(fun phi ->
        Set.are_disjoint dropped (LogicOld.Formula.tvs_of phi)) )

(* Sorts in candidate entries can contain collection-bearing extensible
   constructors such as [SPoly], so polymorphic equality is not total on this
   public boundary.  The structural key is exact for the built-in sorts; an
   unsupported extension is conservatively treated as different. *)
let candidate_sort_equal s1 s2 =
  phys_equal s1 s2
  ||
  try
    Sexp.equal
      (LogicOld.Datatype.structural_sort_key s1)
      (LogicOld.Datatype.structural_sort_key s2)
  with exn_ when not (Common.Timer.is_async exn_) -> false

(* [p]'s entry in [map] ([candidate_atoms] or [late_candidate_atoms]) read
   against its current argument sorts [sorts]: [args_record] (positions a
   reducer erased, by position in the signature the entry was made for)
   applied first, then the sorts compared.  [None] when there is no entry,
   and also when the sorts disagree -- a signature change nothing recorded,
   after which reading the atoms positionally would put them at the wrong
   arguments. *)
let entry_at map t (p : Ident.tvar) (sorts : LogicOld.Sort.t list) :
    candidate_atoms option =
  match Map.Poly.find map p with
  | None -> None
  | Some ((xs, _) as entry) ->
      let ((xs', _) as entry) =
        match Map.Poly.find t.args_record (Ident.tvar_to_pvar p) with
        | Some (arr, _) when Array.length arr = List.length xs ->
            restrict_candidate_atoms entry ~keep:(Array.get arr)
        | _ -> entry
      in
      if
        List.length xs' = List.length sorts
        && List.for_all2_exn xs' sorts ~f:(fun (_, s1) s2 ->
               candidate_sort_equal s1 s2)
      then Some entry
      else None

(* [p]'s declared atoms alone ([candidate_atoms]), read as
   [candidate_atoms_at] reads them, without the generated ones
   ([late_candidate_atoms]) *)
let declared_candidate_atoms_at t p sorts = entry_at t.candidate_atoms t p sorts

(* The late entry's atoms over the declared entry's parameters [xs]: renamed
   positionally when the two lists name them differently (both entries are
   made over one signature and moved together, so their lists agree in length
   and sorts; an entry that does not is not read). *)
let late_atoms_over xs (ys, late) =
  if List.equal (fun (x, _) (y, _) -> Ident.tvar_equal x y) xs ys then Some late
  else if
    List.length xs = List.length ys
    && List.for_all2_exn xs ys ~f:(fun (_, s1) (_, s2) ->
           candidate_sort_equal s1 s2)
  then
    let map =
      Map.Poly.of_alist_reduce ~f:(fun t _ -> t)
      @@ List.map2_exn ys xs ~f:(fun (y, _) (x, s) ->
             (y, LogicOld.Term.mk_var x s))
    in
    Some (List.map late ~f:(LogicOld.Formula.subst map))
  else None

(* The generated tiers of [t] in order: [late_candidate_atoms] (tier 1),
   then each of [later_candidate_atoms] *)
let generated_tiers t = t.late_candidate_atoms :: t.later_candidate_atoms

(* The candidate atoms of [p] read against its current argument sorts
   [sorts]: [args_record] (positions a reducer erased, by position in the
   signature the entry was made for) applied first, then the sorts compared.
   [None] when there is no entry, and also when the sorts disagree -- a
   signature change nothing recorded, after which reading the atoms
   positionally would put them at the wrong arguments.  The declared atoms
   come first, then the generated ones tier by tier ([late_candidate_atoms],
   then [later_candidate_atoms]); [~upto:k] reads the generated tiers 1 .. k
   only ([0]: the declared atoms alone), and without it every tier is read.
   With no generated entry for [p] in the tiers read, the result is the
   declared entry itself (physically), so a problem without generated atoms
   reads exactly what it read before they existed. *)
let candidate_atoms_upto ?upto t (p : Ident.tvar) (sorts : LogicOld.Sort.t list) :
    candidate_atoms option =
  let tiers =
    match upto with
    | None -> generated_tiers t
    | Some k -> List.take (generated_tiers t) k
  in
  List.fold tiers ~init:(declared_candidate_atoms_at t p sorts)
    ~f:(fun acc tier ->
      match (acc, entry_at tier t p sorts) with
      | acc, None -> acc
      | None, (Some _ as late) -> late
      | Some (xs, atoms), Some late_entry -> (
          match late_atoms_over xs late_entry with
          | Some late -> Some (xs, atoms @ late)
          | None -> Some (xs, atoms)))

let candidate_atoms_at t p sorts = candidate_atoms_upto t p sorts

(* whether any unknown has generated atoms ([late_candidate_atoms] or a later
   tier) *)
let has_late_candidate_atoms t =
  List.exists (generated_tiers t) ~f:(Fn.non Map.Poly.is_empty)

(* the number of generated tiers ([1 + List.length later_candidate_atoms]),
   [0] when there is no generated atom at all *)
let generated_tier_count t =
  if has_late_candidate_atoms t then List.length (generated_tiers t) else 0

(* The atoms of [p]'s entry that [candidate_atoms_at t p sorts] does not
   return: those mentioning a position [args_record] erased, or every atom
   when the sorts disagree.  Read only to report what a reader loses; empty
   when there is no entry.  ([candidate_atoms_at] filters without rebuilding,
   so the atoms it returns are physically those of the entry.) *)
let candidate_atoms_unread_at t (p : Ident.tvar) (sorts : LogicOld.Sort.t list)
    : LogicOld.Formula.t list =
  let unread map =
    match Map.Poly.find map p with
    | None -> []
    | Some (_, atoms) -> (
        match entry_at map t p sorts with
        | None -> atoms
        | Some (_, read) ->
            List.filter atoms ~f:(fun a ->
                not (List.mem read a ~equal:phys_equal)))
  in
  unread t.candidate_atoms @ List.concat_map (generated_tiers t) ~f:unread

(* Carry an entry across a step that drops the positions [keep] rejects when
   the dropped arguments are determined by the kept ones.  [defs ys], given
   the entry's parameters as terms [ys], lists [(i, t)] for dropped positions
   [i] whose argument equals [t] in every model of the new problem's
   definition of the old unknown ([t] closed, or over other parameters of
   [ys]).  Under that contract [S'(kept) = S(xs[t/x_i])] maps solutions to
   solutions and back, so an atom [phi] of the old unknown is the atom
   [phi[t/x_i]] of the new one, implied by every solution exactly when [phi]
   was.  [t] may mention a parameter that is itself dropped and defined: the
   substitution is applied until no defined parameter is left, at most once
   per definition, which terminates whenever the definitions are acyclic (the
   callers' definitions are).  Returns the restricted entry and the atoms that
   still mention a dropped parameter -- those with no definition -- which are
   not carried.  An atom mentioning no dropped parameter is unchanged. *)
let carry_candidate_atoms ((xs, atoms) : candidate_atoms) ~(keep : int -> bool)
    ~(defs : LogicOld.Term.t list -> (int * LogicOld.Term.t) list) :
    candidate_atoms * LogicOld.Formula.t list =
  let ys = List.map xs ~f:(fun (x, s) -> LogicOld.Term.mk_var x s) in
  let map =
    List.filter_map (defs ys) ~f:(fun (i, t) ->
        if keep i then None
        else Option.map (List.nth xs i) ~f:(fun (x, _) -> (x, t)))
    |> Map.Poly.of_alist_reduce ~f:(fun t _ -> t)
  in
  let dom = Map.key_set map in
  let rec go n phi =
    if n <= 0 || Set.are_disjoint dom (LogicOld.Formula.tvs_of phi) then phi
    else go (n - 1) (LogicOld.Formula.subst map phi)
  in
  let atoms =
    if Map.Poly.is_empty map then atoms
    else List.map atoms ~f:(go (Map.Poly.length map))
  in
  let ((_, kept) as entry) = restrict_candidate_atoms (xs, atoms) ~keep in
  (* [restrict_candidate_atoms] filters without rebuilding, so the atoms it
     keeps are physically those of [atoms] *)
  (entry, List.filter atoms ~f:(fun a -> not (List.mem kept a ~equal:phys_equal)))

(* [q] replaces [p] over the positions of [p]'s current signature that [keep]
   accepts, in order: [q]'s entry is [p]'s, carried across the drop
   ([carry_candidate_atoms] with [defs], by default none: an atom over a
   dropped position is then lost).  [p]'s current sorts are needed to read its
   entry ([candidate_atoms_at]).  [on_lost] receives the atoms that could not
   be carried (called only when there are some), so that a caller can say so
   in its trace rather than drop them silently. *)
let move_candidate_atoms ?(defs = fun _ -> []) ?(on_lost = fun _ -> ()) t
    ~(from : Ident.tvar) ~(sorts : LogicOld.Sort.t list) ~(to_ : Ident.tvar)
    ~(keep : int -> bool) =
  (* the declared and the generated entries ([late_candidate_atoms]) are
     moved alike, each on its own *)
  let move map =
    match entry_at map t from sorts with
    | None -> map
    | Some ((xs, atoms) as entry) ->
        (* the phase account's act counters: an atom over a dropped position
           that was substituted ("cand-carry/carried") or lost
           ("cand-carry/lost"); nothing reads them to decide *)
        let dropped =
          Set.Poly.of_list
          @@ List.filter_mapi xs ~f:(fun i (x, _) ->
                 if keep i then None else Some x)
        in
        let over_dropped =
          List.count atoms ~f:(fun phi ->
              not (Set.are_disjoint dropped (LogicOld.Formula.tvs_of phi)))
        in
        let entry, lost = carry_candidate_atoms entry ~keep ~defs in
        for _ = 1 to over_dropped - List.length lost do
          Common.PhaseTime.event "cand-carry/carried"
        done;
        List.iter lost ~f:(fun _ -> Common.PhaseTime.event "cand-carry/lost");
        if not (List.is_empty lost) then on_lost lost;
        Map.Poly.set map ~key:to_ ~data:entry
  in
  let candidate_atoms = move t.candidate_atoms in
  let late_candidate_atoms = move t.late_candidate_atoms in
  let later = List.map t.later_candidate_atoms ~f:move in
  if
    phys_equal candidate_atoms t.candidate_atoms
    && phys_equal late_candidate_atoms t.late_candidate_atoms
    && List.for_all2_exn later t.later_candidate_atoms ~f:phys_equal
  then t
  else
    {
      t with
      candidate_atoms;
      late_candidate_atoms;
      later_candidate_atoms = later;
    }

(* The tiers of [p] read against its current arity [arity]: as for
   [candidate_atoms_at], the positions a reducer erased ([args_record], by
   position in the signature the entry was made for) are dropped first, then
   the length compared.  [None] when there is no entry or the lengths
   disagree: a signature change nothing recorded, after which a positional
   reading would give a tier to the wrong argument.  Since the tiers are a
   hint, [None] only means that every argument is read from the start. *)
let template_tiers_at t (p : Ident.tvar) ~(arity : int) : int list option =
  match Map.Poly.find t.template_tiers p with
  | None -> None
  | Some tiers ->
      let tiers =
        match Map.Poly.find t.args_record (Ident.tvar_to_pvar p) with
        | Some (arr, _) when Array.length arr = List.length tiers ->
            List.filteri tiers ~f:(fun i _ -> arr.(i))
        | _ -> tiers
      in
      if List.length tiers = arity then Some tiers else None

(* The shape [(nl, np)] recorded for [p] in [template_shapes], if any.  Only
   a hint: a template that reads it starts its search at a shape at least as
   large, and every candidate is still checked against the clauses, so
   [None] and any [Some] admit the same answers. *)
let template_shape_at t (p : Ident.tvar) : (int * int) option =
  Map.Poly.find t.template_shapes p

(* [q] replaces [p] over the positions of [p]'s current signature (of arity
   [arity]) that [keep] accepts, in order: [q]'s tiers are [p]'s at those
   positions; nothing changes when [p] has no readable entry.  The companion
   of [move_candidate_atoms], called where it is. *)
let move_template_tiers t ~(from : Ident.tvar) ~(arity : int) ~(to_ : Ident.tvar)
    ~(keep : int -> bool) =
  match template_tiers_at t from ~arity with
  | None -> t
  | Some tiers ->
      {
        t with
        template_tiers =
          Map.Poly.set t.template_tiers ~key:to_
            ~data:(List.filteri tiers ~f:(fun i _ -> keep i));
      }
