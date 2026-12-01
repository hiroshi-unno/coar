open Core
open Common.Ext
open Ast
open Ast.LogicOld

(* Refuting a problem by running its clauses forward on literal values.

   The procedure.  A clause [phi \/ P(h) \/ ~Q_1(b_1) \/ ... \/ ~Q_n(b_n)]
   (at most one head atom, every atom an application of an unknown, a pure
   part [phi] that mentions no unknown) is read as the rule "if the guard
   [g = not phi] holds and each [Q_j(b_j)] holds, then [P(h)] holds", or, with
   no head, as a goal that no such instance may satisfy.  Starting from the
   clauses with no body atom, each rule is INSTANTIATED at literal tuples
   already derived for its body atoms (none for a fact): every variable of a
   body argument that is a variable takes the tuple's value there; every
   further variable must be fixed by an equation [y = t] among the top-level
   conjuncts of [g] whose right-hand side is ground once the values found so
   far are put in, or by a body argument whose only variable not yet valued is
   [y] and that is affine in it with a coefficient that makes the solution
   unique (1 or -1 for an integer [y], any nonzero one for a real [y]; see
   [solve_arg] in [instantiate]), the two closed together; the guard, the
   body arguments that are not variables and the head arguments are then
   evaluated.  An instance
   whose guard evaluates true, whose remaining body arguments evaluate to the
   tuple's values and whose head arguments evaluate to literals FIRES: a head
   atom gives a new tuple, and a goal gives a refutation.  Anything else --
   a variable no equation fixes (an input the clauses leave open), a guard or
   argument that does not evaluate to a literal (a term the theory leaves
   open, a quantifier, a symbol the evaluator does not fold) -- leaves the
   instance UNDETERMINED: it derives nothing and is counted.  New tuples are
   processed in the order found (breadth first), each one instantiating every
   rule with a body atom of its predicate against the tuples processed so far,
   until a goal fires, no new tuple is left (the clauses' least model has been
   reached as far as these rules derive it), or the budget of instances is
   spent.  The evaluation is [Evaluator.simplify], whose floating-point
   folding is exact (binary32, binary64 and x86's extended format under
   round-to-nearest-even;
   [Evaluator.fold_fp_app]), plus the structural equality of two
   floating-point literals, which is the equality of their canonical bit
   patterns (a literal of a format is one of its values, the one NaN
   included, and [+0] and [-0] are two).

   Where it pays.  A loop whose initial state is a constant and whose step is
   a function of the state computes, from its one fact, one tuple per
   iteration and no more: a refutation [k] iterations deep costs [2k]
   instances, each a substitution and an evaluation, where a symbolic search
   (the unfolding levels, or the counterexamples of the CEGIS loop) has to
   reach that depth through a solver.  A loop that divides a binary32 value by
   1.6 until it stops moving is refuted at its 219th iteration this way.

   Why a refutation is sound.  A fired instance is the clause at one valuation
   [s] of its variables.  If, in a model [M] of the background theory, every
   fired instance's guard holds at [s] and its argument terms take the tuples'
   values, then every derived tuple holds in [M] under every interpretation of
   the unknowns that satisfies the clauses (by induction along the
   derivation), and the fired goal is false there under each of them; so no
   interpretation satisfies the problem in [M].  The evaluator's word that the
   instances hold is not taken: before [refute] reports a refutation, the
   conjunction of every instance on the derivation (the guard at [s], each body
   argument equal to its tuple's value, each head argument equal to its
   tuple's value) is asked of Z3 as a VALIDITY question.  Only [`Valid] is
   read, and it says the derivation holds in every model, which is the
   definition's "no model admits an interpretation" for each model at once.
   So the evaluator and the matching decide only which instances are tried;
   an evaluation that a theory's model does not fix (a division by zero folded
   to a value, say) makes the question invalid and the refutation is dropped.

   What it does not do.  It never concludes [sat]: reaching a fixpoint with no
   goal fired says nothing, since undetermined instances and the clauses it
   does not read are not accounted for.  A clause with two head atoms or a
   pure part that mentions an unknown is not read, which only weakens the
   refutation: the derivation needs only the clauses it uses to hold.  It
   chooses no value: a variable that no equation fixes leaves its instance
   undetermined, so a loop with a nondeterministic input is not run.

   Contract.  [refute ~budget ~check unknowns clauses] evaluates at most
   [budget] instances and asks [check] at most once, on a ground formula; it
   returns [Refuted d] only when [check] answered [`Valid] on the conjunction
   of the instances of [d], and [d] ends with a goal instance.  It keeps no
   state between calls and draws no fresh name. *)

(** the literal key of a value: equal keys for two literals of one sort exactly
    when they are the same value, for the literal kinds listed (each kept in a
    canonical form: an integer or a rational by its number, a word by its
    width and number, a floating-point literal by its canonical bit pattern,
    a constructor by its name and its arguments' keys); [None] for any other
    term.  Linear in the size of the term: the key is written into one buffer.
    Built by concatenating each constructor's argument keys, it copied every
    suffix once per enclosing constructor, so the key of a list of [k]
    elements cost [k^2] characters, and a run deriving lists one element
    longer per instance spent minutes on its keys within an instance budget
    of thousands. *)
let literal_key (t : Term.t) : string option =
  let buf = Buffer.create 16 in
  let rec add (t : Term.t) : bool =
    match t with
    | Term.FunApp (T_fp.FPNum (f, b), [], _) ->
        Buffer.add_string buf
          (sprintf "fp%s:%s" (IeeeFloat.str_of_fmt f) (Z.to_string b));
        true
    | Term.FunApp (T_int.Int z, [], _) ->
        Buffer.add_char buf 'i';
        Buffer.add_string buf (Z.to_string z);
        true
    | Term.FunApp (T_real.Real q, [], _) ->
        Buffer.add_char buf 'r';
        Buffer.add_string buf (Q.to_string q);
        true
    | Term.FunApp (T_bv.BVNum (size, z), [], _) ->
        Buffer.add_string buf
          (sprintf "bv%s:%s"
             (match size with Some w -> Int.to_string w | None -> "?")
             (Z.to_string z));
        true
    | _ when T_bool.is_true t ->
        Buffer.add_char buf 'T';
        true
    | _ when T_bool.is_false t ->
        Buffer.add_char buf 'F';
        true
    | Term.FunApp (T_dt.DTCons (name, _, _), args, _) ->
        Buffer.add_string buf name;
        Buffer.add_char buf '(';
        let ok =
          List.for_alli args ~f:(fun i a ->
              if i > 0 then Buffer.add_char buf ',';
              add a)
        in
        Buffer.add_char buf ')';
        ok
    | _ -> false
  in
  if add t then Some (Buffer.contents buf) else None

(** whether [literal_key t] is [Some _], without building the key *)
let rec is_literal (t : Term.t) =
  match t with
  | Term.FunApp
      ( (T_fp.FPNum _ | T_int.Int _ | T_real.Real _ | T_bv.BVNum _),
        [],
        _ ) ->
      true
  | _ when T_bool.is_true t || T_bool.is_false t -> true
  | Term.FunApp (T_dt.DTCons _, args, _) -> List.for_all args ~f:is_literal
  | _ -> false

(** [interned_key ids t]: a key for the literal [t] that is equal for two
    literals exactly when their [literal_key]s are, of a size bounded by one
    constructor's arity: a constructor's key names its arguments by the ids
    [ids] gives their keys (a table local to one run, ids allocated in order,
    so injective).  What a run keeps per derived tuple: the full keys of a
    run deriving ever longer lists would hold [k] characters for the [k]-th
    tuple, quadratic memory over the run.  [None] exactly when [t] is no
    literal. *)
let rec interned_key (ids : (string, int) Hashtbl.t) (t : Term.t) :
    string option =
  match t with
  | Term.FunApp (T_dt.DTCons (name, _, _), args, _) ->
      Option.map
        (Option.all (List.map args ~f:(interned_key ids)))
        ~f:(fun ks ->
          name ^ "("
          ^ String.concat ~sep:","
              (List.map ks ~f:(fun k ->
                   "#"
                   ^ Int.to_string
                       (Hashtbl.find_or_add ids k ~default:(fun () ->
                            Hashtbl.length ids))))
          ^ ")")
  | _ -> literal_key t

(** the literal a closed term evaluates to, or [None] *)
let value (t : Term.t) : Term.t option =
  if is_literal t then Some t
  else
    let t' = Evaluator.simplify_term t in
    if is_literal t' then Some t' else None

(* every atom [a = b] or [a != b] between two floating-point literals replaced
   by its truth value: structural equality of floating-point values is the
   equality of their canonical bit patterns, which [Evaluator.simplify] does
   not decide for two distinct literals *)
let decide_fp_literal_eqs phi =
  Formula.map_atom phi ~f:(fun atm ->
      match atm with
      | Atom.App (Predicate.Psym ((T_bool.Eq | T_bool.Neq) as p), [ t1; t2 ], _)
        when T_fp.is_fpnum t1 && T_fp.is_fpnum t2 -> (
          match (literal_key t1, literal_key t2) with
          | Some k1, Some k2 ->
              let same = String.equal k1 k2 in
              let b =
                match p with T_bool.Eq -> same | _ -> not same
              in
              if b then Formula.mk_true () else Formula.mk_false ()
          | _ -> Formula.mk_atom atm)
      | _ -> Formula.mk_atom atm)

(** the truth value of a closed formula, or [None].  Each atom is first
    simplified on its own, positively, and replaced by [true] or [false] when
    that decides it: [Evaluator.simplify] leaves a NEGATED atom whose
    predicate has no negated form (a floating-point comparison or
    classification) as it is, arguments included, so [not (fp.eq a b)] of two
    literals would stay undecided.  Exact: an atom is replaced by an
    equivalent formula. *)
let truth (phi : Formula.t) : bool option =
  let decided p =
    if Formula.is_true p then Some true
    else if Formula.is_false p then Some false
    else None
  in
  let atoms_decided =
    Formula.map_atom phi ~f:(fun atm ->
        let a = decide_fp_literal_eqs (Evaluator.simplify (Formula.mk_atom atm)) in
        match decided (Evaluator.simplify a) with
        | Some true -> Formula.mk_true ()
        | Some false -> Formula.mk_false ()
        | None -> Formula.mk_atom atm)
  in
  let p = Evaluator.simplify atoms_decided in
  match decided p with
  | Some b -> Some b
  | None -> decided (Evaluator.simplify (decide_fp_literal_eqs p))

(** a clause as a rule: its head ([None] for a goal), its body atoms, its
    guard [not phi] (as given and simplified), and the guard's disjuncts
    each split into conjuncts *)
type rule = {
  index : int;
  head : (Ident.pvar * Term.t list) option;
  body : (Ident.pvar * Term.t list) list;
  guard : Formula.t;
  alternatives : Formula.t list list;
  vars : Ident.tvar Set.Poly.t;
}

let rule_of unknowns index ((_, ps, ns, phi) : ClauseOld.t) =
  if not (UnfoldRefute.pure_known unknowns phi) then None
  else
    let apps l =
      Option.all
        (List.map (Set.to_list l) ~f:(fun a ->
             Option.map (UnfoldRefute.pvar_args a) ~f:(fun (p, _, ts) ->
                 (p, ts))))
    in
    match (apps ps, apps ns) with
    | Some ([] as hs), Some body | Some ([ _ ] as hs), Some body ->
        let guard = Formula.mk_neg phi in
        let g = Evaluator.simplify_neg phi in
        let vars =
          Set.Poly.union_list
            (Formula.tvs_of phi
            :: List.concat_map (hs @ body) ~f:(fun (_, ts) ->
                   List.map ts ~f:Term.tvs_of))
        in
        Some
          {
            index;
            head = List.hd hs;
            body;
            guard;
            alternatives =
              List.map (Formula.disjuncts_list_of g) ~f:Formula.conjuncts_list_of;
            vars;
          }
    | _ -> None

type tuple = { pvar : Ident.pvar; args : Term.t list; key : string }

(** one fired instance: the rule, the valuation of its variables, and the ids
    of the tuples its body atoms were matched with *)
type step = { rule : rule; sub : (Ident.tvar, Term.t) Map.Poly.t; premises : int list }

(** [Undetermined why]: [why] says which part did not evaluate, for traces *)
type instance =
  | Fires of (Ident.tvar, Term.t) Map.Poly.t * Term.t list
  | Blocked
  | Undetermined of string

let key_of_args ids pvar args =
  Option.map
    (Option.all (List.map args ~f:(interned_key ids)))
    ~f:(fun ks -> Ident.name_of_pvar pvar ^ "(" ^ String.concat ~sep:"," ks ^ ")")

(* the rule at the body tuples [vals] (one per body atom): the valuation and
   head values when it fires *)
let instantiate (r : rule) (vals : Term.t list list) : instance =
  let exception Stop of instance in
  try
    (* body arguments: a variable takes the value, or must agree with it;
       any other argument is an obligation checked after evaluation *)
    let env, obligations =
      List.fold2_exn r.body vals ~init:(Map.Poly.empty, [])
        ~f:(fun acc (_, args) vs ->
          List.fold2_exn args vs ~init:acc ~f:(fun (env, obl) a v ->
              match a with
              | Term.Var (x, _, _) -> (
                  match Map.Poly.find env x with
                  | None -> (Map.Poly.set env ~key:x ~data:v, obl)
                  | Some v' ->
                      if
                        Option.equal String.equal (literal_key v)
                          (literal_key v')
                      then (env, obl)
                      else raise (Stop Blocked))
              | _ -> (env, (a, v) :: obl)))
    in
    let ground env t = Set.is_subset (Term.tvs_of t) ~of_:(Map.key_set env) in
    (* a body argument [a] matched with the value [v] whose only variable not
       yet valued is [y], with [a] affine in [y]: once the valued variables are
       put in, [a] is [c * y + t'] with [t'] ground.  Bound here:
       - [y] of sort Int and [c] = 1 or -1: [y = c * (v - t')], the only
         integer solution of [c * y + t' = v];
       - [y] of sort Real and any rational [c <> 0]: [y = (v - t') / c], the
         only solution.
       Left unbound: any other [c] for an integer [y] (where [c * y + t' = v]
       has one solution or none), bit-vectors (wrapping arithmetic), an [a]
       where [y] occurs under an operator [AffineTerm.exact_coeff_of] does not
       read through (a product of two terms that both depend on [y], a
       division, a conversion between sorts, an uninterpreted function), and
       an [a] with two or more variables not yet valued; [t'] and the solution
       must also evaluate to literals.  The obligation [a = v] stays in
       [obligations] and is checked after evaluation like any other, and the
       refutation's validity question includes it, so a binding the
       evaluator got wrong is caught there; being the unique solution, the
       binding loses no instance the bare-variable matching would have
       fired.  Without it, a goal clause whose body argument is [-1 + x]
       (what predicate elimination leaves after inlining an update) has
       [x] unvalued at every instance and never fires. *)
    let solve_arg env (a, v) =
      match Set.to_list (Set.diff (Term.tvs_of a) (Map.key_set env)) with
      | [ y ] -> (
          match
            List.find_map
              (Set.to_list (Term.term_sort_env_of a))
              ~f:(fun (y', s) -> if Ident.tvar_equal y y' then Some s else None)
          with
          | Some ((T_int.SInt | T_real.SReal) as sort) -> (
              let a_env = Term.subst env a in
              let rest () =
                value
                  (Term.subst (Map.Poly.singleton y (T_irb.zero_of sort)) a_env)
              in
              let rhs =
                match AffineTerm.exact_coeff_of y sort a_env with
                | Some (Value.Int c) when Z.(Compare.(c = one)) ->
                    Option.map (rest ()) ~f:(fun t' -> T_int.mk_sub v t')
                | Some (Value.Int c) when Z.(Compare.(c = minus_one)) ->
                    Option.map (rest ()) ~f:(fun t' -> T_int.mk_sub t' v)
                | Some (Value.Real c) when not Q.(equal c zero) ->
                    Option.map (rest ()) ~f:(fun t' ->
                        T_real.mk_rdiv (T_real.mk_rsub v t') (T_real.mk_real c))
                | _ -> None
              in
              Option.bind rhs ~f:(fun rhs ->
                  Option.map (value rhs) ~f:(fun w -> (y, w))))
          | _ -> None)
      | _ -> None
    in
    let solve env conjs =
      let rec loop env0 =
        let env =
          List.fold obligations ~init:env0 ~f:(fun env ob ->
              match solve_arg env ob with
              | Some (y, w) -> Map.Poly.set env ~key:y ~data:w
              | None -> env)
        in
        let env' =
          List.fold conjs ~init:env ~f:(fun env c ->
              if not (Formula.is_eq c) then env
              else
                let t1, t2, _ = Formula.let_eq c in
                let try_def y t =
                  if Map.Poly.mem env y || not (ground env t) then None
                  else Option.map (value (Term.subst env t)) ~f:(fun v -> (y, v))
                in
                match
                  match (t1, t2) with
                  | Term.Var (y, _, _), t -> (
                      match try_def y t with
                      | Some d -> Some d
                      | None -> (
                          match t with
                          | Term.Var (y2, _, _) -> try_def y2 t1
                          | _ -> None))
                  | t, Term.Var (y, _, _) -> try_def y t
                  | _ -> None
                with
                | Some (y, v) -> Map.Poly.set env ~key:y ~data:v
                | None -> env)
        in
        if Map.Poly.length env' = Map.Poly.length env0 then env' else loop env'
      in
      loop env
    in
    let attempt conjs =
      let env = solve env conjs in
      let open_vars = Set.diff r.vars (Map.key_set env) in
      if not (Set.is_empty open_vars) then
        Undetermined
          ("no value for "
          ^ String.concat ~sep:","
              (List.map (Set.to_list open_vars) ~f:Ident.name_of_tvar))
      else
        let g = Formula.subst env r.guard in
        match truth g with
        | None -> Undetermined ("guard " ^ Formula.str_of (Evaluator.simplify g))
        | Some false -> Blocked
        | Some true -> (
            let agrees =
              List.map obligations ~f:(fun (a, v) ->
                  Option.map (value (Term.subst env a)) ~f:(fun w ->
                      Option.equal String.equal (literal_key v) (literal_key w)))
            in
            if List.exists agrees ~f:(Option.equal Bool.equal (Some false)) then
              Blocked
            else if List.exists agrees ~f:Option.is_none then
              Undetermined "a body argument"
            else
              match r.head with
              | None -> Fires (env, [])
              | Some (_, hs) -> (
                  match Option.all (List.map hs ~f:(fun h -> value (Term.subst env h))) with
                  | Some vs -> Fires (env, vs)
                  | None ->
                      Undetermined
                        ("head "
                        ^ String.concat ~sep:","
                            (List.map hs ~f:(fun h ->
                                 Term.str_of
                                   (Evaluator.simplify_term (Term.subst env h)))))))
    in
    (* the first alternative (a disjunct of the guard) that fires; else
       undetermined if any was, else blocked *)
    List.fold_until r.alternatives ~init:Blocked
      ~f:(fun acc conjs ->
        match attempt conjs with
        | Fires _ as f -> Stop f
        | Undetermined _ as u -> Continue u
        | Blocked -> Continue acc)
      ~finish:Fn.id
  with Stop i -> i

type stats = {
  rules : int;  (** clauses read as rules *)
  tuples : int;  (** distinct tuples derived *)
  instances : int;  (** instances evaluated (the budget's unit) *)
  undetermined : int;  (** instances left undetermined *)
  depth : int;  (** steps on the derivation of a refutation, else 0 *)
  check_s : float;  (** time of the validity check *)
}

type outcome =
  | Refuted  (** a goal fired and the check proved its derivation *)
  | Check_failed of string  (** a goal fired; the check did not answer [`Valid] *)
  | Saturated  (** no new tuple, no goal fired *)
  | Exhausted  (** the budget ran out *)
  | No_facts  (** no fact fired: nothing to run *)

let str_of_outcome = function
  | Refuted -> "refuted"
  | Check_failed why -> "check-failed(" ^ why ^ ")"
  | Saturated -> "saturated"
  | Exhausted -> "exhausted"
  | No_facts -> "no-facts"

(** the conjunction of the instances on a derivation: each step's guard at its
    valuation, each body argument equal to its premise's value, each head
    argument equal to the derived value *)
let derivation_formula (tuples : tuple array) (steps : (step * int option) list) =
  Formula.and_of
  @@ List.concat_map steps ~f:(fun (s, produced) ->
         let sub = s.sub in
         (Formula.subst sub s.rule.guard
         :: List.concat
              (List.map2_exn s.rule.body s.premises ~f:(fun (_, args) id ->
                   List.map2_exn args tuples.(id).args ~f:(fun a v ->
                       Formula.eq (Term.subst sub a) v))))
         @
         match (s.rule.head, produced) with
         | Some (_, hs), Some id ->
             List.map2_exn hs tuples.(id).args ~f:(fun h v ->
                 Formula.eq (Term.subst sub h) v)
         | _ -> [])

let refute ?(print = fun _ -> ()) ~budget
    ~(check : Formula.t -> [ `Valid | `Other of string ]) unknowns
    (clauses : ClauseOld.t list) : outcome * stats =
  let rules = List.filter_mapi clauses ~f:(rule_of unknowns) in
  let tuples = Queue.create () (* tuple, step that produced it *) in
  let seen = Hashtbl.Poly.create () (* global-ok: local to one call of [refute] *) in
  (* the ids of the literal keys of the derived tuples' arguments ([interned_key]) *)
  let ids = Hashtbl.create (module String) (* global-ok: local to one call of [refute] *) in
  (* processed tuple ids per unknown name, newest first *)
  let processed = Hashtbl.Poly.create () (* global-ok: local to one call of [refute] *) in
  let instances = ref 0 and undetermined = ref 0 (* global-ok: local to one call of [refute] *) in
  let goal = ref None (* global-ok: local to one call of [refute] *) in
  let stats ?(depth = 0) ?(check_s = 0.) () =
    {
      rules = List.length rules;
      tuples = Queue.length tuples;
      instances = !instances;
      undetermined = !undetermined;
      depth;
      check_s;
    }
  in
  let exception Out of [ `Goal | `Budget ] in
  let fire r vals premises =
    if !instances >= budget then raise (Out `Budget);
    incr instances;
    match instantiate r vals with
    | Blocked -> ()
    | Undetermined why ->
        incr undetermined;
        if !undetermined <= 3 then
          print
          @@ lazy
               (sprintf "[ground-run] clause %d undetermined: %s" r.index why)
    | Fires (sub, hvs) -> (
        let step = { rule = r; sub; premises } in
        match r.head with
        | None ->
            goal := Some step;
            raise (Out `Goal)
        | Some (p, _) -> (
            match key_of_args ids p hvs with
            | None ->
                incr undetermined;
                if !undetermined <= 3 then
                  print
                  @@ lazy
                       (sprintf "[ground-run] clause %d: a head value is no literal"
                          r.index)
            | Some key ->
                if not (Hashtbl.Poly.mem seen key) then (
                  Hashtbl.Poly.set seen ~key ~data:(Queue.length tuples);
                  Queue.enqueue tuples ({ pvar = p; args = hvs; key }, step))))
  in
  let ended =
    try
      List.iter rules ~f:(fun r ->
          if List.is_empty r.body && Option.is_some r.head then fire r [] []);
      if Queue.is_empty tuples then `No_facts
      else
        let next = ref 0 in
        while !next < Queue.length tuples do
          let id = !next in
          incr next;
          let t, _ = Queue.get tuples id in
          let name = Ident.name_of_pvar t.pvar in
          Hashtbl.Poly.update processed name ~f:(function
            | None -> [ id ]
            | Some ids -> id :: ids);
          List.iter rules ~f:(fun r ->
              List.iteri r.body ~f:(fun j (q, _) ->
                  if Ident.pvar_equal q t.pvar then
                    (* every combination of processed tuples at the other
                       positions, the new tuple at [j] *)
                    let rec combos i acc =
                      if i = List.length r.body then
                        let ids = List.rev acc in
                        fire r
                          (List.map ids ~f:(fun k ->
                               (fst (Queue.get tuples k)).args))
                          ids
                      else if i = j then combos (i + 1) (id :: acc)
                      else
                        let q', _ = List.nth_exn r.body i in
                        List.iter
                          (Option.value ~default:[]
                             (Hashtbl.Poly.find processed (Ident.name_of_pvar q')))
                          ~f:(fun k -> combos (i + 1) (k :: acc))
                    in
                    combos 0 []))
        done;
        `Saturated
    with Out e -> (e :> [ `Goal | `Budget | `No_facts | `Saturated ])
  in
  match ended with
  | `No_facts -> (No_facts, stats ())
  | `Saturated -> (Saturated, stats ())
  | `Budget -> (Exhausted, stats ())
  | `Goal ->
      let goal = Option.value_exn !goal in
      let arr = Array.of_list (List.map (Queue.to_list tuples) ~f:fst) in
      let steps_of = Array.of_list (List.map (Queue.to_list tuples) ~f:snd) in
      (* the tuples the goal rests on, closed under premises; ids grow along
         every derivation, so ascending ids is an order of derivation *)
      let needed = Hash_set.Poly.create () in
      let rec need id =
        if not (Hash_set.mem needed id) then (
          Hash_set.add needed id;
          List.iter steps_of.(id).premises ~f:need)
      in
      List.iter goal.premises ~f:need;
      let ids = List.sort (Hash_set.to_list needed) ~compare:Int.compare in
      let steps =
        List.map ids ~f:(fun id -> (steps_of.(id), Some id)) @ [ (goal, None) ]
      in
      let depth = List.length steps in
      let phi = derivation_formula arr steps in
      print
      @@ lazy
           (sprintf
              "[ground-run] a goal fired after %d instance(s), %d tuple(s); \
               checking its derivation of %d step(s)"
              !instances (Array.length arr) depth);
      let t0 = Common.Clock.now_s () in
      let res = check phi in
      let check_s = Common.Clock.now_s () -. t0 in
      let outcome =
        match res with `Valid -> Refuted | `Other why -> Check_failed why
      in
      (outcome, stats ~depth ~check_s ())

let str_of_stats s =
  sprintf "rules=%d tuples=%d instances=%d undetermined=%d depth=%d check_s=%.3f"
    s.rules s.tuples s.instances s.undetermined s.depth s.check_s
