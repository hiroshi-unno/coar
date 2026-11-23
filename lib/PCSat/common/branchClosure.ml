open Core
open Common.Ext
open Ast
open Ast.LogicOld

(* Refuting a constraint problem with functional and well-founded unknowns by
   one quantifier-free question over a forward closure of clause instances.

   The question.  Let [I] be a finite set of instances of the clauses, each
   clause at a substitution of closed terms for all its variables; the terms
   may contain free constants [C].  Its encoding [E(I)] is the conjunction of
   the instances in which every ordinary unknown [P] becomes an uninterpreted
   Boolean-valued function symbol, every atom [F(a, v)] of a functional
   unknown becomes [v = f_F(a)] for an uninterpreted function symbol [f_F],
   and every atom [R(s, t)] of a well-founded unknown becomes the atom of an
   uninterpreted symbol [R] together with [R(s, t) => rho_R(s) > rho_R(t)],
   for an integer-valued uninterpreted [rho_R] per well-founded unknown.  The
   question is [E(I) /\ A], where [A] is a formula over [C] and the theory's
   symbols only (no unknown, no [f_F]) that Z3 has shown satisfiable; [A] is
   [true] when no such formula is at hand.

   Why [unsat] refutes the problem.  Let [M] and values [c] of [C] be a model
   of [A] (Z3's [sat] answer for [A] gives one).  Suppose the problem had a
   solution in [M]: read each [P] as its relation, each [f_F] as the function
   whose graph [F] is (a functional unknown's relation is total and
   single-valued in its last position), each [R] as its relation and [rho_R]
   as a numbering, decreasing along [R], of the finitely many tuples the terms
   of [I] denote at [c]: [R] restricted to them is finite and acyclic, being
   well-founded, so a topological numbering exists.  Every instance holds at
   [c], being an instance of a clause the solution satisfies, and so does
   every rank constraint, so [E(I) /\ A] would have a model.  So an [unsat]
   answer (no model of the theory satisfies it) leaves [M] without a solution,
   and the problem is unsatisfiable.  This holds for every choice of [I] and
   of [A]: which instances are built only decides how strong the question is,
   never whether its [unsat] is sound.  In particular the simplification that
   prunes and matches instances below is never trusted for the answer: each
   instance is encoded as the clause at its substitution, unsimplified.

   What it finds.  A refutation that branches: a head with several atoms (a
   scheduler's choice among copies) and a value of a functional unknown are
   choices of a model of [E(I)], so a closed tree of derivations over [I], one
   branch per choice, each ending at a violated goal or a cycle of a
   well-founded unknown, makes [E(I)] unsatisfiable.  It cannot find a
   refutation whose depth grows with a functional unknown's value or that
   needs an infinite chain of a well-founded unknown: neither has a finite set
   of instances.

   Which instances: a forward closure in rounds.  Round 0 instantiates the
   clauses with no body atom of a non-functional unknown (facts, and goals
   with no such atom); round [k] instantiates every clause with such atoms at
   the head atoms of earlier rounds, at least one of them from round [k - 1].
   An instance's substitution starts from the matched body atoms' arguments;
   then the clause's guard (the negation of its pure part) is searched for
   its live disjuncts, one disjunction split at a time, each part simplified
   under what the conjuncts taken so far solve: an equation [y = t] whose
   other side is closed gives [y := t], an integer equation linear in its one
   open variable with coefficient 1 or -1 is solved for it, a functional
   atom [F(a, v)] with [a] closed gives [v := f_F(a)], and a Boolean variable
   that only one truth value keeps from simplifying a conjunct to false takes
   that value.  A part that
   simplifies to false gives no instance.  A Boolean variable still open is
   taken both ways; then one open variable at a time (and the solving again)
   gets a value: in a fact, a free constant of its own instance (the SYMBOLIC
   seeding, whose disjunct at the substitution is added to [A]) or each
   integer literal of the clauses and its neighbours (the LITERAL seeding); in
   any other clause, a free constant named after the clause and the variable.
   The head atoms of every instance, their arguments simplified, are the
   round's derived atoms; a head with several atoms derives each.  The
   question is asked after every round from the second on.

   Contract.  [refute] builds at most [max_instances] instances in at most
   [rounds] rounds per seeding and asks at most [rounds + 2] questions per
   seeding through [ask]; it returns [Refuted] only when [ask] answered
   ["unsat"] for [E(I) /\ A] after answering ["sat"] for [A] (or with [A]
   [true]).  It keeps no state between calls; its free constants carry a
   reserved prefix and a counter local to the call. *)

type kind = Ordinary | Functional | Wellfounded

let pred_symbol p = Ident.Tvar ("branch_closure_p#" ^ Ident.name_of_pvar p)
let fn_symbol p = Ident.Tvar ("branch_closure_f#" ^ Ident.name_of_pvar p)
let rank_symbol p = Ident.Tvar ("branch_closure_rho#" ^ Ident.name_of_pvar p)

type app = { pvar : Ident.pvar; sorts : Sort.t list; args : Term.t list }

type rule = {
  index : int;
  heads : app list;
  body : app list;  (** atoms of ordinary and well-founded unknowns *)
  fns : app list;  (** atoms of functional unknowns in the body *)
  phi : Formula.t;  (** the pure part: the clause is [phi \/ heads \/ ~body] *)
  guard : Formula.t;  (** [~phi], simplified *)
  vars : (Ident.tvar * Sort.t) list;
}

let app_of (atm : Atom.t) =
  match atm with
  | Atom.App (Predicate.Var (p, sorts), ts, _) ->
      Some { pvar = p; sorts; args = ts }
  | _ -> None

let rule_of ~kind_of unknowns index ((_, ps, ns, phi) : ClauseOld.t) =
  if not (UnfoldRefute.pure_known unknowns phi) then None
  else
    match
      ( Option.all (List.map (Set.to_list ps) ~f:app_of),
        Option.all (List.map (Set.to_list ns) ~f:app_of) )
    with
    | Some heads, Some bodies ->
        let fns, body =
          List.partition_tf bodies ~f:(fun a ->
              match kind_of a.pvar with Functional -> true | _ -> false)
        in
        let guard = Evaluator.simplify_neg phi in
        let vars =
          Set.to_list
          @@ Set.Poly.union_list
               (Formula.term_sort_env_of phi
               :: List.concat_map (heads @ bodies) ~f:(fun a ->
                   List.map a.args ~f:(fun t -> Term.term_sort_env_of t)))
        in
        let vars =
          List.dedup_and_sort vars ~compare:(fun (x, _) (y, _) ->
              Ident.tvar_compare x y)
        in
        Some { index; heads; body; fns; phi; guard; vars }
    | _ -> None

let key_of_terms ts = String.concat ~sep:"," (List.map ts ~f:Term.str_of)
let atom_key p ts = Ident.name_of_pvar p ^ "(" ^ key_of_terms ts ^ ")"

(* the encoding of an atom (above) *)
let enc_atom ~kind_of (a : app) (ts : Term.t list) =
  match kind_of a.pvar with
  | Functional ->
      let sargs = List.drop_last_exn a.sorts and sret = List.last_exn a.sorts in
      Formula.eq (List.last_exn ts)
        (Term.mk_fvar_app (fn_symbol a.pvar) sargs sret (List.drop_last_exn ts))
  | Ordinary | Wellfounded ->
      Formula.of_bool_term
        (Term.mk_fvar_app (pred_symbol a.pvar) a.sorts T_bool.SBool ts)

let rank_axiom (a : app) (ts : Term.t list) =
  let n = List.length ts / 2 in
  let s, t = List.split_n ts n in
  let srts = List.take a.sorts n in
  let rho xs = Term.mk_fvar_app (rank_symbol a.pvar) srts T_int.SInt xs in
  Formula.mk_imply
    (Formula.of_bool_term
       (Term.mk_fvar_app (pred_symbol a.pvar) a.sorts T_bool.SBool ts))
    (Formula.mk_atom (T_int.mk_gt (rho s) (rho t)))

(* [simp_term] only chooses terms; a failure to simplify keeps the term *)
let simp_term t =
  try Evaluator.simplify_term t
  with exn_ when not (Common.Timer.is_async exn_) -> t

let is_false_under sub phi =
  match Evaluator.simplify (Formula.subst sub phi) with
  | p -> Formula.is_false p
  | exception exn_ when not (Common.Timer.is_async exn_) -> false

(* whether [t] is closed under [sub]: every variable is substituted or is
   one of this module's symbols (a free constant, or the name of an applied
   symbol where [Term.tvs_of] reports it) *)
let closed sub t =
  Set.for_all (Term.tvs_of t) ~f:(fun x ->
      Map.Poly.mem sub x
      || String.is_prefix (Ident.name_of_tvar x) ~prefix:"branch_closure_")

let is_bool s = Stdlib.( = ) s T_bool.SBool

(* the variables [conjs] fixes, given [sub] (above), to a fixpoint *)
(* an integer equation [t1 = t2] in which exactly one variable open under
   [sub] occurs, linearly with coefficient 1 or -1, and every other part is
   closed: [sub] with that variable defined *)
let linear sub t1 t2 =
  if not (T_int.is_sint t1 && T_int.is_sint t2) then None
  else
    let m, us, c = BoundHoist.comb Z.one t1 Z.minus_one t2 in
    let m = Map.Poly.filter m ~f:(fun a -> not (Z.equal a Z.zero)) in
    match
      List.filter (Map.Poly.to_alist m) ~f:(fun (y, _) ->
          not (closed sub (Term.mk_var y T_int.SInt)))
    with
    | [ (y, a) ]
      when Z.equal (Z.abs a) Z.one
           && List.for_all us ~f:(fun (_, u) -> closed sub u) ->
        let rest = (Map.Poly.remove m y, us, c) in
        let t = BoundHoist.rebuild (BoundHoist.scale (Z.neg a) rest) in
        Some (Map.Poly.set sub ~key:y ~data:(simp_term (Term.subst sub t)))
    | _ -> None

let solve (r : rule) conjs sub =
  let rec loop sub =
    let sub' =
      List.fold r.fns ~init:sub ~f:(fun sub a ->
          match List.last_exn a.args with
          | Term.Var (v, _, _)
            when (not (Map.Poly.mem sub v))
                 && List.for_all (List.drop_last_exn a.args) ~f:(closed sub) ->
              Map.Poly.set sub ~key:v
                ~data:
                  (Term.mk_fvar_app (fn_symbol a.pvar)
                     (List.drop_last_exn a.sorts)
                     (List.last_exn a.sorts)
                     (List.map (List.drop_last_exn a.args) ~f:(fun t ->
                          simp_term (Term.subst sub t))))
          | _ -> sub)
    in
    let sub' =
      List.fold conjs ~init:sub' ~f:(fun sub c ->
          if not (Formula.is_eq c) then sub
          else
            let t1, t2, _ = Formula.let_eq c in
            let def y t =
              if Map.Poly.mem sub y || not (closed sub t) then None
              else
                Some
                  (Map.Poly.set sub ~key:y ~data:(simp_term (Term.subst sub t)))
            in
            match
              match t1 with Term.Var (y, _, _) -> def y t2 | _ -> None
            with
            | Some s -> s
            | None -> (
                match
                  match t2 with Term.Var (y, _, _) -> def y t1 | _ -> None
                with
                | Some s -> s
                | None -> Option.value (linear sub t1 t2) ~default:sub))
    in
    let sub' =
      List.fold r.vars ~init:sub' ~f:(fun sub (y, s) ->
          if Map.Poly.mem sub y || not (is_bool s) then sub
          else
            let rel =
              List.filter conjs ~f:(fun c -> Set.mem (Formula.tvs_of c) y)
            in
            if List.is_empty rel then sub
            else
              let alive v =
                let sub = Map.Poly.set sub ~key:y ~data:v in
                not (List.exists rel ~f:(is_false_under sub))
              in
              match (alive (T_bool.mk_true ()), alive (T_bool.mk_false ())) with
              | true, false -> Map.Poly.set sub ~key:y ~data:(T_bool.mk_true ())
              | false, true ->
                  Map.Poly.set sub ~key:y ~data:(T_bool.mk_false ())
              | _ -> sub)
    in
    if Map.Poly.length sub' = Map.Poly.length sub then sub else loop sub'
  in
  loop sub

type outcome = Refuted | Not_refuted of string

type stats = {
  mutable rounds_run : int;
  mutable atoms : int;
  mutable instances : int;
  mutable questions : int;
  mutable assumed : string;
      (** what [A] was: none, sat, or why it was dropped *)
  mutable last_answer : string;
}

let str_of_stats s =
  sprintf "rounds=%d atoms=%d instances=%d questions=%d assumption=%s last=%s"
    s.rounds_run s.atoms s.instances s.questions s.assumed s.last_answer

(* the integer literals of the clauses' pure parts and their neighbours, with
   0, at most [cap] of them, smallest absolute value first *)
let int_literals ~cap (clauses : ClauseOld.t list) =
  let lits = Hash_set.Poly.create () in
  Hash_set.add lits Z.zero;
  List.iter clauses ~f:(fun (_, _, _, phi) ->
      Set.iter (Formula.funsyms_of phi) ~f:(function
        | T_int.Int z ->
            Hash_set.add lits z;
            Hash_set.add lits (Z.succ z);
            Hash_set.add lits (Z.pred z)
        | _ -> ()));
  Hash_set.to_list lits
  |> List.sort ~compare:(fun a b ->
      match Z.compare (Z.abs a) (Z.abs b) with 0 -> Z.compare a b | c -> c)
  |> fun l -> List.take l cap

(* one closure under one seeding *)
let closure ~print ~kind_of ~rounds ~max_instances ~max_bool ~ask ~expired
    ~(seed : [ `Symbolic | `Literal of Term.t list * int ]) stats rules =
  let atoms =
    Hash_set.create (module String)
    (* global-ok: local to one call *)
  in
  (* derived atoms per unknown name, with the round that derived them *)
  let by_pvar =
    Hashtbl.create (module String)
    (* global-ok: local to one call *)
  in
  let inst_seen =
    Hash_set.create (module String)
    (* global-ok: local to one call *)
  in
  let insts =
    ref []
    (* global-ok: local to one call *)
  in
  let assume =
    ref []
    (* global-ok: local to one call *)
  in
  let ranks =
    Hashtbl.create (module String)
    (* global-ok: local to one call *)
  in
  let seeds =
    ref 0
    (* global-ok: local to one call *)
  in
  let exception Stop of string in
  let traced =
    ref 0
    (* global-ok: local to one call *)
  in
  let constant name s =
    Term.mk_var (Ident.Tvar ("branch_closure_c#" ^ name)) s
  in
  let add_instance (r : rule) sub round =
    let key =
      Int.to_string r.index ^ "|"
      ^ String.concat ~sep:";"
          (List.map r.vars ~f:(fun (y, _) ->
               match Map.Poly.find sub y with
               | Some t -> Term.str_of t
               | None -> "?"))
    in
    if Hash_set.mem inst_seen key then false
    else (
      if stats.instances >= max_instances then raise (Stop "instances");
      Hash_set.add inst_seen key;
      stats.instances <- stats.instances + 1;
      let args a = List.map a.args ~f:(Term.subst sub) in
      let enc a = enc_atom ~kind_of a (args a) in
      List.iter (r.heads @ r.body) ~f:(fun a ->
          match kind_of a.pvar with
          | Wellfounded when List.length a.args % 2 = 0 ->
              let ts = args a in
              let k = atom_key a.pvar ts in
              if not (Hashtbl.mem ranks k) then
                Hashtbl.set ranks ~key:k ~data:(rank_axiom a ts)
          | _ -> ());
      insts :=
        Formula.mk_imply
          (Formula.and_of
             (Formula.mk_neg (Formula.subst sub r.phi)
             :: List.map (r.body @ r.fns) ~f:enc))
          (Formula.or_of (List.map r.heads ~f:enc))
        :: !insts;
      List.iter r.heads ~f:(fun a ->
          match kind_of a.pvar with
          | Functional -> ()
          | Ordinary | Wellfounded ->
              let ts =
                List.map a.args ~f:(fun t -> simp_term (Term.subst sub t))
              in
              let k = atom_key a.pvar ts in
              if not (Hash_set.mem atoms k) then (
                Hash_set.add atoms k;
                stats.atoms <- stats.atoms + 1;
                Hashtbl.add_multi by_pvar
                  ~key:(Ident.name_of_pvar a.pvar)
                  ~data:(ts, round)));
      true)
  in
  (* every substitution of [r] extending [sub0], over its disjuncts *)
  let instantiate (r : rule) sub0 round =
    let fact = List.is_empty r.body in
    (* the guard's live disjuncts, found by a search that splits one
       disjunction at a time and simplifies the rest under what the conjuncts
       taken so far solve: a step's guard over a whole product state is a
       conjunction of case splits whose disjunctive form is far too large,
       while the matched state and the equations decide most of them.  Each
       leaf is the substitution reached and the atomic conjuncts taken; at
       most [max_leaves] leaves *)
    let max_leaves = 4096 in
    let leaves = ref [] and nleaves = ref 0 in
    (* a negated compound part is pushed inward first, so that its
       conjuncts and disjuncts are split like any other *)
    let rec split (f : Formula.t) =
      match f with
      | Formula.BinaryOp (Formula.And, a, b, _) -> split a @ split b
      | Formula.UnaryOp (Formula.Not, (Formula.BinaryOp _ as g), _) -> (
          match Evaluator.simplify_neg g with
          | h when not (Stdlib.( == ) h f) -> (
              match h with
              | Formula.UnaryOp (Formula.Not, Formula.BinaryOp _, _) -> [ h ]
              | _ -> split h)
          | h -> [ h ]
          | exception exn_ when not (Common.Timer.is_async exn_) -> [ f ])
      | _ -> [ f ]
    in
    let rec search sub atoms pending =
      if !nleaves >= max_leaves then ()
      else
        let sub = solve r atoms sub in
        if List.exists atoms ~f:(is_false_under sub) then ()
        else
          let simp f =
            match Evaluator.simplify (Formula.subst sub f) with
            | g -> g
            | exception exn_ when not (Common.Timer.is_async exn_) -> f
          in
          let exception Dead in
          match
            List.concat_map pending ~f:(fun f ->
                let g = simp f in
                if Formula.is_false g then raise Dead
                else if Formula.is_true g then []
                else split g)
          with
          | exception Dead -> ()
          | parts -> (
              let ors, ats =
                List.partition_tf parts ~f:(function
                  | Formula.BinaryOp (Formula.Or, _, _, _) -> true
                  | _ -> false)
              in
              let atoms = atoms @ ats in
              match ors with
              | [] ->
                  incr nleaves;
                  leaves := (sub, atoms) :: !leaves
              | Formula.BinaryOp (Formula.Or, _, _, _) :: rest ->
                  let rec disj (f : Formula.t) =
                    match f with
                    | Formula.BinaryOp (Formula.Or, a, b, _) -> disj a @ disj b
                    | _ -> [ f ]
                  in
                  let d = disj (List.hd_exn ors) in
                  if List.is_empty ats then
                    List.iter d ~f:(fun f -> search sub atoms (f :: rest))
                  else
                    (* solve with the new atoms before splitting *)
                    search sub atoms ors
              | _ -> ())
    in
    search sub0 [] [ r.guard ];
    let disjuncts = List.rev_map !leaves ~f:snd in
    let starts = List.rev_map !leaves ~f:fst in
    List.iteri (List.zip_exn disjuncts starts) ~f:(fun di (conjs, sub0) ->
        let mentioned =
          Set.Poly.union_list
            (List.map conjs ~f:Formula.tvs_of
            @ List.concat_map
                (r.heads @ r.body @ r.fns)
                ~f:(fun a -> List.map a.args ~f:Term.tvs_of))
        in
        let dead sub = List.exists conjs ~f:(is_false_under sub) in
        let made = ref 0 in
        let cap =
          match seed with `Literal (_, c) -> c | `Symbolic -> 1 lsl 20
        in
        (* [n]: the number of the seed instance being built, whose
           constants are its own; each Boolean branch of a fact takes a new one *)
        let rec branch ~n nbool sub =
          if !made >= cap then ()
          else
            let sub = solve r conjs sub in
            if dead sub then ()
            else
              let open_ =
                List.filter r.vars ~f:(fun (y, _) ->
                    (not (Map.Poly.mem sub y)) && Set.mem mentioned y)
              in
              match List.find open_ ~f:(fun (_, s) -> is_bool s) with
              | Some (y, _) when nbool < max_bool ->
                  List.iter
                    [ T_bool.mk_true (); T_bool.mk_false () ]
                    ~f:(fun v ->
                      let n =
                        if fact then (
                          incr seeds;
                          !seeds)
                        else n
                      in
                      branch ~n (nbool + 1) (Map.Poly.set sub ~key:y ~data:v))
              | _ -> (
                  (* a functional atom's result last: given a constant, it
                     would no longer be [f_F] of the inputs, and a model could
                     then falsify the atom and derive nothing from the clause *)
                  let non_bool =
                    List.filter open_ ~f:(fun (_, s) -> not (is_bool s))
                  in
                  let is_result (y, _) =
                    List.exists r.fns ~f:(fun a ->
                        match List.last_exn a.args with
                        | Term.Var (v, _, _) -> Ident.tvar_equal v y
                        | _ -> false)
                  in
                  match
                    match List.find non_bool ~f:(Fn.non is_result) with
                    | Some v -> Some v
                    | None -> List.hd non_bool
                  with
                  | Some (y, s) -> (
                      let name =
                        if fact then
                          sprintf "%d#%d#%d#%s" r.index di n
                            (Ident.name_of_tvar y)
                        else sprintf "%d#%s" r.index (Ident.name_of_tvar y)
                      in
                      match seed with
                      | `Literal (lits, _)
                        when fact && Stdlib.( = ) s T_int.SInt ->
                          List.iter lits ~f:(fun l ->
                              branch ~n nbool (Map.Poly.set sub ~key:y ~data:l))
                      | _ ->
                          if (not fact) && !traced < 3 then (
                            incr traced;
                            print
                            @@ lazy
                                 (sprintf
                                    "[branch-closure] clause %d: %s open, \
                                     constant given; conjuncts: %s"
                                    r.index (Ident.name_of_tvar y)
                                    (String.concat ~sep:" ; "
                                       (List.map conjs ~f:(fun c ->
                                            Formula.str_of (Formula.subst sub c))))));
                          branch ~n nbool
                            (Map.Poly.set sub ~key:y ~data:(constant name s)))
                  | None ->
                      (* the variables nothing mentions (an open Boolean past
                         [max_bool] too): one constant per clause and name *)
                      let sub =
                        List.fold r.vars ~init:sub ~f:(fun sub (y, s) ->
                            if Map.Poly.mem sub y then sub
                            else
                              Map.Poly.set sub ~key:y
                                ~data:
                                  (constant
                                     (sprintf "%d#%s" r.index
                                        (Ident.name_of_tvar y))
                                     s))
                      in
                      if add_instance r sub round then (
                        incr made;
                        if fact then
                          (* the seed's disjunct, free of unknowns, joins [A] *)
                          List.iter conjs ~f:(fun c ->
                              let c = Formula.subst sub c in
                              if Set.is_empty (Formula.fvar_apps_of c) then
                                assume := c :: !assume)))
        in
        incr seeds;
        branch ~n:!seeds 0 sub0)
  in
  (* round [k >= 1]: [r] at body atoms of earlier rounds, one of round [k - 1] *)
  let match_rule (r : rule) k =
    let arr = Array.of_list r.body in
    let n = Array.length arr in
    let cands i =
      Option.value ~default:[]
        (Hashtbl.find by_pvar (Ident.name_of_pvar arr.(i).pvar))
    in
    for j = 0 to n - 1 do
      (* position [j] new, positions before it older, after it any *)
      let rec go i sub =
        if i = n then instantiate r sub k
        else
          List.iter (cands i) ~f:(fun (ts, rd) ->
              let ok =
                if i = j then rd = k - 1
                else if i < j then rd < k - 1
                else rd <= k - 1
              in
              if ok then
                match
                  List.fold2 arr.(i).args ts ~init:(Some sub) ~f:(fun acc a v ->
                      match (acc, a) with
                      | None, _ -> None
                      | Some sub, Term.Var (x, _, _) -> (
                          match Map.Poly.find sub x with
                          | None -> Some (Map.Poly.set sub ~key:x ~data:v)
                          | Some v' ->
                              if String.equal (Term.str_of v) (Term.str_of v')
                              then Some sub
                              else None)
                      | Some sub, _ -> Some sub)
                with
                | Ok (Some sub) -> go (i + 1) sub
                | _ -> ())
      in
      go 0 Map.Poly.empty
    done
  in
  let assumption =
    ref None
    (* global-ok: local to one call *)
  in
  let question () =
    let a =
      match !assumption with
      | Some a -> a
      | None ->
          let a =
            if List.is_empty !assume then (
              stats.assumed <- "none";
              Formula.mk_true ())
            else
              let a = Formula.and_of !assume in
              match ask a with
              | "sat" ->
                  stats.assumed <- "sat";
                  a
              | ans ->
                  stats.assumed <- "dropped(" ^ ans ^ ")";
                  Formula.mk_true ()
          in
          assumption := Some a;
          a
    in
    let phi =
      Formula.and_of (a :: List.rev_append !insts (Hashtbl.data ranks))
    in
    stats.questions <- stats.questions + 1;
    let t0 = Common.Clock.now_s () in
    let ans = ask phi in
    stats.last_answer <- ans;
    print
    @@ lazy
         (sprintf
            "[branch-closure] %s round %d: %d atom(s), %d instance(s), \
             assumption %s: %s in %.2f s"
            (match seed with
            | `Symbolic -> "symbolic"
            | `Literal _ -> "literal")
            stats.rounds_run stats.atoms stats.instances stats.assumed ans
            (Common.Clock.now_s () -. t0));
    String.equal ans "unsat"
  in
  try
    List.iter rules ~f:(fun r ->
        if List.is_empty r.body then instantiate r Map.Poly.empty 0);
    let rec loop k =
      if k > rounds then Not_refuted "rounds"
      else if expired () then Not_refuted "expired"
      else
        let before = stats.instances in
        List.iter rules ~f:(fun r ->
            if not (List.is_empty r.body) then match_rule r k);
        stats.rounds_run <- k;
        if stats.instances = before then
          if question () then Refuted else Not_refuted "saturated"
        else if k >= 2 && question () then Refuted
        else loop (k + 1)
    in
    loop 1
  with Stop why ->
    if stats.instances > 0 && question () then Refuted else Not_refuted why

(** [refute ~ask ~kind_of unknowns clauses]: the literal seeding (at most
    [literal_seeds] seed instances per disjunct of a fact; none when [0]), then
    the symbolic one. [ask] answers ["unsat"] only when Z3 shows the formula
    unsatisfiable and ["sat"] only when it shows it satisfiable. *)
let refute ?(print = fun _ -> ()) ~rounds ~max_instances ~literal_seeds ~ask
    ~expired ~kind_of unknowns (clauses : ClauseOld.t list) =
  let rules = List.filter_mapi clauses ~f:(rule_of ~kind_of unknowns) in
  print
  @@ lazy
       (sprintf "[branch-closure] %d of %d clause(s) read:\n%s"
          (List.length rules) (List.length clauses)
          (String.concat ~sep:"\n"
             (List.mapi clauses ~f:(fun i c ->
                  sprintf "  %d%s: %s" i
                    (if List.exists rules ~f:(fun r -> r.index = i) then ""
                     else " (not read)")
                    (ClauseOld.str_of c)))));
  let stats () =
    {
      rounds_run = 0;
      atoms = 0;
      instances = 0;
      questions = 0;
      assumed = "-";
      last_answer = "-";
    }
  in
  let run seed s =
    closure ~print ~kind_of ~rounds ~max_instances ~max_bool:8 ~ask ~expired
      ~seed s rules
  in
  (* the literal seeding first: a refutation from one start state needs
     only that state, while a symbolic seed asks for one from every start
     state the facts allow, which holds only for a refutation uniform in it *)
  let s1 = stats () in
  let first =
    if literal_seeds <= 0 then Not_refuted "no literal seeding"
    else
      let lits =
        List.map (int_literals ~cap:8 clauses) ~f:(fun z -> T_int.mk_int z)
      in
      run (`Literal (lits, literal_seeds)) s1
  in
  match first with
  | Refuted -> (Refuted, s1)
  | Not_refuted why1 -> (
      if expired () then (Not_refuted why1, s1)
      else
        let s2 = stats () in
        match run `Symbolic s2 with
        | Refuted -> (Refuted, s2)
        | Not_refuted why2 -> (Not_refuted (why1 ^ "/" ^ why2), s2))
