(* Specialisation of a dependency-quantified predicate constraint system at
   the instances its clients pass.

   Input shape.  Universals are array-sorted clause variables standing for
   universally quantified predicates (a [declare-forall-fun] with arguments is
   read as an array variable, applied by a [select] chain).  A dependent
   unknown takes k >= 1 leading array arguments, the universals it is applied
   at; its defining clauses have it as their only positive atom, applied at k
   distinct universals.  Client clauses apply it at closed lambda terms.

   Construction.  For a dependent unknown [P] and an instance assignment [e]
   (each array argument a lambda, its free variables the context [c]), a fresh
   predicate [S_{P,e}] over [P]'s remaining arguments followed by [c].  Its
   defining clauses are [P]'s, with each universal replaced by its lambda and
   beta-reduced, and each dependent body atom read at the assignment it passes
   on.  A clause that mentions no universal is kept with the same replacement.
   A clause that mentions a universal but defines no dependent unknown is read
   at the instance where every universal is the constant-true predicate when
   it reads universals only where the clause is antitone in them (that one
   instance then implies every other), and dropped otherwise (counted as
   [free]).

   Contract (of [build]'s result [spec] and the solution read off it):
   - every clause of [spec] is an instance of a clause of the input under a
     consistent reading of the dependent unknowns, so [spec] unsatisfiable
     implies the input unsatisfiable, with no further condition;
   - when [exact] holds and [free = 0] (every universal read is antitone,
     no client asserts a dependent unknown at an instance, nothing dropped), a
     model [M] of [spec] gives a model of the input: the non-dependent
     unknowns take [M]'s interpretation and each dependent unknown is the
     least fixpoint of its defining clauses under it.
   Anything outside the shape raises [Refuse] with the reason, which the
   caller reads as "not applicable"; the input is never changed.

   The construction is the specialisation of polymorphic predicates at their
   call sites -- the first-order reading of a higher-order Horn clause system
   whose predicate parameters are instantiated only by closed terms. *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld

exception Refuse of string

let refuse fmt = Printf.ksprintf (fun s -> raise (Refuse s)) fmt

type stats = {
  preds : int;
  clauses : int;
  copies : int;
  top : int;
  free : int;
  exact : bool;
}

(* one specialised predicate: the dependent unknown it stands for, the lambda
   templates over the context placeholders [#dqcNNNN], the context sorts *)
type spec_pred = {
  sname : Ident.pvar;
  dep : Ident.tvar;
  templates : Term.t list;
  ctx_sorts : Sort.t list;
}

type t = {
  problem : Problem.t;
  stats : stats;
  specs : spec_pred list;
  dependent : Ident.tvar Set.Poly.t;
}

let str_of_stats s =
  sprintf "preds=%d clauses=%d copies=%d top=%d free=%d exact=%b" s.preds
    s.clauses s.copies s.top s.free s.exact

(* the largest number of specialised copies built before refusing: each copy
   is keyed by the shape of its instance, and a shape grows only when a
   defining clause passes on a lambda built from a larger one, which the
   inputs this serves never do; a run past this is that case, not a slow one *)
let max_copies = 2000

let rec beta t =
  Term.map_term true t ~f:(function
    | Term.FunApp
        ( T_array.ASelect _,
          [ Term.FunApp (T_array.ALambda ((x, _), _), [ body ], _); i ],
          _ ) ->
        beta (Term.subst (Map.Poly.singleton x i) body)
    | t -> t)

let beta_atom = Atom.map_term ~f:beta
let beta_fml = Formula.map_term ~f:beta

let rec top_of_sort = function
  | T_array.SArray (si, se) ->
      T_array.mk_lambda (Ident.mk_fresh_tvar (), si) se (top_of_sort se)
  | _ -> T_bool.mk_true ()

(* rename the leading lambda binders of [t] to [#dqb<depth>], so that two
   alpha-equivalent templates print alike *)
let rec canon_lams depth = function
  | Term.FunApp (T_array.ALambda ((x, si), se), [ body ], info) ->
      let x' = Ident.Tvar (sprintf "#dqb%d" depth) in
      Term.mk_fsym_app ~info
        (T_array.ALambda ((x', si), se))
        [
          canon_lams (depth + 1)
            (Term.subst (Map.Poly.singleton x (Term.mk_var x' si)) body);
        ]
  | t -> t

(* the dependent unknowns of [senv]: each unknown whose leading arguments
   include at least one array-sorted one, mapped to (k, all its argument
   sorts), k >= 1 the number of leading array-sorted arguments *)
let dependent_unknowns senv =
  Map.Poly.filter_map senv ~f:(fun sort ->
      let args =
        List.map ~f:Logic.ExtTerm.to_old_sort
        @@ fst (Logic.Sort.args_ret_of sort)
      in
      let rec lead n = function
        | s :: ss when T_array.is_sarray s -> lead (n + 1) ss
        | _ -> n
      in
      let k = lead 0 args in
      if k >= 1 then Some (k, args) else None)

(* [has_dependent_unknowns pcsp]: whether [pcsp] declares a dependent unknown.
   Read from the declared sorts alone (no clause is looked at).  When it is
   [false], [build pcsp] returns [None] at once, raising nothing, so a caller
   may skip [build] (and whatever it would set up around it) on that answer
   without changing any outcome. *)
let has_dependent_unknowns (pcsp : Problem.t) =
  not (Map.Poly.is_empty (dependent_unknowns (Problem.senv_of pcsp)))

let build (pcsp : Problem.t) : t option =
  let params = Problem.params_of pcsp in
  let senv = params.Params.senv in
  let kind_map = params.Params.kind_map in
  (* dependent unknowns: name -> (k, all argument sorts) *)
  let dep_info = dependent_unknowns senv in
  let is_dep pv = Map.Poly.mem dep_info (Ident.pvar_to_tvar pv) in
  if Map.Poly.is_empty dep_info then None
  else begin
  Map.Poly.iteri senv ~f:(fun ~key ~data:_ ->
      match Map.Poly.find kind_map key with
      | Some k when not (Kind.is_ord k) ->
          refuse "unknown %s is not ordinary" (Ident.name_of_tvar key)
      | _ -> ());
  let clauses =
    Set.to_list @@ Problem.clauses_of @@ Problem.to_cnf @@ Problem.to_nnf pcsp
  in
  let old_clauses = List.map clauses ~f:(Clause.to_old_clause senv) in
  (* universals: array-sorted clause variables named in [kind_map] *)
  let unis =
    Set.Poly.union_list
    @@ List.map old_clauses ~f:(fun (uni_senv, _, _, _) ->
        Set.Poly.of_list
        @@ List.filter_map (Map.Poly.to_alist uni_senv) ~f:(fun (x, s) ->
            let s = Logic.ExtTerm.to_old_sort s in
            if not (T_array.is_sarray s) then None
            else if Map.Poly.mem kind_map x && not (Map.Poly.mem senv x) then
              Some x
            else refuse "array-sorted variable %s is not a universal"
                (Ident.name_of_tvar x)))
  in
  if Set.is_empty unis then None
  else begin
    let mentions_u_vars vs = not (Set.is_empty (Set.inter vs unis)) in
    let mentions_t t = mentions_u_vars (Term.tvs_of t) in
    let mentions_f phi = mentions_u_vars (Formula.tvs_of phi) in
    let mentions_a atm = mentions_u_vars (Atom.tvs_of atm) in
    let rec is_uread = function
      | Term.FunApp (T_array.ASelect _, [ a; i ], _) -> (
          (not (mentions_t i))
          &&
          match a with
          | Term.Var (x, _, _) -> Set.mem unis x
          | a -> is_uread a)
      | _ -> false
    in
    (* every universal read in the term or formula is at polarity [false]
       relative to the clause read as a disjunction ([pos] is the polarity of
       the node), so the clause is antitone in each universal *)
    let rec walk_t pos t =
      if not (mentions_t t) then true
      else if is_uread t then not pos
      else
        match t with
        | Term.FunApp (T_bool.Formula phi, [], _) -> walk_f pos phi
        | Term.FunApp (T_array.ALambda _, [ body ], _) -> walk_t pos body
        | _ -> false
    and walk_f pos phi =
      if not (mentions_f phi) then true
      else
        match phi with
        | Formula.Atom (Atom.App (Predicate.Psym T_bool.Eq, [ t1; t2 ], _), _)
          ->
            if T_bool.is_true t2 then walk_t pos t1
            else if T_bool.is_true t1 then walk_t pos t2
            else if T_bool.is_false t2 then walk_t (not pos) t1
            else if T_bool.is_false t1 then walk_t (not pos) t2
            else false
        | Formula.Atom (Atom.App (Predicate.Psym T_bool.Neq, [ t1; t2 ], _), _)
          ->
            if T_bool.is_true t2 then walk_t (not pos) t1
            else if T_bool.is_true t1 then walk_t (not pos) t2
            else if T_bool.is_false t2 then walk_t pos t1
            else if T_bool.is_false t1 then walk_t pos t2
            else false
        | Formula.UnaryOp (Formula.Not, p, _) -> walk_f (not pos) p
        | Formula.BinaryOp ((Formula.And | Formula.Or), p1, p2, _) ->
            walk_f pos p1 && walk_f pos p2
        | Formula.BinaryOp (Formula.Imply, p1, p2, _) ->
            walk_f (not pos) p1 && walk_f pos p2
        | Formula.Bind (_, _, p, _) -> walk_f pos p
        | _ -> false
    in
    (* an atom of a body ([neg]) or a head; [skip] array positions are the
       defining head's own universals *)
    let atom_ok ~neg ~skip atm =
      if not (mentions_a atm) then true
      else
        match atm with
        | Atom.App (Predicate.Var (pv, _), args, _) ->
            let k =
              match Map.Poly.find dep_info (Ident.pvar_to_tvar pv) with
              | Some (k, _) -> k
              | None -> 0
            in
            List.for_alli args ~f:(fun i a ->
                if i < skip then true
                else if not (mentions_t a) then true
                else if i < k && neg then
                  (* a dependent unknown is monotone in its array arguments
                     when its defining clauses are, so a universal passed or
                     read positively inside a lambda keeps the clause
                     antitone *)
                  (match a with
                  | Term.Var (x, _, _) -> Set.mem unis x
                  | a -> walk_t false a)
                else false)
        | _ -> false
    in
    let clause_mono ~skip_head (_, ps, ns, phi) =
      Set.for_all ns ~f:(atom_ok ~neg:true ~skip:0)
      && Set.for_all ps ~f:(fun a ->
          atom_ok ~neg:false
            ~skip:(if skip_head then Int.max_value else 0)
            a)
      && walk_f true phi
    in
    (* classification *)
    let defs = Hashtbl.Poly.create () in
    let others = ref [] in
    let top = ref 0 and free = ref 0 in
    List.iter old_clauses ~f:(fun ((_, ps, _, _) as c) ->
        if Set.length ps > 1 then refuse "a clause with two positive atoms";
        let defining =
          match Set.to_list ps with
          | [ (Atom.App (Predicate.Var (pv, _), args, _) as a) ] when is_dep pv
            ->
              let k, _ = Map.Poly.find_exn dep_info (Ident.pvar_to_tvar pv) in
              let lead = List.take args k in
              let vs =
                List.filter_map lead ~f:(function
                  | Term.Var (x, _, _) when Set.mem unis x -> Some x
                  | _ -> None)
              in
              if
                List.length vs = k
                && not (List.contains_dup vs ~compare:Ident.tvar_compare)
              then Some (pv, vs, a)
              else None
          | _ -> None
        in
        match defining with
        | Some (pv, vs, a) ->
            let _, _, ns, phi = c in
            let all_u =
              Set.inter unis
              @@ Set.Poly.union_list
                   (Formula.tvs_of phi :: Atom.tvs_of a
                   :: List.map (Set.to_list ns) ~f:Atom.tvs_of)
            in
            if not (Set.is_subset all_u ~of_:(Set.Poly.of_list vs)) then
              refuse "a defining clause of %s reads a universal not in its head"
                (Ident.name_of_pvar pv);
            Hashtbl.add_multi defs ~key:pv ~data:(c, vs, a)
        | None ->
            let _, ps, ns, phi = c in
            let fvs =
              Set.Poly.union_list
                (Formula.tvs_of phi
                :: List.map (Set.to_list (Set.union ps ns)) ~f:Atom.tvs_of)
            in
            if not (mentions_u_vars fvs) then others := (c, false) :: !others
            else if clause_mono ~skip_head:false c then (
              incr top;
              others := (c, true) :: !others)
            else incr free);
    (* specialisation *)
    let memo : (string, spec_pred) Hashtbl.t = Hashtbl.create (module String) in
    let specs = ref [] in
    let todo = Queue.create () in
    let sname_of dep lams uni_senv =
      List.iter lams ~f:(function
        | Term.FunApp (T_array.ALambda _, _, _) as l ->
            if mentions_t l then
              refuse "a lambda argument mentions a universal"
        | _ -> refuse "an array argument that is not a lambda");
      let ctx =
        Set.to_list @@ Set.Poly.union_list @@ List.map lams ~f:Term.tvs_of
      in
      let ctx_sorts =
        List.map ctx ~f:(fun x ->
            match Map.Poly.find uni_senv x with
            | Some s -> Logic.ExtTerm.to_old_sort s
            | None ->
                refuse "context variable %s has no sort"
                  (Ident.name_of_tvar x))
      in
      let ren =
        Map.Poly.of_alist_exn
        @@ List.mapi (List.zip_exn ctx ctx_sorts) ~f:(fun i (x, s) ->
            (x, Term.mk_var (Ident.Tvar (sprintf "#dqc%04d" i)) s))
      in
      let templates =
        List.map lams ~f:(fun l -> canon_lams 0 (Term.subst ren l))
      in
      let key =
        String.concat ~sep:"|"
          (Ident.name_of_tvar dep
           :: List.map templates ~f:Term.str_of
          @ List.map ctx_sorts ~f:Term.str_of_sort)
      in
      let sp =
        match Hashtbl.find memo key with
        | Some sp -> sp
        | None ->
            let sp =
              {
                sname = Ident.Pvar (sprintf "#dqspec%d" (Hashtbl.length memo));
                dep;
                templates;
                ctx_sorts;
              }
            in
            Hashtbl.set memo ~key ~data:sp;
            specs := sp :: !specs;
            Queue.enqueue todo sp;
            sp
      in
      (sp, List.map2_exn ctx ctx_sorts ~f:(fun x s -> Term.mk_var x s))
    in
    let tr_atom uni_senv atm =
      match beta_atom atm with
      | Atom.App (Predicate.Var (pv, sorts), args, info) when is_dep pv ->
          let dep = Ident.pvar_to_tvar pv in
          let k, _ = Map.Poly.find_exn dep_info dep in
          let lams, rest = List.split_n args k in
          let rest_sorts = List.drop sorts k in
          if List.exists rest ~f:mentions_t then
            refuse "a universal in a first-order argument";
          let sp, ctx_terms = sname_of dep lams uni_senv in
          Atom.mk_pvar_app ~info sp.sname (rest_sorts @ sp.ctx_sorts)
            (rest @ ctx_terms)
      | atm ->
          if mentions_a atm then refuse "a universal left after translation";
          atm
    in
    let tr_clause (uni_senv, ps, ns, phi) sub =
      let uni_senv =
        Map.Poly.filter_keys uni_senv ~f:(fun x -> not (Set.mem unis x))
      in
      let ps = Set.Poly.map ps ~f:(Atom.subst sub) in
      let ns = Set.Poly.map ns ~f:(Atom.subst sub) in
      let phi = Evaluator.simplify @@ beta_fml @@ Formula.subst sub phi in
      if mentions_f phi then refuse "a universal left in a pure part";
      ( uni_senv,
        Set.Poly.map ps ~f:(tr_atom uni_senv),
        Set.Poly.map ns ~f:(tr_atom uni_senv),
        phi )
    in
    let out = ref [] in
    List.iter (List.rev !others) ~f:(fun (((uni_senv, _, _, _) as c), at_top) ->
        let sub =
          if not at_top then Map.Poly.empty
          else
            Set.fold unis ~init:Map.Poly.empty ~f:(fun m x ->
                match Map.Poly.find uni_senv x with
                | Some s ->
                    Map.Poly.set m ~key:x
                      ~data:(top_of_sort (Logic.ExtTerm.to_old_sort s))
                | None -> m)
        in
        out := tr_clause c sub :: !out);
    let copies = ref 0 in
    while not (Queue.is_empty todo) do
      let sp = Queue.dequeue_exn todo in
      incr copies;
      if !copies > max_copies then refuse "more than %d copies" max_copies;
      List.iter
        (Hashtbl.find_multi defs (Ident.tvar_to_pvar sp.dep))
        ~f:(fun ((uni_senv, ps, ns, phi), vs, _) ->
          let params =
            List.mapi sp.ctx_sorts ~f:(fun i s ->
                (Ident.Tvar (sprintf "#dqs%d_%04d" !copies i), s))
          in
          let inst =
            Map.Poly.of_alist_exn
            @@ List.mapi params ~f:(fun i (x, s) ->
                (Ident.Tvar (sprintf "#dqc%04d" i), Term.mk_var x s))
          in
          let sub =
            Map.Poly.of_alist_exn
            @@ List.map2_exn vs sp.templates ~f:(fun x t ->
                (x, Term.subst inst t))
          in
          let uni_senv =
            List.fold params ~init:uni_senv ~f:(fun m (x, s) ->
                Map.Poly.set m ~key:x ~data:(Logic.ExtTerm.of_old_sort s))
          in
          out := tr_clause (uni_senv, ps, ns, phi) sub :: !out)
    done;
    (* exactness: no client clause asserts a dependent unknown (its least
       fixpoint would not contain the assertion), and every defining clause
       is antitone in its universals (so each dependent unknown is monotone
       in its array arguments and the constant-true instance implies all) *)
    let client_head_inst =
      List.exists !others ~f:(fun ((_, ps, _, _), _) ->
          Set.exists ps ~f:(function
            | Atom.App (Predicate.Var (pv, _), _, _) -> is_dep pv
            | _ -> false))
    in
    let defs_mono =
      Hashtbl.for_all defs ~f:(List.for_all ~f:(fun (c, _, _) ->
          clause_mono ~skip_head:true c))
    in
    let exact = defs_mono && not client_head_inst in
    let spec_senv =
      List.fold !specs
        ~init:(Map.Poly.filter_keys senv ~f:(fun x -> not (Map.Poly.mem dep_info x)))
        ~f:(fun m sp ->
          let _, args = Map.Poly.find_exn dep_info sp.dep in
          let k = List.length sp.templates in
          let sorts = List.drop args k @ sp.ctx_sorts in
          Map.Poly.set m ~key:(Ident.pvar_to_tvar sp.sname)
            ~data:
              (Logic.Sort.mk_fun
                 (List.map sorts ~f:Logic.ExtTerm.of_old_sort
                 @ [ Logic.BoolTerm.SBool ])))
    in
    let cs = List.map !out ~f:Clause.of_old_clause in
    let problem =
      Problem.of_clauses
        ~params:
          (Params.make ~fenv:params.Params.fenv ~dtenv:params.Params.dtenv
             spec_senv)
        (Set.Poly.of_list cs)
    in
    Some
      {
        problem;
        stats =
          {
            preds = List.length !specs;
            clauses = List.length cs;
            copies = !copies;
            top = !top;
            free = !free;
            exact;
          };
        specs = List.rev !specs;
        dependent = Set.Poly.of_list (Map.Poly.keys dep_info);
      }
  end
  end

(* the witness of a [sat] answer: the solution of [spec] on the non-dependent
   unknowns, and for each specialised predicate the dependent unknown and the
   instance it stands for; each dependent unknown is then the least fixpoint
   of its defining clauses under that solution *)
let str_of_witness t (sol : Logic.term_subst_map) =
  let by_name = Hashtbl.Poly.create () in
  List.iter t.specs ~f:(fun sp ->
      Hashtbl.set by_name ~key:(Ident.pvar_to_tvar sp.sname) ~data:sp);
  String.concat ~sep:"\n"
  @@ List.map (Map.Poly.to_alist sol) ~f:(fun (x, term) ->
      match Hashtbl.find by_name x with
      | None -> sprintf "%s := %s" (Ident.name_of_tvar x) (Logic.ExtTerm.str_of term)
      | Some sp ->
          sprintf "%s at [%s] (context %s) := %s" (Ident.name_of_tvar sp.dep)
            (String.concat ~sep:", " (List.map sp.templates ~f:Term.str_of))
            (String.concat ~sep:" " (List.map sp.ctx_sorts ~f:Term.str_of_sort))
            (Logic.ExtTerm.str_of term))
