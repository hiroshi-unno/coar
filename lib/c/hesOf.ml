(* Translation of a C program and its temporal specification into a muCLP
   problem (a hierarchical system of fixpoint equations).

   [hes_of_cctl] handles a CTL property: the program is linked into a statement
   graph ([Linked]), optimised against the specification's free variables
   ([Optimizer]), and each pair of a subformula and a statement becomes one
   predicate over the variables live there, a least fixpoint for an eventuality
   and a greatest one for an invariance; the query applies the formula's
   predicate at the initial state after the initial assignments.
   [hes_of_chmes] handles an LTL property, given as the modal equation system
   of the Buchi automaton of its negation: it builds the product of that
   system with the statement graph, one predicate per pair of an equation and a
   statement, states that some run satisfies the negated property, and returns
   the dual of that problem, which is valid exactly when no run does. *)

open Core
open Common.Combinator
open Linked
open CSyntax
open Ast
open Ast.LogicOld
open Optimizer

exception Error of string

let fresh_pvar env phi =
  let pvarname =
    if Ctl.is_af phi then "AF"
    else if Ctl.is_ef phi then "EF"
    else if Ctl.is_ag phi then "AG"
    else if Ctl.is_eg phi then "EG"
    else if Ctl.is_or phi then "OR"
    else if Ctl.is_and phi then "AND"
    else if Ctl.is_imp phi then "IMP"
    else if Ctl.is_ap phi then raise (Error "AP must be wrapped by others")
    else assert false
  in
  let id =
    List.fold_left ~init:1 env ~f:(fun id (_, _, pvar) ->
        if String.is_prefix (Ident.name_of_pvar pvar) ~prefix:pvarname then
          id + 1
        else id)
  in
  Ident.Pvar (pvarname ^ string_of_int id)

let get_funinfo prev_env env phi stmt =
  (* TODO: improve performance *)
  let phifv = Ctl.get_fv phi in
  let rgenv = ReadGraph.get_rgenv ~defs:false phifv prev_env stmt in
  let state =
    Variables.union phifv
      (ReadGraph.rgenv_entries rgenv
      |> List.filter ~f:(fun (_, rg) ->
          ReadGraph.rg_get stmt rg |> ReadGraph.is_read)
      |> List.map ~f:(fst >> fun (x, s) -> (Ident.name_of_tvar x, s))
      |> Variables.of_list)
    |> State.of_variables
  in
  let pvar_opt =
    List.find
      ~f:(fun (phi', stmt', _) -> phys_equal phi phi' && phys_equal stmt stmt')
      env
  in
  let env, pvar =
    match pvar_opt with
    | None ->
        let pvar = fresh_pvar env phi in
        ((phi, stmt, pvar) :: env, pvar)
    | Some (_, _, pvar) -> (env, pvar)
  in
  (env, pvar, state)

let rec formula_of_phi prev_env env phi stmt =
  match Ctl.unwrap phi with
  | Ctl.PHI _ ->
      let env, pvar', state' = get_funinfo prev_env env phi stmt in
      (env, State.appformula_of pvar' state')
  | Ctl.PHI2 _ ->
      let binop, phi1, phi2 = Ctl.let_binop phi in
      let env, fml1 = formula_of_phi prev_env env phi1 stmt in
      let env, fml2 = formula_of_phi prev_env env phi2 stmt in
      (env, Formula.mk_binop binop fml1 fml2)
  | Ctl.FORMULA fml -> (env, fml)

let next_formula_of_phi prev_env env phi =
  formula_of_phi prev_env env (Ctl.let_unop phi)

let hesfunc_of_c_one ~semantics prev_env env phi stmt =
  let env, pvar, state = get_funinfo prev_env env phi stmt in
  let self_pvar, self_state = (pvar, state) in
  let env, body =
    if LinkedStatement.is_assign stmt then
      let varname, term, nxt_stmt = LinkedStatement.let_assign stmt in
      let env, pvar', state' = get_funinfo prev_env env phi !nxt_stmt in
      let state' = State.update varname term state' in
      (env, State.appformula_of pvar' state')
    else if LinkedStatement.is_nondet_int_assign stmt then
      let varname, nxt_stmt = LinkedStatement.let_nondet_int_assign stmt in
      let env, pvar', state' = get_funinfo prev_env env phi !nxt_stmt in
      let binder = if Ctl.is_a phi then Formula.Forall else Formula.Exists in
      ( env,
        Formula.mk_bind binder
          [ (Ident.Tvar varname, T_int.SInt) ]
          (State.appformula_of pvar' state') )
    else if LinkedStatement.is_nondet_real_assign stmt then
      let varname, nxt_stmt = LinkedStatement.let_nondet_real_assign stmt in
      let env, pvar', state' = get_funinfo prev_env env phi !nxt_stmt in
      let binder = if Ctl.is_a phi then Formula.Forall else Formula.Exists in
      ( env,
        Formula.mk_bind binder
          [ (Ident.Tvar varname, T_real.SReal) ]
          (State.appformula_of pvar' state') )
    else if LinkedStatement.is_if stmt then
      let cond_fml, t_stmt, f_stmt = LinkedStatement.let_if stmt in
      let env, t_pvar, t_state = get_funinfo prev_env env phi !t_stmt in
      let env, f_pvar, f_state = get_funinfo prev_env env phi !f_stmt in
      let t_fml = State.appformula_of t_pvar t_state in
      let f_fml = State.appformula_of f_pvar f_state in
      ( env,
        Formula.mk_and
          (Formula.mk_imply cond_fml t_fml)
          (Formula.mk_imply (Formula.mk_neg cond_fml) f_fml) )
    else if LinkedStatement.is_nondet stmt then
      let stmt1, stmt2 = LinkedStatement.let_nondet stmt in
      let env, pvar1, state1 = get_funinfo prev_env env phi !stmt1 in
      let env, pvar2, state2 = get_funinfo prev_env env phi !stmt2 in
      let fml1 = State.appformula_of pvar1 state1 in
      let fml2 = State.appformula_of pvar2 state2 in
      let binop = if Ctl.is_a phi then Formula.And else Formula.Or in
      (env, Formula.mk_binop binop fml1 fml2)
    else if LinkedStatement.is_assume stmt then (
      let assume_fml, nxt_stmt = LinkedStatement.let_assume stmt in
      let env, pvar, state = get_funinfo prev_env env phi !nxt_stmt in
      let fml = State.appformula_of pvar state in
      let binop = if Ctl.is_a phi then Formula.Imply else Formula.And in
      let moves = Formula.mk_binop binop assume_fml fml in
      match LTS.TemporalSemantics.blocked_for ~mode:"cctl" semantics with
      | LTS.TemporalSemantics.Blocked.No_run -> (env, moves)
      | LTS.TemporalSemantics.Blocked.Stutter ->
          (* a failing assumption repeats the state: the formula's own
             predicate at this statement is the successor *)
          let self = State.appformula_of self_pvar self_state in
          let stays = Formula.mk_binop binop (Formula.mk_neg assume_fml) self in
          ( env,
            if Ctl.is_a phi then Formula.mk_and moves stays
            else Formula.mk_or moves stays ))
    else if LinkedStatement.is_exit stmt then
      (* the value of the next-state part at the end of the run: with a
         stutter the run stays at [exit], so [F]'s and [G]'s fixpoints reduce
         to the subformula read here ([false] and [true] beside it); with no
         successor [A] ranges over none ([true]) and [E] finds none
         ([false]); with every modality false at a final state, [false] *)
      let atom =
        match semantics.LTS.TemporalSemantics.terminating with
        | LTS.TemporalSemantics.Terminating.Stutter ->
            if Ctl.is_f phi then Atom.mk_false ()
            else if Ctl.is_g phi then Atom.mk_true ()
            else assert false
        | LTS.TemporalSemantics.Terminating.No_run ->
            if Ctl.is_a phi then Atom.mk_true () else Atom.mk_false ()
        | LTS.TemporalSemantics.Terminating.Final_state_false -> Atom.mk_false ()
      in
      (env, Formula.mk_atom atom)
    else if LinkedStatement.is_nop stmt then
      let nxt_stmt = LinkedStatement.let_nop stmt in
      let env, pvar, state = get_funinfo prev_env env phi !nxt_stmt in
      let fml = State.appformula_of pvar state in
      (env, fml)
    else raise (Error "unknown stmt")
  in
  let env, fml = next_formula_of_phi prev_env env phi stmt in
  let body =
    let binop =
      if Ctl.is_f phi then Formula.Or
      else if Ctl.is_g phi then Formula.And
      else assert false
    in
    Formula.mk_binop binop fml body
  in
  let bounds = State.bounds_of state in
  let fix =
    if Ctl.is_f phi then Predicate.Mu
    else if Ctl.is_g phi then Predicate.Nu
    else assert false
  in
  (env, MuCLP.Pred.make fix pvar bounds body)

let rec hes_of_c_rep_stmt ~semantics prev_env (env, preds_rev) phi stmt =
  let env, pvar, _ = get_funinfo prev_env env phi stmt in
  let exists =
    List.exists preds_rev ~f:(fun pred ->
        Stdlib.( = ) pvar pred.MuCLP.Pred.name)
  in
  if exists then (env, preds_rev)
  else
    let env, func = hesfunc_of_c_one ~semantics prev_env env phi stmt in
    let preds_rev = func :: preds_rev in
    LinkedStatement.get_next_statements stmt
    |> List.fold_left ~init:(env, preds_rev)
         ~f:(fun (env, preds_rev) nxt_stmt ->
           hes_of_c_rep_stmt ~semantics prev_env (env, preds_rev) phi nxt_stmt)

let rec get_next_phis ?(res = []) phi =
  match Ctl.unwrap phi with
  | PHI _ -> phi :: res
  | PHI2 (phi1, phi2) -> get_next_phis ~res:(get_next_phis ~res phi1) phi2
  | FORMULA _ -> res

let rec hes_of_c_rep_phi ~semantics prev_env (env, preds_rev) phi stmt =
  let dispose_next_phis phi (env, preds_rev) =
    List.fold_left (get_next_phis phi) ~init:(env, preds_rev)
      ~f:(fun (env, preds_rev) phi' ->
        hes_of_c_rep_phi ~semantics prev_env (env, preds_rev) phi' stmt)
  in
  if Ctl.is_unop phi then
    let env, preds_rev =
      hes_of_c_rep_stmt ~semantics prev_env (env, preds_rev) phi stmt
    in
    dispose_next_phis (Ctl.let_unop phi) (env, preds_rev)
  else (
    assert (Ctl.is_binop phi);
    let env, preds_rev = dispose_next_phis phi (env, preds_rev) in
    let env, fml = formula_of_phi prev_env env phi stmt in
    let env, pvar, state = get_funinfo prev_env env phi stmt in
    let func = MuCLP.Pred.make Predicate.Nu pvar (State.bounds_of state) fml in
    let preds_rev = preds_rev @ [ func ] in
    (env, preds_rev))

(* The query: [phi] holds at every initial state.  A program satisfies a CTL
   formula when every initial state of its Kripke structure does, and the
   initial states are all valuations that the initial assignments and
   assumptions allow -- a variable [init] leaves unassigned is any value.  So
   the free variables are bound universally and an initial assumption guards
   the formula, whatever the formula's outermost path quantifier: [E] chooses
   a path from a state, never the state.  Binding them existentially when
   [phi] began with [EF]/[EG] answered "some initial state", and with the
   guard written as an implication [exists x. x > 0 => P x] held by picking
   an [x] the assumption excludes, so any such property was valid.  With
   [initial_quantifier = Some_initial_state] the binding is existential and
   the guard a conjunction: some initial state the assumptions allow
   satisfies [phi]. *)
let query_of_c ~semantics prev_env env (phi, _, inits, stmt) =
  let env, pvar, state = get_funinfo prev_env env phi stmt in
  let state = List.fold_left ~f:Init.update_state ~init:state inits in
  let fml = State.appformula_of pvar state in
  let some =
    match semantics.LTS.TemporalSemantics.initial_quantifier with
    | LTS.TemporalSemantics.Initial_quantifier.Every_initial_state -> false
    | LTS.TemporalSemantics.Initial_quantifier.Some_initial_state -> true
  in
  let fml =
    List.fold_left
      ~f:(if some then Init.update_formula_E else Init.update_formula_A)
      ~init:fml inits
  in
  let bounds =
    Formula.tvs_of fml |> Set.to_list
    |> List.map ~f:(fun tvar -> (tvar, T_int.SInt))
  in
  ( env,
    Formula.mk_bind_if_bounded
      (if some then Formula.Exists else Formula.Forall)
      bounds fml )

(* whether the optimizer may replace a suffix that changes no observed
   variable by [exit]: only when [exit] stutters, which is what makes the
   replacement preserve the property *)
let trailing_ok semantics =
  LTS.TemporalSemantics.(
    Terminating.equal semantics.terminating Terminating.Stutter)

let hes_of_cctl ?(semantics = LTS.TemporalSemantics.default) ~print
    (phi, decls, inits, stmt) =
  let stmt = LinkedStatement.of_statement stmt in
  print @@ lazy "vvvvvvvvvvvvv Linked C vvvvvvvvvvvvv";
  print @@ lazy (LinkedStatement.string_of stmt);
  print @@ lazy "";
  let _, decls, inits, stmt =
    (* a CTL property may quantify paths existentially, so an initial value
       read once stays a parameter of the initial state; and a draw in the body
       read once may become a choice at the read only when the property cannot
       tell where along a path the branching happens *)
    Optimizer.optimize ~print ~trailing:(trailing_ok semantics)
      ~initial_reads_fresh:false ~body_reads_fresh:(Ctl.is_path_linear phi)
      (Ctl.get_fv phi) decls inits stmt
  in
  print @@ lazy "vvvvvvvvvvvvv Optimized Linked C vvvvvvvvvvvvv";
  print @@ lazy (LinkedStatement.string_of stmt);
  print @@ lazy "";
  let prev_env = StmtGraph.get_prev_env stmt in
  let env, preds = hes_of_c_rep_phi ~semantics prev_env ([], []) phi stmt in
  let _, query = query_of_c ~semantics prev_env env (phi, decls, inits, stmt) in
  let preds = List.rev preds in
  MuCLP.Problem.make preds query

let hes_of_chmes ?(semantics = LTS.TemporalSemantics.default) ~print
    (hmes, decls, inits, query_stmt) =
  let query_stmt = LinkedStatement.of_statement query_stmt in
  print @@ lazy "vvvvvvvvvvvvv Linked C vvvvvvvvvvvvv";
  print @@ lazy (LinkedStatement.string_of query_stmt);
  print @@ lazy "";
  (* [__terminated] (CSyntax.terminated_var) is not a variable: each atom
     over it is decided by the statement it is read at, so it is kept out of
     the variables the optimizer and the states see, and the optimizer may not
     replace a suffix by [exit], which would make a loop that never ends
     terminate *)
  let hmes_fv, uses_terminated =
    let all = HMES.get_ftv hmes in
    let rest =
      Set.filter all ~f:(fun (x, _) ->
          not (String.equal x CSyntax.terminated_var))
    in
    (rest, Set.length rest < Set.length all)
  in
  let _, _, inits, query_stmt =
    Optimizer.optimize ~print
      ~trailing:(trailing_ok semantics && not uses_terminated)
      ~initial_reads_fresh:
        LTS.TemporalSemantics.(
          Initial_quantifier.equal semantics.initial_quantifier
            Initial_quantifier.Every_initial_state)
        (* an LTL property is decided by the words of the runs from each
           initial state, which moving a draw in the body to its single read
           keeps up to stuttering, under either initial quantifier *)
      ~body_reads_fresh:true hmes_fv decls inits query_stmt
  in
  print @@ lazy "vvvvvvvvvvvvv Optimized Linked C vvvvvvvvvvvvv";
  print @@ lazy (LinkedStatement.string_of query_stmt);
  print @@ lazy "";
  let prev_env = StmtGraph.get_prev_env query_stmt in
  let stmts = LinkedStatement.get_all_statements query_stmt in
  (* make a table for stmt -> id *)
  let stmt_to_id = LinkedStatementHashtbl.create 1234 in
  List.iteri stmts ~f:(fun idx stmt ->
      LinkedStatementHashtbl.add stmt_to_id stmt idx);
  let id_of_stmt stmt = LinkedStatementHashtbl.find stmt_to_id stmt in
  let pvar_of stmt hmes_pvar =
    Ident.Pvar
      (sprintf "L%d%s" (id_of_stmt stmt + 1) (Ident.name_of_pvar hmes_pvar))
  in
  let live_vars_of =
    (* Which variables are live at a statement used to be answered by running a
       fresh backward dataflow fixpoint per program variable over the whole
       control-flow graph, once for every statement asked about. That is one
       factor of the graph size too many, and it made converting a loop body of
       n conditionals cost about n^4: the requests are linear in n (1,986 for
       125 distinct statements at n = 40), each fixpoint visits the graph about
       n^1.85 times because it is seeded from every statement in turn, and each
       visit merges a set that itself grows with the graph.

       The fixpoint does not need repeating. What it returns is already a map
       from *every* statement to that statement's answer, and the only use made
       of it here is to read the entry for the statement asked about, so one
       run from the query statement serves them all. Its variable set is then
       every variable used in the graph rather than only those used from the
       statement onwards, which is a superset -- and harmless, because a
       variable not used from a statement onwards has an empty read graph
       there and the filter below drops it anyway. Checked rather than assumed:
       the printed muCLP is byte-identical on all 46 of the 352 tracked LTL
       benchmarks that produce output, and on synthetic cascades up to n = 40.

       The table then caches the filtering, which is cheap but asked for about
       sixteen times per distinct statement. Physical identity is the right key:
       the control-flow graph is a graph of shared nodes. *)
    let rgenv = ReadGraph.get_rgenv ~defs:false hmes_fv prev_env query_stmt in
    let cache = LinkedStatementHashtbl.create 1234 in
    fun stmt ->
      match LinkedStatementHashtbl.find_opt cache stmt with
      | Some vars -> vars
      | None ->
          let vars =
            Variables.union hmes_fv
              (ReadGraph.rgenv_entries rgenv
              |> List.filter ~f:(fun (_, rg) ->
                  ReadGraph.rg_get stmt rg |> ReadGraph.is_read)
              |> List.map ~f:(fst >> fun (x, s) -> (Ident.name_of_tvar x, s))
              |> Variables.of_list)
          in
          LinkedStatementHashtbl.add cache stmt vars;
          vars
  in
  (* The memo above holds the variable set and not the [State.t], and it has to:
     [State.t] is a list of [Term.t ref] and [State.update] assigns through
     those references and hands the same list back, so a state that looks
     functionally updated is destructively updated. Callers below do exactly
     that.Each caller therefore needs its own [State.of_variables], which is
     cheap; what was expensive was the fixpoint, and that is what is cached. *)
  let state_of stmt = State.of_variables (live_vars_of stmt) in
  let hmes_preds, query_pvar = HMES.let_hmes hmes in
  let formula_of_dia stmt hmes_pvar =
    if LinkedStatement.is_assign stmt then
      let var_name, term, nxt_stmt = LinkedStatement.let_assign stmt in
      let state = state_of !nxt_stmt |> State.update var_name term in
      let pvar = pvar_of !nxt_stmt hmes_pvar in
      State.appformula_of pvar state
    else if LinkedStatement.is_assume stmt then (
      let fml, nxt_stmt = LinkedStatement.let_assume stmt in
      let pvar = pvar_of !nxt_stmt hmes_pvar in
      let state = state_of !nxt_stmt in
      let moves = Formula.mk_and fml (State.appformula_of pvar state) ~info:Dummy in
      match LTS.TemporalSemantics.blocked_for ~mode:"cltl" semantics with
      | LTS.TemporalSemantics.Blocked.No_run -> moves
      | LTS.TemporalSemantics.Blocked.Stutter ->
          (* a failing assumption repeats the state, so the automaton reads
             it again: a self-loop at this statement *)
          Formula.mk_or moves
            (Formula.mk_and
               (Formula.mk_neg fml ~info:Dummy)
               (State.appformula_of (pvar_of stmt hmes_pvar) (state_of stmt))
               ~info:Dummy)
            ~info:Dummy)
    else if LinkedStatement.is_exit stmt then (
      (* the end of the run: with a stutter its final state repeats for ever
         (a self-loop that keeps the state, which the automaton reads again);
         with no run, no successor *)
      match semantics.LTS.TemporalSemantics.terminating with
      | LTS.TemporalSemantics.Terminating.Stutter ->
          let pvar = pvar_of stmt hmes_pvar in
          let state = state_of stmt in
          State.appformula_of pvar state
      | LTS.TemporalSemantics.Terminating.No_run -> Formula.mk_false ()
      | LTS.TemporalSemantics.Terminating.Final_state_false ->
          (* refused for an LTL property before translation *)
          assert false)
    else if LinkedStatement.is_if stmt then
      let cond_fml, t_stmt, f_stmt = LinkedStatement.let_if stmt in
      let t_fml =
        State.appformula_of (pvar_of !t_stmt hmes_pvar) (state_of !t_stmt)
      in
      let f_fml =
        State.appformula_of (pvar_of !f_stmt hmes_pvar) (state_of !f_stmt)
      in
      Formula.mk_and
        (Formula.mk_imply cond_fml t_fml ~info:Dummy)
        (Formula.mk_imply
           (Formula.mk_neg cond_fml ~info:Dummy)
           f_fml ~info:Dummy)
        ~info:Dummy
    else if LinkedStatement.is_nondet stmt then
      let nxt_stmt1, nxt_stmt2 = LinkedStatement.let_nondet stmt in
      Formula.mk_or
        (State.appformula_of
           (pvar_of !nxt_stmt1 hmes_pvar)
           (state_of !nxt_stmt1))
        (State.appformula_of
           (pvar_of !nxt_stmt2 hmes_pvar)
           (state_of !nxt_stmt2))
        ~info:Dummy
    else if LinkedStatement.is_nondet_int_assign stmt then
      let var_name, nxt_stmt = LinkedStatement.let_nondet_int_assign stmt in
      let state = state_of !nxt_stmt in
      let body = State.appformula_of (pvar_of !nxt_stmt hmes_pvar) state in
      if State.mem var_name state then
        Formula.mk_exists [ (Ident.Tvar var_name, T_int.SInt) ] body ~info:Dummy
      else body
    else if LinkedStatement.is_nondet_real_assign stmt then
      let var_name, nxt_stmt = LinkedStatement.let_nondet_real_assign stmt in
      let state = state_of !nxt_stmt in
      let body = State.appformula_of (pvar_of !nxt_stmt hmes_pvar) state in
      if State.mem var_name state then
        Formula.mk_exists
          [ (Ident.Tvar var_name, T_real.SReal) ]
          body ~info:Dummy
      else body
    else if LinkedStatement.is_nop stmt then
      let nxt_stmt = LinkedStatement.let_nop stmt in
      let pvar = pvar_of !nxt_stmt hmes_pvar in
      State.appformula_of pvar (state_of !nxt_stmt)
    else failwith "not implemented"
  in
  let atom_of hmes_atom =
    if
      HMESAtom.(is_true hmes_atom || is_false hmes_atom || is_predapp hmes_atom)
    then HMESAtom.atom_of hmes_atom
    else failwith "not implemented"
  in
  let rec formula_of stmt hmes_pvar hmes_fml =
    if HMESFormula.is_and hmes_fml then
      let hmes_fml1, hmes_fml2 = HMESFormula.let_and hmes_fml in
      Formula.mk_and
        (formula_of stmt hmes_pvar hmes_fml1)
        (formula_of stmt hmes_pvar hmes_fml2)
        ~info:Dummy
    else if HMESFormula.is_or hmes_fml then
      let hmes_fml1, hmes_fml2 = HMESFormula.let_or hmes_fml in
      Formula.mk_or
        (formula_of stmt hmes_pvar hmes_fml1)
        (formula_of stmt hmes_pvar hmes_fml2)
        ~info:Dummy
    else if HMESFormula.is_box hmes_fml then failwith "not implemented"
    else if HMESFormula.is_dia hmes_fml then
      let hmes_fml' = HMESFormula.let_dia hmes_fml in
      (* todo *)
      let atom = HMESFormula.let_atom hmes_fml' in
      let pvar = HMESAtom.let_pvar atom in
      formula_of_dia stmt pvar
    else if HMESFormula.is_atom hmes_fml then
      let atom = HMESFormula.let_atom hmes_fml in
      let fml = Formula.mk_atom (atom_of atom) ~info:Dummy in
      if uses_terminated then
        Formula.subst
          (Map.Poly.singleton
             (Ident.Tvar CSyntax.terminated_var)
             (T_int.mk_int
                (if LinkedStatement.is_exit stmt then Z.one else Z.zero)
                ~info:Dummy))
          fml
      else fml
    else failwith "not implemented"
  in
  let hes_preds =
    List.fold_left ~init:[] hmes_preds
      ~f:(fun hes_preds (fix, pvar, hmes_fml) ->
        List.fold_left ~init:hes_preds stmts ~f:(fun hes_preds stmt ->
            let pvar' = pvar_of stmt pvar in
            let state = state_of stmt in
            let bounds = State.bounds_of state in
            (MuCLP.Pred.make fix pvar' bounds @@ formula_of stmt pvar hmes_fml)
            :: hes_preds))
    |> List.rev
  in
  let query =
    let pvar = pvar_of query_stmt query_pvar in
    let state = state_of query_stmt in
    let state = List.fold_left ~f:Init.update_state ~init:state inits in
    let fml = State.appformula_of pvar state in
    (* the negated problem: some run violates the property from some initial
       state (its dual: from every initial state every run satisfies it), or,
       with [Some_initial_state], from every initial state some run violates
       it (its dual: some initial state all of whose runs satisfy it) *)
    let some =
      match semantics.LTS.TemporalSemantics.initial_quantifier with
      | LTS.TemporalSemantics.Initial_quantifier.Every_initial_state -> false
      | LTS.TemporalSemantics.Initial_quantifier.Some_initial_state -> true
    in
    let fml =
      List.fold_left
        ~f:(if some then Init.update_formula_A else Init.update_formula_E)
        ~init:fml inits
    in
    let bounds =
      Set.to_list
      @@ Set.filter (Formula.sort_env_of fml)
           ~f:(fst >> Ident.tvar_to_pvar >> Stdlib.( <> ) pvar)
    in
    Formula.mk_bind_if_bounded
      (if some then Formula.Forall else Formula.Exists)
      bounds fml ~info:Dummy
  in
  let hes_neg =
    MuCLP.Util.typeinf ~print:(fun _ -> ())
    @@ MuCLP.Problem.make hes_preds query
  in
  print @@ lazy "vvvvvvvvvvvvv Converted Hes (neg) vvvvvvvvvvvvv";
  print @@ lazy (MuCLP.Problem.str_of hes_neg);
  print @@ lazy "";
  MuCLP.Util.get_dual hes_neg
