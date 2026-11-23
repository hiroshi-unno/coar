(* Z3 objects held until their context is deleted, so that the identifiers Z3
   gives terms do not depend on when the OCaml collector runs.

   Why: the bindings release a Z3 object when the collector finalizes its
   OCaml handle.  A released term node's identifier is reused by the next new
   node, and Z3 orders terms by identifier (its rewriter's monomial order, the
   orientation of an equality, the model finder's instantiation sets), so the
   search a question gets, and the model or the [unknown] it ends in, depended
   on which earlier handles the collector had finalized -- that is, on
   allocation elsewhere in the process, on another domain's or thread's
   schedule, and on [OCAMLRUNPARAM].  A CEGIS run is a sequence of questions,
   so one such draw early in a run decides the whole trajectory: the same run
   of the same binary on the same input answered on some runs and searched to
   its limit on others.

   [install ()] replaces, process-wide, the finalizer of every
   reference-counted kind of the bindings (terms, sorts and declarations,
   solvers, models, parameter sets, goals, tactics, simplifiers, probes,
   apply results, statistics, AST maps and vectors, function
   interpretations and their entries, fixed-point and optimisation engines)
   by one that keeps the object's Z3 reference and only does the bindings'
   other job, deleting the context once its last handle is finalized.  So
   inside a live context nothing referenced from OCaml is ever freed, and the
   identifiers a context hands out are a function of the calls made in it;
   the release of everything happens at one point, the deletion of the
   context, which frees all its objects whatever their counts.

   Ownership contract this sets for every caller of Z3 in the process: a
   context owns every object made in it until the context is deleted, and the
   context is deleted when no OCaml value refers to it or to anything made in
   it (as before).  The one exception is terms: a term handle's decrement is
   queued on its context when the collector finalizes the handle, and applied
   by [flush ()] in the domain that owns the context (the one that made its
   handles), at a point of that domain's own computation.  Between two
   flushes a context keeps every term it handed out; other kinds (solvers,
   models, ...) stay until the context is deleted, which measured as no
   visible memory, while held terms of a long-lived context took a short run
   from 0.3-0.5 GB to 0.6-1.2 GB.

   Determinism of [flush]: [Gc.full_major] first finalizes every handle the
   program no longer refers to, so the queue then holds exactly the handles
   unreachable at that point of the program, whatever the collector did
   before; the decrements are applied in the order of Z3's identifiers within
   each context.  So the nodes freed, and the order their identifiers return
   to Z3's free list, are a function of the program's own state at the call.
   A flush triggered by a memory reading would put the collector's schedule
   back; call it on a count of the program's own events.

   [install] must run before any other domain or thread exists: the
   collector reads a finalizer pointer without a lock.  It is idempotent.  It
   replaces the finalizer of every kind of the bindings, the context's own
   and the four Z3 keeps no count of included, since any handle can be the
   last of its context and its finalizer then deletes the context: term
   decrements are deferred only when all are replaced
   ([deferral_enabled ()]), so that every deletion discards the context's
   queue and no flush can reach a deleted context.

   Nothing is installed unless a caller asks: without [install] the
   bindings' own finalizers stay, and Z3 objects are released when the
   collector finalizes their handles.  The solver interface installs it when
   the solver configuration asks for it ([Z3interface.hold_objects]). *)

external install_stub : Obj.t -> int = "coar_z3_hold_install"
external uninstall_stub : unit -> unit = "coar_z3_hold_uninstall"
external kinds_stub : unit -> string list = "coar_z3_hold_kinds"
external flush_stub : unit -> int = "coar_z3_flush_domain"
external enable_deferral_stub : unit -> bool = "coar_z3_hold_enable_deferral"

(* one live object of every kind the OCaml API can make, in a context made
   for the purpose and dropped afterwards (its objects are then finalized by
   the held finalizer, and the context deleted with them) *)
let samples () : (string * Obj.t option) list =
  let ctx = Z3.mk_context [ ("model", "true") ] in
  let int = Z3.Arithmetic.Integer.mk_sort ctx in
  let f = Z3.FuncDecl.mk_func_decl_s ctx "coar_lifetime_f" [ int ] int in
  let num i = Z3.Arithmetic.Integer.mk_numeral_i ctx i in
  let app i = Z3.FuncDecl.apply f [ num i ] in
  let solver = Z3.Solver.mk_solver ctx None in
  Z3.Solver.add solver
    [
      Z3.Boolean.mk_eq ctx (app 0) (num 1);
      Z3.Boolean.mk_eq ctx (app 1) (num 2);
      Z3.Boolean.mk_eq ctx (app 2) (num 3);
    ];
  let model =
    match Z3.Solver.check solver [] with
    | Z3.Solver.SATISFIABLE -> Z3.Solver.get_model solver
    | _ -> None
  in
  let interp =
    Option.bind model (fun m -> Z3.Model.get_func_interp m f)
  in
  let entry =
    match interp with
    | Some fi -> (
        match Z3.Model.FuncInterp.get_entries fi with
        | e :: _ -> Some (Obj.repr e)
        | [] -> None)
    | None -> None
  in
  let goal = Z3.Goal.mk_goal ctx false false false in
  Z3.Goal.add goal [ Z3.Boolean.mk_eq ctx (app 0) (num 1) ];
  let tactic = Z3.Tactic.mk_tactic ctx "simplify" in
  let apply_result = Z3.Tactic.apply tactic goal None in
  let probe =
    match Z3.Probe.get_probe_names ctx with
    | name :: _ -> Some (Obj.repr (Z3.Probe.mk_probe ctx name))
    | [] -> None
  in
  let simplifier =
    match Z3.Simplifier.get_simplifier_names ctx with
    | name :: _ -> Some (Obj.repr (Z3.Simplifier.mk_simplifier ctx name))
    | [] -> None
  in
  (* the kinds the OCaml API makes only through [Z3native]; the API's context
     is the native one underneath (the same custom block) *)
  let nctx : Z3native.context = Obj.magic ctx in
  let native f = try Some (Obj.repr (f ())) with Z3.Error _ -> None in
  let sym = native (fun () -> Z3native.mk_string_symbol nctx "coar_lifetime_c") in
  let cons =
    try
      Some
        (Z3native.mk_constructor nctx
           (Z3native.mk_string_symbol nctx "coar_lifetime_c")
           (Z3native.mk_string_symbol nctx "coar_lifetime_is_c")
           0 [] [] [])
    with Z3.Error _ -> None
  in
  [
    ("context", Some (Obj.repr ctx));
    ("symbol", sym);
    ("constructor", Option.map Obj.repr cons);
    ( "constructor_list",
      Option.bind cons (fun c ->
          native (fun () -> Z3native.mk_constructor_list nctx 1 [ c ])) );
    ("rcf_num", native (fun () -> Z3native.rcf_mk_small_int nctx 0));
    ("parser_context", native (fun () -> Z3native.mk_parser_context nctx));
    ("ast", Some (Obj.repr (num 0)));
    ("params", Some (Obj.repr (Z3.Params.mk_params ctx)));
    ("param_descrs", Some (Obj.repr (Z3.Solver.get_param_descrs solver)));
    ("goal", Some (Obj.repr goal));
    ("tactic", Some (Obj.repr tactic));
    ("apply_result", Some (Obj.repr apply_result));
    ("solver", Some (Obj.repr solver));
    ("stats", Some (Obj.repr (Z3.Solver.get_statistics solver)));
    ("ast_map", Some (Obj.repr (Z3.AST.ASTMap.mk_ast_map ctx)));
    ("ast_vector", Some (Obj.repr (Z3.AST.ASTVector.mk_ast_vector ctx)));
    ("fixedpoint", Some (Obj.repr (Z3.Fixedpoint.mk_fixedpoint ctx)));
    ("optimize", Some (Obj.repr (Z3.Optimize.mk_opt ctx)));
    ("model", Option.map Obj.repr model);
    ("func_interp", Option.map Obj.repr interp);
    ("func_entry", entry);
    ("probe", probe);
    ("simplifier", simplifier);
  ]

(* the identifiers of the kinds whose handles hold their objects now *)
let kinds () = kinds_stub ()

(* whether any kind's handles hold their objects now ([install] has run and
   [uninstall] has not) *)
let held () = not (List.is_empty (kinds ()))

(* whether term decrements are deferred (and [flush] releases them): set by
   [install] once every kind is installed *)
let deferral = ref false (* global-ok: the finalizers are process-wide, set once at start-up *)
let deferral_enabled () = !deferral

(* per kind of the bindings, what [install] found: "installed", "not
   per-context" (a generic block whose finalizer never touches a context),
   "unknown kind", or "no sample" *)
let report = ref [] (* global-ok: what the process-wide install found, read by tests *)
let install_report () = !report

(* [defer]: queue term decrements for [flush] (when every kind is replaced);
   without it every kind, terms included, is held until its context goes *)
let install ?(defer = true) () =
  let r =
    List.map
      (fun (kind, sample) ->
        ( kind,
          match sample with
          | None -> "no sample"
          | Some o -> (
              match install_stub o with
              | -1 -> "not per-context"
              | -2 -> "unknown kind"
              | _ -> "installed") ))
      (samples ())
  in
  report := r;
  (* deferred only when no finalizer left as the bindings' can delete a
     context: every kind sampled, none unknown *)
  deferral :=
    defer
    && List.for_all (fun (_, st) -> st = "installed" || st = "not per-context") r
    && enable_deferral_stub ()

(* the bindings' own finalizers back, for every kind [install] replaced *)
let uninstall () =
  uninstall_stub ();
  deferral := false

(* [flush ()]: a full collection, then the queued term decrements of the
   calling domain's contexts, in identifier order; returns how many were
   applied.  Precondition: called by the domain that owns those contexts,
   with no Z3 call of that domain in progress and at a point of its own
   computation (see the header).  Costs a full major collection. *)
let flush () =
  if not !deferral then 0
  else (
    Gc.full_major ();
    flush_stub ())
