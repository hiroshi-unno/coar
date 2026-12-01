(* Satisfiability of quantifier-free nonlinear real arithmetic by Z3, with
   the model read back exactly: [sat f] is [Unsat] or [Sat m], where
   [m.(i)] is the value of variable [i] as a real algebraic number of [Ran].

   Contract.  [Sat m] is returned only when [Formula.eval_at m f] holds, i.e.
   after the model has been re-checked by exact arithmetic here; Z3's model is
   evidence, never trusted.  [Unsat] is Z3's answer for a quantifier-free real
   formula, which its nlsat procedure decides exactly.  When Z3 answers
   unknown, or a model value cannot be read back exactly, or the read-back
   model does not satisfy [f], the function raises [Unknown] with the reason:
   never a wrong answer.

   Variables are the integers 0 .. nvars-1 of [Poly]; [nvars] must exceed
   every variable of [f] (unused variables get the value 0).

   Z3 represents an irrational model value as an algebraic number given by an
   integer polynomial and the index of its root; the value is rebuilt as the
   root of that polynomial lying in an interval Z3 also reports, isolated by
   [Ran], so the result does not depend on the coefficient order or the root
   numbering of Z3's API. *)

exception Unknown of string

type result = Unsat | Sat of Ran.t array

(* One Z3 context per domain, made on the domain's first query: a Z3 context
   must not be used by two domains at once, and a module-level [lazy] forced
   for the first time by two domains at once raises [Lazy.Undefined] in one. *)
let ctx_key = Domain.DLS.new_key (fun () -> Z3.mk_context [ ("model", "true") ])
let var ctx i = Z3.Arithmetic.Real.mk_const_s ctx (Printf.sprintf "v%d" i)
let num ctx q = Z3.Arithmetic.Real.mk_numeral_s ctx (Q.to_string q)

(* [monomials p]: [p] as its nonzero terms [(c, [(v, e); ...])], each the
   coefficient [c] times the product of the powers [v^e] (e >= 1), every
   variable at most once; their sum is [p]. *)
let rec monomials (p : Poly.t) =
  match p with
  | Poly.C q -> if Q.equal q Q.zero then [] else [ (q, []) ]
  | Poly.P (v, cs) ->
      List.concat
        (List.mapi
           (fun i c ->
             List.map
               (fun (q, m) -> (q, if i = 0 then m else (v, i) :: m))
               (monomials c))
           (Array.to_list cs))

(* [expr_of_poly ctx p]: [p] as a Z3 real term, written expanded as a sum of
   monomials [c * x * ... * y] (a power as repeated factors), the same
   polynomial as [p].
   Why expanded and not in Horner form ((c_n x + c_(n-1)) x + ...): the form
   of the term decides Z3's cost, not only its polynomial.  A satisfiability
   query of 3 variables and 52 atoms, one of them of degree 6 with large
   coefficients, did not end within 120 s in Horner form, through this API
   and on the Z3 5.1.0 command line alike, while the same formula written
   expanded was answered unsat in 0.06 s in-process and 0.08 s on the
   command line, with the same context, the same QF_NRA solver and no
   parameter changed.  The answer cannot change (the term denotes the same
   polynomial); only the work before and inside nlsat does. *)
let expr_of_poly ctx (p : Poly.t) =
  let term (q, m) =
    let xs =
      List.concat_map (fun (v, e) -> List.init e (fun _ -> var ctx v)) m
    in
    match xs with
    | [] -> num ctx q
    | [ x ] when Q.equal q Q.one -> x
    | _ when Q.equal q Q.one -> Z3.Arithmetic.mk_mul ctx xs
    | _ -> Z3.Arithmetic.mk_mul ctx (num ctx q :: xs)
  in
  match monomials p with
  | [] -> num ctx Q.zero
  | [ m ] -> term m
  | ms -> Z3.Arithmetic.mk_add ctx (List.map term ms)

let rec expr_of_formula ctx (f : Formula.t) =
  match f with
  | Formula.True -> Z3.Boolean.mk_true ctx
  | Formula.False -> Z3.Boolean.mk_false ctx
  | Formula.Atom (p, rel) -> (
      let e = expr_of_poly ctx p and z = num ctx Q.zero in
      match rel with
      | Formula.Lt -> Z3.Arithmetic.mk_lt ctx e z
      | Formula.Le -> Z3.Arithmetic.mk_le ctx e z
      | Formula.Eq -> Z3.Boolean.mk_eq ctx e z
      | Formula.Ne -> Z3.Boolean.mk_not ctx (Z3.Boolean.mk_eq ctx e z)
      | Formula.Ge -> Z3.Arithmetic.mk_ge ctx e z
      | Formula.Gt -> Z3.Arithmetic.mk_gt ctx e z)
  | Formula.And fs -> Z3.Boolean.mk_and ctx (List.map (expr_of_formula ctx) fs)
  | Formula.Or fs -> Z3.Boolean.mk_or ctx (List.map (expr_of_formula ctx) fs)
  | Formula.Not f -> Z3.Boolean.mk_not ctx (expr_of_formula ctx f)

let q_of_numeral ctx (e : Z3.Expr.expr) =
  Q.of_string
    (Z3native.get_numeral_string
       (Obj.magic ctx : Z3native.context)
       (Obj.magic e : Z3native.ast))

(* [ran_of_value ctx e]: a model value as an exact real algebraic number *)
let ran_of_value ctx (e : Z3.Expr.expr) =
  if Z3.Arithmetic.is_rat_numeral e then
    Ran.of_q (Z3.Arithmetic.Real.get_ratio e)
  else if Z3.Arithmetic.is_algebraic_number e then
    let nctx = (Obj.magic ctx : Z3native.context)
    and ne = (Obj.magic e : Z3native.ast) in
    let vec = Z3native.algebraic_get_poly nctx ne in
    let n = Z3native.ast_vector_size nctx vec in
    let coeffs =
      Array.init n (fun i ->
          Q.of_string
            (Z3native.get_numeral_string nctx
               (Z3native.ast_vector_get nctx vec i)))
    in
    (* the coefficients in increasing degree, as Z3's API documents; the root
       is chosen by the enclosing interval below, so a reversed order would
       only make the selection fail (and raise), never pick a wrong root *)
    let p = Poly.mk 0 (Array.map Poly.const coeffs) in
    let lo =
      q_of_numeral ctx
        (Obj.magic (Z3native.get_algebraic_number_lower nctx ne 32)
          : Z3.Expr.expr)
    and hi =
      q_of_numeral ctx
        (Obj.magic (Z3native.get_algebraic_number_upper nctx ne 32)
          : Z3.Expr.expr)
    in
    let inside r =
      Ran.compare r (Ran.of_q lo) >= 0 && Ran.compare r (Ran.of_q hi) <= 0
    in
    match List.filter inside (Ran.roots p) with
    | [ r ] -> r
    | _ ->
        raise
          (Unknown
             (Printf.sprintf "cannot read back the algebraic model value %s"
                (Z3.Expr.to_string e)))
  else
    raise
      (Unknown
         (Printf.sprintf "unexpected model value %s" (Z3.Expr.to_string e)))

(* Restarts.  Z3's nlsat orders the formula's variables by a heuristic whose
   ties are broken differently from one context state to the next, and the
   cost of one query is heavy-tailed in that order: a query of nine variables
   that the Z3 command line answers in 0.07 s took 0.03 s to 50 s through this
   API on repeated identical calls, and an unsatisfiable one needed about
   105,000 conflicts (16 s) under the default order against 0.1-2.3 s under
   ten shuffled orders.  So the query is asked as a sequence of attempts with
   a conflict budget that doubles each time: the first with Z3's own QF_NRA
   strategy (the order it has always used), the later ones with nlsat on a
   shuffled variable order drawn from the attempt's seed, and, when every
   budget is exhausted, once more with the QF_NRA strategy and no budget.
   Only an attempt that ends its search answers; an exhausted budget is
   unknown and moves to the next attempt, so the answers are those of the
   unbounded call (Unsat is nlsat's exact decision, Sat is re-checked below)
   and only the time to reach one changes.  A budget counts conflicts, not
   seconds, so it does not depend on the machine's load.  Restarting with a
   randomised order against a heavy-tailed cost is the remedy of Gomes,
   Selman, Crato and Kautz, J. Automated Reasoning 24(1-2), 2000, and
   doubling budgets bound the work wasted on attempts that time out by the
   work of the last one. *)
(* The first attempt keeps Z3's own order up to 8,000 conflicts (about a
   second of nlsat search) because its models steer the caller: with a first
   budget of 500, queries the default order answers in a few thousand
   conflicts got their models from shuffled orders instead, and a search
   whose model-based projections start from those models took a third more
   checks per unfolding depth on a gap problem and lost its proof at 120 s. *)
let first_budget = 8000
let budgeted_attempts = 12

(* Fixed tactics (off unless set, see [set_fixed_tactic]): with it, the
   first and the last attempt (and a query with a resource budget) run the
   tactic [simplify; propagate-values; qfnra-nlsat] instead of the solver Z3
   makes for the logic QF_NRA, and the shuffled attempts are unchanged.  Why
   an option: Z3's QF_NRA strategy is a cascade whose steps are cut by
   wall-clock limits ([try_for] of 3 to 100 seconds around nlsat runs with
   different orders and seeds) and whose tier is chosen by a probe of the
   process's memory use, so which step answers a query, and so which of the
   equally valid models comes back, depends on the machine's load and on how
   much garbage the run has not yet collected.  The models steer the searches
   that call this module, and the same input took visibly different searches
   run to run (a valid answer at depth 4 in one run, at depth 5 or a
   memory-out in others).  With a fixed tactic, conflict budgets and fixed
   seeds, every attempt's outcome is a function of the query alone (and of
   the solver's address layout, which the caller fixes separately).  The
   answers keep their meaning either way: nlsat decides QF_NRA exactly, and a
   model is re-checked below.  It is not the default because the searches
   it steers answered differently on some inputs (one input lost under a
   portfolio search, two gained under another); it is a repeatability
   option. *)
let fixed_tactic_key : bool ref Domain.DLS.key =
  Domain.DLS.new_key (fun () -> ref false)

let set_fixed_tactic b = Domain.DLS.get fixed_tactic_key := b
let fixed_tactic () = !(Domain.DLS.get fixed_tactic_key)

let nlsat_tactic ctx ps =
  Z3.Tactic.and_then ctx
    (Z3.Tactic.mk_tactic ctx "simplify")
    (Z3.Tactic.mk_tactic ctx "propagate-values")
    [ Z3.Tactic.using_params ctx (Z3.Tactic.mk_tactic ctx "qfnra-nlsat") ps ]

let make_solver ctx attempt =
  if (attempt = 0 || attempt > budgeted_attempts) && fixed_tactic () then begin
    let ps = Z3.Params.mk_params ctx in
    if attempt = 0 then
      Z3.Params.add_int ps
        (Z3.Symbol.mk_string ctx "max_conflicts")
        first_budget;
    Z3.Solver.mk_solver_t ctx (nlsat_tactic ctx ps)
  end
  else if attempt = 0 || attempt > budgeted_attempts then begin
    let s = Z3.Solver.mk_solver_s ctx "QF_NRA" in
    if attempt = 0 then begin
      let ps = Z3.Params.mk_params ctx in
      Z3.Params.add_int ps
        (Z3.Symbol.mk_string ctx "max_conflicts")
        first_budget;
      Z3.Solver.set_parameters s ps
    end;
    s
  end
  else
    let ps = Z3.Params.mk_params ctx in
    Z3.Params.add_int ps
      (Z3.Symbol.mk_string ctx "max_conflicts")
      (first_budget lsl attempt);
    Z3.Params.add_bool ps (Z3.Symbol.mk_string ctx "shuffle_vars") true;
    Z3.Params.add_int ps (Z3.Symbol.mk_string ctx "seed") attempt;
    Z3.Solver.mk_solver_t ctx
      (Z3.Tactic.using_params ctx (Z3.Tactic.mk_tactic ctx "qfnra-nlsat") ps)

(* The solvers of the attempts, made once per domain (like the context) and
   emptied with [reset] before each query.  Why not a new solver per query:
   making one builds Z3's whole QF_NRA strategy (dozens of tactics, each
   reading its parameters by name) and freeing it destroys them again; on a
   run of about 1,900 small queries that construction, not the search, was
   most of the CPU time (string comparisons in parameter lookups, allocation
   and tactic destructors under perf), and it grew with every extra object
   the restarts made.  [reset] removes the assertions and keeps the
   strategy and its parameters, and a query is a single [check] of the
   assertions it was given, so no state of an earlier query reaches it but
   the solver's configuration. *)
let solvers_key : (int * int * bool, Z3.Solver.solver) Hashtbl.t Domain.DLS.key =
  Domain.DLS.new_key (fun () -> Hashtbl.create 16)

(* Work budgets of the attempts (off unless set, see [set_attempt_work]):
   [Some w] gives the budgeted attempt [k] (0 <= k <= [budgeted_attempts])
   Z3's resource limit [w * 2^k] beside its conflict budget, and lets the
   caller's pause point run before every attempt after the first.  Why: a
   conflict budget bounds an attempt's work only when conflicts cost about
   the same; under an unlucky variable order a conflict can cost seconds
   (algebraic-number arithmetic), and one in-process query whose three
   first attempts the Z3 5.1.0 command line answers in 1-2 s in all ran for
   270 s inside a run.  A resource limit is Z3's own count of its work, so an
   attempt that is slow per conflict also ends, and the next order is tried.
   The answers are those of the unbounded call, as for the conflict budgets:
   an exhausted budget is unknown and moves on, and the last attempt has no
   budget at all.  A pause between attempts holds no solver state open (the
   next attempt resets its solver and asserts the query again), so a caller
   that interleaves computations as fibers may switch there. *)
let attempt_work_key : int option ref Domain.DLS.key =
  Domain.DLS.new_key (fun () -> ref None)

let set_attempt_work w = Domain.DLS.get attempt_work_key := w

(* the resource limit of attempt [k] under work budgets, [None] without *)
let attempt_rlimit attempt =
  match !(Domain.DLS.get attempt_work_key) with
  | Some w when attempt <= budgeted_attempts -> Some (w lsl attempt)
  | _ -> None

let solver_for ctx attempt =
  let tbl = Domain.DLS.get solvers_key in
  let rl = attempt_rlimit attempt in
  let key = (attempt, Option.value rl ~default:0, fixed_tactic ()) in
  let s =
    match Hashtbl.find_opt tbl key with
    | Some s -> s
    | None ->
        let s = make_solver ctx attempt in
        (match rl with
        | Some r ->
            let ps = Z3.Params.mk_params ctx in
            Z3.Params.add_int ps (Z3.Symbol.mk_string ctx "rlimit") r;
            Z3.Solver.set_parameters s ps
        | None -> ());
        Hashtbl.replace tbl key s;
        s
  in
  Z3.Solver.reset s;
  s

(* With the environment variable NRASAT_TRACE set to a number of seconds
   (a diagnostic, off by default), every attempt that takes at least that
   long prints its number, answer, CPU time, conflicts and resource count on
   stderr. *)
let trace_min =
  Option.bind (Sys.getenv_opt "NRASAT_TRACE") float_of_string_opt

let stat_of solver name =
  match
    Z3.Statistics.get (Z3.Solver.get_statistics solver) name
  with
  | Some e -> Z3.Statistics.Entry.to_string_value e
  | None -> "-"

(* The solver of a query with a resource budget ([sat ~rlimit]): Z3's
   QF_NRA strategy (the fixed tactic under [set_fixed_tactic]) with the
   resource limit [rlimit], one per domain, limit and choice, emptied before
   each query like the others. *)
let limited_key : (int * bool, Z3.Solver.solver) Hashtbl.t Domain.DLS.key =
  Domain.DLS.new_key (fun () -> Hashtbl.create 4)

let limited_solver ctx rlimit =
  let tbl = Domain.DLS.get limited_key in
  let s =
    let key = (rlimit, fixed_tactic ()) in
    match Hashtbl.find_opt tbl key with
    | Some s -> s
    | None ->
        let s =
          if fixed_tactic () then
            Z3.Solver.mk_solver_t ctx
              (nlsat_tactic ctx (Z3.Params.mk_params ctx))
          else Z3.Solver.mk_solver_s ctx "QF_NRA"
        in
        let ps = Z3.Params.mk_params ctx in
        Z3.Params.add_int ps (Z3.Symbol.mk_string ctx "rlimit") rlimit;
        Z3.Solver.set_parameters s ps;
        Hashtbl.replace tbl key s;
        s
  in
  Z3.Solver.reset s;
  s

(* SMT-core attempt (off unless set, see [set_smt_work]): with [Some w], a
   query without a resource budget ([sat] with no [rlimit]) is first asked of
   Z3's [smt] tactic -- its CDCL(T) core with the nonlinear arithmetic solver
   -- within Z3's resource limit [w], before the attempts above.  Why: on
   queries of the stochastic Horn search's violation step (5 to 20 variables,
   up to 5,000 atoms, one large disjunction), the Z3 5.1.0 command line
   answered five of six such queries by the [smt] tactic alone in 0.2 to
   18.5 s, while the nlsat attempts took about 50 s or did not end within
   600 s; Z3's own QF_NRA strategy often reached its answer only in its
   last step, which is that SMT core, after wall-clock-cut nlsat steps.
   Exactness is that of the other attempts: [Sat] is returned only after the
   exact re-check below; a model that cannot be read back exactly or fails
   the re-check, an exhausted limit and any [unknown] move on to the
   attempts above, which end with an unbounded one; [Unsat] is Z3's
   refutation of a quantifier-free real formula, the same evidence as the
   nlsat attempts' [Unsat] and as [incr_check]'s.  A resource limit, not
   seconds, so the attempt's outcome does not depend on the machine's
   load.  The limit does not bound all of the attempt's time: on a query of
   7 variables and 640 atoms that this attempt answers in 0.01-0.4 s, one
   check ran 160 s while Z3's resource count rose by 67,000 of the
   2,000,000 allowed, deterministically, when the context had built one
   more term before the call; a new solver did not change it, a new
   context did.  So an attempt can hold a caller for minutes without its
   limit running out. *)
let smt_work_key : int option ref Domain.DLS.key =
  Domain.DLS.new_key (fun () -> ref None)

let set_smt_work w = Domain.DLS.get smt_work_key := w

let smt_solvers_key : (int, Z3.Solver.solver) Hashtbl.t Domain.DLS.key =
  Domain.DLS.new_key (fun () -> Hashtbl.create 2)

(* the [smt] tactic's solver under resource limit [w], one per domain and
   limit, emptied before each query like the attempts' solvers *)
let smt_solver ctx w =
  let tbl = Domain.DLS.get smt_solvers_key in
  let s =
    match Hashtbl.find_opt tbl w with
    | Some s -> s
    | None ->
        let s = Z3.Solver.mk_solver_t ctx (Z3.Tactic.mk_tactic ctx "smt") in
        let ps = Z3.Params.mk_params ctx in
        Z3.Params.add_int ps (Z3.Symbol.mk_string ctx "rlimit") w;
        Z3.Solver.set_parameters s ps;
        Hashtbl.replace tbl w s;
        s
  in
  Z3.Solver.reset s;
  s

(* [read_model ctx solver ~nvars f]: the model of a satisfiable [check] read
   back exactly and re-checked against [f]: [Some m] only when
   [Formula.eval_at m f] holds; [Unknown] when there is no model, a value
   cannot be read back, or the re-check fails *)
let read_model ctx solver ~nvars f =
  match Z3.Solver.get_model solver with
  | None -> raise (Unknown "Z3 gave no model")
  | Some model ->
      let m =
        Array.init nvars (fun i ->
            match Z3.Model.eval model (var ctx i) true with
            | Some e -> ran_of_value ctx e
            | None -> Ran.of_q Q.zero)
      in
      if Formula.eval_at m f then m
      else raise (Unknown "Z3's model fails the exact re-check")

(* counts of the SMT-core attempts that answered and of those passed on to
   the nlsat attempts: statistics only, never read by a decision *)
let smt_answered = Atomic.make 0 (* global-ok: per-process statistics, atomic, never read by a decision *)
let smt_passed = Atomic.make 0 (* global-ok: per-process statistics, atomic, never read by a decision *)

(* [smt_attempt ctx e ~nvars f]: [Some r] when the SMT-core attempt decides
   [f] (whose Z3 term is [e]) exactly, [None] when the query goes on to the
   nlsat attempts *)
let smt_attempt ctx e ~nvars f =
  match !(Domain.DLS.get smt_work_key) with
  | None -> None
  | Some w ->
      let solver = smt_solver ctx w in
      Z3.Solver.add solver [ e ];
      let t0 = Sys.time () in
      let r = Z3.Solver.check solver [] in
      (match trace_min with
      | Some mn when Sys.time () -. t0 >= mn ->
          prerr_endline
            (Printf.sprintf "[nrasat] smt attempt %s %.2fs rlimit=%s vars=%d"
               (match r with
               | Z3.Solver.SATISFIABLE -> "sat"
               | Z3.Solver.UNSATISFIABLE -> "unsat"
               | Z3.Solver.UNKNOWN ->
                   "unknown:" ^ Z3.Solver.get_reason_unknown solver)
               (Sys.time () -. t0)
               (stat_of solver "rlimit count")
               nvars)
      | _ -> ());
      let answer =
        match r with
        | Z3.Solver.UNSATISFIABLE -> Some Unsat
        | Z3.Solver.UNKNOWN -> None
        | Z3.Solver.SATISFIABLE -> (
            match read_model ctx solver ~nvars f with
            | m -> Some (Sat m)
            | exception Unknown _ -> None)
      in
      Atomic.incr (if Option.is_some answer then smt_answered else smt_passed);
      answer

(* [sat ?rlimit ~nvars f]: see the header.  With [rlimit], one attempt of
   Z3's QF_NRA strategy within that resource limit (Z3's count of its own
   work, algebraic-number arithmetic included, so independent of the
   machine's load), and [Unknown] when it is exhausted: for a caller to
   whom an undecided answer is safe.  Why a resource limit and not the
   restarts' conflict budget: a query whose cost is the root isolation of
   algebraic numbers makes few conflicts, each of them slow; one such query
   of 260 kB over 5 variables did not end in 200 s in-process, and the
   Z3 5.1.0 command line answered unknown at rlimit 5,000,000 in 2.5 s.
   Without [rlimit], the SMT-core attempt (when [set_smt_work] set one) comes
   before the attempts and answers only when it decides exactly. *)
let sat ?rlimit ~nvars (f : Formula.t) =
  let ctx = Domain.DLS.get ctx_key in
  let e = expr_of_formula ctx f in
  let rec attempt k =
    if k > 0 && Option.is_some !(Domain.DLS.get attempt_work_key) then
      Stats.pause_point ();
    let solver = solver_for ctx k in
    Z3.Solver.add solver [ e ];
    let t0 = Sys.time () in
    let r = Z3.Solver.check solver [] in
    (match trace_min with
    | Some m when Sys.time () -. t0 >= m ->
        prerr_endline
          (Printf.sprintf "[nrasat] attempt %d %s %.2fs conflicts=%s rlimit=%s vars=%d"
             k
             (match r with
             | Z3.Solver.SATISFIABLE -> "sat"
             | Z3.Solver.UNSATISFIABLE -> "unsat"
             | Z3.Solver.UNKNOWN -> "unknown:" ^ Z3.Solver.get_reason_unknown solver)
             (Sys.time () -. t0)
             (stat_of solver "nlsat conflicts")
             (stat_of solver "rlimit count")
             nvars)
    | _ -> ());
    match r with
    | Z3.Solver.UNKNOWN when k <= budgeted_attempts -> attempt (k + 1)
    | r -> (solver, r)
  in
  let decide () =
    let solver, r =
      match rlimit with
      | None -> attempt 0
      | Some l ->
          let solver = limited_solver ctx l in
          Z3.Solver.add solver [ e ];
          (solver, Z3.Solver.check solver [])
    in
    match r with
    | Z3.Solver.UNSATISFIABLE -> Unsat
    | Z3.Solver.UNKNOWN ->
        raise
          (Unknown
             ("Z3 answered unknown: " ^ Z3.Solver.get_reason_unknown solver))
    | Z3.Solver.SATISFIABLE -> Sat (read_model ctx solver ~nvars f)
  in
  match if Option.is_none rlimit then smt_attempt ctx e ~nvars f else None with
  | Some r -> r
  | None -> decide ()

(* [pin x a]: a quantifier-free formula whose only solution in variable [x]
   is the real algebraic number [a]: [x = q] for a rational, and otherwise
   [p(x) = 0 /\ lo < x < hi] for the defining polynomial and an isolating
   interval. *)
let pin x (a : Ran.t) =
  match Ran.norm a with
  | Ran.Rat q -> Formula.atom (Poly.sub (Poly.var x) (Poly.const q)) Formula.Eq
  | Ran.Alg al ->
      let p = Ran.of_u x al.p in
      Formula.and_
        [
          Formula.atom p Formula.Eq;
          Formula.atom (Poly.sub (Poly.var x) (Poly.const al.lo)) Formula.Gt;
          Formula.atom (Poly.sub (Poly.var x) (Poly.const al.hi)) Formula.Lt;
        ]

(* Incremental queries for a loop that strengthens one formula by conjuncts:
   [incr_create ~nvars f] starts a session asserting [f], [incr_add t g]
   conjoins [g], and [incr_check t] decides the conjunction of everything
   asserted so far, with the same contract as [sat] on that conjunction:
   [Sat m] only after [Formula.eval_at m] of the whole conjunction holds,
   [Unsat] only on Z3's answer, [Unknown] never a wrong answer.

   How.  The session keeps one Z3 solver of the SMT core ([mk_simple_solver]),
   which is incremental: assertions stay in it, and what it learned of the
   earlier conjuncts (its lemmas, its arithmetic state) is kept from one check
   to the next.  Its nonlinear arithmetic is incomplete, so a check that ends
   unknown, or exhausts the resource limit, or yields a model the exact
   re-check rejects, is asked once more of [sat] on the whole conjunction --
   the complete nlsat path, with its restarts.  The SMT core's [Unsat] is
   Z3's refutation of a quantifier-free real formula, the same evidence as
   [sat]'s.

   Why.  A covering by models asks for a model of phi /\ not(psi_1) /\ ... /\
   not(psi_k) once per disjunct psi_k; asked afresh every round, the query
   re-sends phi and all the negations, and nlsat re-solves it from nothing,
   so the cost of a round grows with the number of disjuncts (on a 3-variable
   covering of the strongest interpolant, rounds near the 800th took about
   12 s each). *)
type incr = {
  i_ctx : Z3.context;
  i_solver : Z3.Solver.solver;
  i_nvars : int;
  mutable i_fs : Formula.t list; (* everything asserted, newest first *)
}

(* the SMT core's resource limit per check: an exhausted limit only moves the
   check to [sat], so the value changes the time, never the answer *)
let incr_rlimit = 20_000_000

let incr_create ~nvars f =
  let ctx = Domain.DLS.get ctx_key in
  let s = Z3.Solver.mk_simple_solver ctx in
  let ps = Z3.Params.mk_params ctx in
  Z3.Params.add_int ps (Z3.Symbol.mk_string ctx "rlimit") incr_rlimit;
  Z3.Solver.set_parameters s ps;
  (* No algebraic-number search in the SMT core: its nonlinear arithmetic
     calls the nra solver when linearization finds no lemma, and there a
     check of a 3-variable covering ran for more than 20 minutes in Sturm
     sequences of algebraic-number additions without reaching the resource
     limit.  Without it a nonlinear check the linearization cannot decide is
     unknown and goes to [sat]'s nlsat path, so only the time changes (on a
     158 kB covering: 101 checks answered by the session, 79 passed on, 4.5 s
     against 6.4 s with nra).  Z3 5.x names the parameter arith.nl.nra and
     rejects an unknown name at the first check. *)
  let ps = Z3.Params.mk_params ctx in
  Z3.Params.add_bool ps (Z3.Symbol.mk_string ctx "arith.nl.nra") false;
  Z3.Solver.set_parameters s ps;
  Z3.Solver.add s [ expr_of_formula ctx f ];
  { i_ctx = ctx; i_solver = s; i_nvars = nvars; i_fs = [ f ] }

let incr_add t g =
  t.i_fs <- g :: t.i_fs;
  Z3.Solver.add t.i_solver [ expr_of_formula t.i_ctx g ]

(* counts of the checks the SMT core answered and of those passed to [sat]:
   statistics only (a caller reads a difference to count fallbacks in its
   own table); an increment by another domain can only miscount that
   statistic, never change an answer *)
let incr_answered = Atomic.make 0 (* global-ok: per-process statistics, atomic, never read by a decision *)
let incr_fallback = Atomic.make 0 (* global-ok: per-process statistics, atomic, never read by a decision *)

let incr_check t =
  let whole () = Formula.and_ (List.rev t.i_fs) in
  let fallback () =
    Atomic.incr incr_fallback;
    sat ~nvars:t.i_nvars (whole ())
  in
  match Z3.Solver.check t.i_solver [] with
  | Z3.Solver.UNSATISFIABLE ->
      Atomic.incr incr_answered;
      Unsat
  | Z3.Solver.UNKNOWN -> fallback ()
  | Z3.Solver.SATISFIABLE -> (
      match Z3.Solver.get_model t.i_solver with
      | None -> fallback ()
      | Some model -> (
          match
            Array.init t.i_nvars (fun i ->
                match Z3.Model.eval model (var t.i_ctx i) true with
                | Some e -> ran_of_value t.i_ctx e
                | None -> Ran.of_q Q.zero)
          with
          | exception Unknown _ -> fallback ()
          | m ->
              if Formula.eval_at m (whole ()) then (
                Atomic.incr incr_answered;
                Sat m)
              else fallback ()))
