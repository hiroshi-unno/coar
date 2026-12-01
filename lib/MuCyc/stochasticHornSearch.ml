(* Property-directed reachability for stochastic Horn clauses: proving or
   refuting that the least model of a system of clauses
     phi_P => P(x_1, ..., x_n)        (one clause per predicate P)
   whose bodies are built from
     top | bot | phi \/ phi | phi /\ phi | ite(c, phi, phi)
     | exists z. phi | Rnd z ~ pi. phi | P(t_1, ..., t_m)
   (c a quantifier-free real constraint, t_j polynomials over Q) gives the
   initial predicate a value at most p at the point s0.  The semantics reads
   top as 1, bot as 0, \/ as max, /\ as min, ite as a case split, exists as a
   supremum over the reals, Rnd as an expectation over a draw with density
   pi, and a predicate application as its value at the arguments.

   The procedure is the refinement procedure of the paper "Property-Directed
   Reachability for Stochastic Horn Clauses" (Tsukada, Unno et al., in
   preparation), in its implementation-oriented form, where every function
   is held as a quantifier-free formula over (x, tau), tau a value variable
   in [0, 1]:
   - an upper bound U is a finite set of formulas chi(x, tau), denoting the
     pointwise minimum of their upper readings
     sup ({0} u {tau in [0, 1] : chi(x, tau)}) (the empty set denotes 1);
   - a cap Q(x, tau) denotes its lower reading
     inf ({1} u {tau in [0, 1] : Q(x, tau)});
   - a witness W(x, tau) denotes its upper reading, a lower bound on the
     true value.
   [refine node q] either lowers the upper bounds of the trace below [node]
   so that the bound at [node] is at most the cap's reading (Success), or
   returns a witness whose reading is at most the true value and exceeds the
   cap's reading somewhere (Failure).  Every check is a satisfiability query
   of quantifier-free nonlinear real arithmetic ([Cad.NraSat], exact models),
   every projection a single-cell model-based projection ([cell_impl]:
   the levelwise cell on Lazard's projection by default, or the cell of a
   full decomposition), and every interpolant a formula between the two
   sides of a refuted comparison.  The outer loop unfolds the clauses one
   more step, refines the new root against the point cap
   [x = s0 /\ tau >= p], answers Refuted on a failure, and answers Proved
   when the frame at some depth is below the frame one depth lower (an
   inductive upper bound).

   Variable discipline.  A node's domain has [dom] real variables
   0 .. dom-1 (the predicate's arguments, then the variables bound by
   enclosing exists and Rnd binders, outermost first); a bound, a cap or a
   witness at the node is a formula over 0 .. dom, variable [dom] being tau.
   Auxiliary variables of a query get indices above, and every projection
   keeps a prefix of the variables and eliminates the rest, the kept ones
   (x, then tau) ordered first.

   At a randomized quantifier the bounds and caps are also read as
   functions (partitions of the domain into pieces with rational values) to
   integrate them and split the cap into a budget; a piece that is
   algebraic but not rational, or an integrand not polynomial in the drawn
   variable, makes the procedure give up ([Unknown]) rather than
   approximate. *)

module P = Cad.Poly
module F = Cad.Formula
module Ran = Cad.Ran
module S = Cad.NraSat

exception Unknown of string

(* ---------- syntax ---------- *)

(* A draw: density [density], a polynomial in the variable the binder binds,
   on [lo, hi]. *)
type rnd = { lo : Q.t; hi : Q.t; density : P.t }

(* A clause body over a domain of [dom] variables; the body of a binder is
   over [dom + 1] variables, the bound one being variable [dom]. *)
type body =
  | BTop
  | BBot
  | BOr of body * body
  | BAnd of body * body
  | BIte of F.t * body * body
  | BExists of body
  | BRnd of rnd * body
  | BCall of int * P.t array

type system = { names : string array; arity : int array; bodies : body array }

(* ---------- polynomial and formula utilities ---------- *)

(* [subst sub p]: [p] with every variable [v] replaced by [sub v]
   (simultaneously). *)
let rec subst_poly (sub : int -> P.t) (p : P.t) =
  match p with
  | P.C _ -> p
  | P.P (v, cs) ->
      let x = sub v in
      let acc = ref P.zero in
      for i = Array.length cs - 1 downto 0 do
        acc := P.add (P.mul !acc x) (subst_poly sub cs.(i))
      done;
      !acc

let rec map_formula (g : P.t -> P.t) (f : F.t) =
  match f with
  | F.True | F.False -> f
  | F.Atom (p, rel) -> F.atom (g p) rel
  | F.And fs -> F.and_ (List.map (map_formula g) fs)
  | F.Or fs -> F.or_ (List.map (map_formula g) fs)
  | F.Not f -> F.not_ (map_formula g f)

let subst_formula sub = map_formula (subst_poly sub)

(* [rename m f]: variable [v] of [f] becomes [m v] *)
let rename m = subst_formula (fun v -> P.var (m v))
let v = P.var
let cmp a rel b = F.atom (P.sub a b) rel
let le a b = cmp a F.Le b
let lt a b = cmp a F.Lt b
let qc q = P.const q
let zero = P.zero
let one = P.one

(* ---------- profiling (a diagnostic, off by default) ---------- *)

(* With the environment variable STOCHASTIC_HORN_PROFILE set, [timed name f]
   adds the CPU time of [f ()] and one call to the counter [name]; the outer
   search prints the counters' growth per depth on stderr.  Timings are
   inclusive (a covering inside an interpolation counts for both). *)
let profiling = Sys.getenv_opt "STOCHASTIC_HORN_PROFILE" <> None
(* Per domain, like every piece of mutable state below: a solve that runs in
   a parallel domain must neither race on a table nor see another solve's
   settings, node numbering or memo. *)
let prof_table_key : (string, int * float) Hashtbl.t Domain.DLS.key =
  Domain.DLS.new_key (fun () -> Hashtbl.create 16)

let prof_table () = Domain.DLS.get prof_table_key

(* The counters [timed] has entered and not yet left, innermost first, with
   the CPU time each was entered at; read by the open-depth report below. *)
let prof_open_key : (string * float) list ref Domain.DLS.key =
  Domain.DLS.new_key (fun () -> ref [])

let prof_open () = Domain.DLS.get prof_open_key

let timed_log_min =
  Option.bind (Sys.getenv_opt "STOCHASTIC_HORN_TIMED_LOG") float_of_string_opt

let timed ?detail name f =
  if not profiling then f ()
  else
    let t0 = Sys.time () in
    let stack = prof_open () in
    let saved = !stack in
    let label =
      match detail with None -> name | Some d -> name ^ "[" ^ d () ^ "]"
    in
    stack := (label, t0) :: saved;
    let record () =
      stack := saved;
      let c, t =
        Option.value (Hashtbl.find_opt (prof_table ()) name) ~default:(0, 0.)
      in
      let dt = Sys.time () -. t0 in
      Hashtbl.replace (prof_table ()) name (c + 1, t +. dt);
      (* a diagnostic, off by default: with STOCHASTIC_HORN_TIMED_LOG set to a
         number of seconds, every timed call at least that long is printed
         with its label (CPU time of the process, so under a sliced portfolio
         it includes the other searches' turns) *)
      match timed_log_min with
      | Some m when dt >= m ->
          prerr_endline (Printf.sprintf "[stochastic-horn timed] %s\t%.3f" label dt)
      | _ -> ()
    in
    match f () with
    | r ->
        record ();
        r
    | exception e ->
        record ();
        raise e

(* ---------- CPU time slices of a portfolio ---------- *)

(* A sliced portfolio (see [portfolio]) runs each search as an effect fiber
   and hands the processor to the next search once the current one has used
   its slice of CPU time in this turn.  [tick] is the only place a search
   gives way: at the entry of [refine], before every satisfiability query
   ([sat_at]) and at the CAD library's pause points -- before every cell it
   builds, at each projection step and each factorisation of a cell (its
   [Cad.Stats.pause_hook], installed by the portfolio for its own duration).
   At these points a search holds no half-updated state another search can
   see: each search owns its trace and its frame cache, and the tables the
   searches share -- the bound memo keyed by node numbers unique within the
   domain, the memo of decided satisfiability queries, the weakest
   interpolant memo -- are filled by find-or-compute and hold only answers
   that stay true, so a search paused between the find and the store only
   computes an entry another search may also compute.  The settings a turn
   reads ([itp_leaves], the run report's search number) are set by the
   portfolio at the start of every turn.  Outside a sliced portfolio the
   key holds [None] and [tick] does nothing, so every other search runs
   exactly as before.  The profiling counters of [timed] (a diagnostic, off
   by default) are inclusive of the other searches' turns while a search is
   paused inside a timed region. *)
type _ Effect.t += Yield : unit Effect.t

(* [Some (t0, slice)] while a search of a sliced portfolio runs: the
   process CPU time ([Sys.time]) at the start of its turn and the length of
   a turn in CPU seconds *)
let slice_key : (float * float) option ref Domain.DLS.key =
  Domain.DLS.new_key (fun () -> ref None)

(* With the environment variable STOCHASTIC_HORN_SLICE_TRACE set, a sliced
   portfolio prints each turn's search and CPU time on stderr (a diagnostic,
   off by default): a turn far longer than the slice shows a stretch of a
   search with no [tick] in it. *)
let slice_trace = Sys.getenv_opt "STOCHASTIC_HORN_SLICE_TRACE" <> None

let tick () =
  match !(Domain.DLS.get slice_key) with
  | Some (t0, slice) when Sys.time () -. t0 >= slice -> Effect.perform Yield
  | _ -> ()

(* [sat_at site ~nvars phi]: [S.sat ~nvars phi], counted both under "sat"
   and under "sat_<site>", so that the profile says which step of the
   search asked.  With the environment variable STOCHASTIC_HORN_SAT_DUMP set
   to a directory, every query is also written there as SMT-LIB
   (q<number>_<site>.smt2, before the call, so a query that does not return
   is kept) and its CPU time and answer appended to times.tsv after it -- a
   diagnostic, off by default. *)
(* Tables keyed by a formula and a variable count, by structural equality of
   the formula, with a hash that reads deep into it (the default hash reads
   ten meaningful nodes, which collides on every large formula). *)
module FormulaTbl = Hashtbl.Make (struct
  type t = F.t * int

  let equal = Stdlib.( = )
  let hash = Hashtbl.hash_param 200 400
end)

(* The memo of decided satisfiability queries, per domain (a Z3 context and
   its answers belong to one domain).  Exact: [S.sat] answers [Unsat] only
   when the formula has no real solution, and [Sat m] only after [m] has
   been checked to satisfy the formula exactly, so either answer stays true
   of the same formula (and variable count) for the rest of the run, and
   returning it again is an answer [S.sat] itself could give.  An
   undecided query ([Unknown]) is not kept: it is asked again.  The search
   asks the same query many times -- a budget's violation check repeated
   after a refinement elsewhere left the bound it reads unchanged, a piece
   of a partition tested again by the next minimum -- and on a two-step gap
   problem about a tenth of the satisfiability time at depth 5 went to such
   repeats; a large repeated violation check costs seconds each time.
   Repeats also get the model the first call got, which makes the search
   less dependent on Z3's choice between equally valid models.  The table is
   emptied when it holds [sat_memo_limit] entries, which bounds its memory
   (formulas of the deep depths are 100-250 kB each as text). *)
let sat_memo_key : S.result FormulaTbl.t Domain.DLS.key =
  Domain.DLS.new_key (fun () -> FormulaTbl.create 1024)

let sat_memo_limit = 20_000

let sat_memo_enabled =
  (* global-ok: read once from the environment; STOCHASTIC_HORN_SAT_MEMO=0
     turns the memo off for a comparison *)
  Sys.getenv_opt "STOCHASTIC_HORN_SAT_MEMO" <> Some "0"

let sat_dump_dir = Sys.getenv_opt "STOCHASTIC_HORN_SAT_DUMP"
let sat_dump_count = (* global-ok: one counter per process, so that the dump files of parallel domains never share a name *) Atomic.make 0

(* With the environment variable STOCHASTIC_HORN_SAT_DIGEST set, every query
   asked of the solver (not a memo hit) prints a line with its number, site,
   variable count, the MD5 of the formula's text and the answer, with the MD5
   of the model's text for [Sat] (a diagnostic, off by default): two runs'
   lines differ first either at a query whose formula differs (the search
   diverged before it) or at one whose model differs (the solver did). *)
let sat_digest = Sys.getenv_opt "STOCHASTIC_HORN_SAT_DIGEST" <> None
let sat_digest_count = (* global-ok: one counter per process, a diagnostic *) Atomic.make 0

(* The exact satisfiability queries this domain has put to the solver (memo
   hits excluded), for [work]. *)
let sat_queries_key : int ref Domain.DLS.key =
  Domain.DLS.new_key (fun () -> ref 0)

(* [work ()]: a deterministic count of the work done in the calling domain
   so far -- the cells the CAD library built (of full decompositions and
   single cells) plus the satisfiability queries asked -- never the clock,
   so a run's path does not depend on the machine's load through it.  It
   only grows; [stats_reset] restarts the cell counts. *)
let work () =
  let c = Cad.Stats.get () in
  c.decomp_cells + c.single_cells + !(Domain.DLS.get sat_queries_key)

let sat_at ?rlimit site ~nvars phi =
  (* the caller's abandonment hook, as at every cell construction, then the
     sliced portfolio's pause point *)
  Cad.Stats.check ();
  tick ();
  let call () =
    incr (Domain.DLS.get sat_queries_key);
    timed "sat" (fun () ->
        let smt0 = Atomic.get S.smt_answered in
        match S.sat ?rlimit ~nvars phi with
        | r ->
            (* the firing count of the SMT-core attempt (statistics: another
               domain's answer in between can only miscount it) *)
            if Atomic.get S.smt_answered > smt0 then
              timed ("sat_smt_answered_" ^ site) ignore;
            r
        | exception (S.Unknown _ as e) when Option.is_some rlimit ->
            (* the firing count of a resource budget *)
            timed ("sat_budget_unknown_" ^ site) ignore;
            raise e)
  in
  let dumped () =
    match sat_dump_dir with
    | None -> call ()
    | Some dir ->
        let k = Atomic.fetch_and_add sat_dump_count 1 in
        let name = Printf.sprintf "q%05d_%s.smt2" k site in
        Out_channel.with_open_text (Filename.concat dir name) (fun oc ->
            output_string oc
              (String.concat "\n"
                 [
                   "(set-logic QF_NRA)";
                   CadSmtLib.declarations nvars;
                   "(assert " ^ CadSmtLib.formula phi ^ ")";
                   "(check-sat)";
                   "";
                 ]));
        let t0 = Sys.time () in
        let log answer =
          Out_channel.with_open_gen
            [ Open_append; Open_creat; Open_text ]
            0o644
            (Filename.concat dir "times.tsv")
            (fun oc ->
              Printf.fprintf oc "%s\t%.3f\t%s\n" name (Sys.time () -. t0)
                answer)
        in
        (match call () with
        | S.Unsat as r ->
            log "unsat";
            r
        | S.Sat _ as r ->
            log "sat";
            r
        | exception e ->
            log "unknown";
            raise e)
  in
  let asked () =
    if not profiling then dumped ()
    else
      timed ("sat_" ^ site)
        ~detail:(fun () ->
          Printf.sprintf "%d vars, %d chars" nvars
            (String.length (F.to_string phi)))
        dumped
  in
  let asked () =
    match sat_digest with
    | false -> asked ()
    | true ->
        let k = Atomic.fetch_and_add sat_digest_count 1 in
        let q = Digest.to_hex (Digest.string (F.to_string phi)) in
        let a =
          match asked () with
          | S.Unsat as r -> (r, "unsat")
          | S.Sat m as r ->
              ( r,
                "sat "
                ^ Digest.to_hex
                    (Digest.string
                       (String.concat ","
                          (Array.to_list (Array.map Ran.to_string m)))) )
          | exception e ->
              prerr_endline
                (Printf.sprintf "[stochastic-horn sat-digest] %d %s %d %s exn" k
                   site nvars q);
              raise e
        in
        prerr_endline
          (Printf.sprintf "[stochastic-horn sat-digest] %d %s %d %s %s" k site
             nvars q (snd a));
        fst a
  in
  if not sat_memo_enabled then asked ()
  else
    let memo = Domain.DLS.get sat_memo_key in
    match FormulaTbl.find_opt memo (phi, nvars) with
    | Some r ->
        timed ("sat_memo_" ^ site) ignore;
        r
    | None ->
        let r = asked () in
        if FormulaTbl.length memo >= sat_memo_limit then FormulaTbl.reset memo;
        FormulaTbl.replace memo (phi, nvars) r;
        r

let prof_snapshot () = Hashtbl.fold (fun k v acc -> (k, v) :: acc) (prof_table ()) []

let prof_delta before =
  List.sort compare
    (List.filter_map
       (fun (k, (c, t)) ->
         let c0, t0 =
           Option.value (List.assoc_opt k before) ~default:(0, 0.)
         in
         if c = c0 then None
         else Some (Printf.sprintf "%s %d/%.2fs" k (c - c0) (t -. t0)))
       (prof_snapshot ()))

(* The open depth's report.  The per-depth lines are printed when a depth
   completes, so a run stopped inside a depth would say nothing about where
   that depth's time went.  While a depth is open ([prof_depth_open] holds
   its number, the counters at its start and its start time), a line with
   the counters' growth so far and the calls still in progress (outermost
   first, with the CPU time spent in each so far) is printed at most once per
   [prof_interval] seconds of CPU, checked at the end of every major
   collection -- which needs no signal and so cannot interrupt the solver's
   own timer -- and once more when the process exits, or, with the phase-time
   account on (COAR_PHASE_TIME), when a termination signal stops it (a run
   cut by the cap runs no [at_exit], and a long call inside one collection
   cycle prints nothing in between).  A call in progress is
   not yet in the counters (they are added on return), which is why the
   stack is printed beside them. *)
let prof_depth_open_key :
    (int * (string * (int * float)) list * float) option ref Domain.DLS.key =
  Domain.DLS.new_key (fun () -> ref None)

let prof_depth_open () = Domain.DLS.get prof_depth_open_key

let prof_interval =
  match Sys.getenv_opt "STOCHASTIC_HORN_PROFILE" with
  | Some s -> (
      match float_of_string_opt s with Some f when f > 0. -> f | _ -> 10.)
  | None -> 10.

(* STOCHASTIC_HORN_HEAP_CENSUS (with STOCHASTIC_HORN_PROFILE): every
   periodic profile report is followed by one line giving the words
   reachable from each of the search's long-lived tables, the major heap
   and the process's resident set (a diagnostic, off by default; it reads
   the tables and changes nothing).  Set below, once the tables exist. *)
let heap_census_on = Sys.getenv_opt "STOCHASTIC_HORN_HEAP_CENSUS" <> None
let heap_census_hook : (unit -> unit) ref = (* global-ok: set once at module initialisation *) ref ignore

let prof_open_report () =
  if heap_census_on then !heap_census_hook ();
  match !(prof_depth_open ()) with
  | None -> ()
  | Some (depth, before, t0) ->
      let now = Sys.time () in
      prerr_endline
        (Printf.sprintf
           "[stochastic-horn profile] depth %d open after %.1fs: %s; in \
            progress: %s"
           depth (now -. t0)
           (String.concat ", " (prof_delta before))
           (String.concat " > "
              (List.rev_map
                 (fun (n, t) -> Printf.sprintf "%s %.2fs" n (now -. t))
                 !(prof_open ()))))

let prof_last_report_key = Domain.DLS.new_key (fun () -> ref 0.)

let prof_open_depth depth =
  if profiling then begin
    prof_depth_open () := Some (depth, prof_snapshot (), Sys.time ());
    (prof_last_report_key |> Domain.DLS.get) := Sys.time ()
  end

let prof_close_depth () = if profiling then prof_depth_open () := None

let () =
  if profiling then begin
    ignore
      (Gc.create_alarm (fun () ->
           let last = Domain.DLS.get prof_last_report_key in
           if
             Option.is_some !(prof_depth_open ())
             && Sys.time () -. !last >= prof_interval
           then begin
             last := Sys.time ();
             prof_open_report ()
           end));
    at_exit prof_open_report;
    Common.PhaseTime.at_report prof_open_report
  end

(* ---------- traces ---------- *)

(* A rational function of the domain, num / den, and a function held as a
   partition of the domain into pieces with rational values (see the section
   on randomized quantifiers). *)
type rat = { num : P.t; den : P.t }
type pw = (F.t * rat) list

(* A trace node.  [ub] is its upper bound; [ver] counts the changes of
   [ub] (every change lowers the bound), so a result computed from [ub]
   can be kept while [ver] is unchanged.  At a randomized quantifier,
   [rnd_upper] caches the child's bound read as a partition and its integral,
   valid while the child's [ver] equals the stored one ([rnd_budget_upper]
   the same for the child's own bound when the cached reading is the
   composed one, see [refine_rnd]'s budgets), and [rnd_wit] keeps
   the witnesses the child returned across calls (their disjunction, its
   reading as a partition, and its integral): each witness's reading is a
   lower bound of the child's true value, which depends on the trace and not
   on the bounds, so it stays a lower bound however the bounds change.
   [wits] counts, for the run report only, the witnesses this node has
   taken in: at a randomized quantifier the child witnesses added to
   [rnd_wit], at a conjunction or a predicate application the violations
   its refinement loop has handled; nothing reads it back.
   [region], a formula over the domain's variables, contains every point
   at which the node's value can matter to the root of its clause body: the
   conjunction of the conditions of the enclosing conditionals (the branch
   taken) and of the supports of the enclosing randomized quantifiers (an
   expectation integrates its child only over the draw's support).  Outside
   it no cap of the node's is below 1 and no ancestor reads its bound, so a
   bound there may be anything at least the true value; [refine_rnd] may
   read a child's bound as 1 outside the child's region (see there).  The
   root of a body, and so every callee, has region true.
   [pts] holds the last few points (x, tau) at which the node's bound was
   found to violate a cap (exact model values over dom + 1 coordinates); they
   are only tried as witnesses that one bound formula is not included in
   another (see [strengthen]), never trusted beyond their exact evaluation. *)
type node = {
  id : int;
  dom : int;
  kind : kind;
  region : F.t;
  mutable ub : F.t list;
  mutable ver : int;
  mutable rnd_upper : (int * pw * pw) option;
  mutable rnd_budget_upper : (int * pw * pw) option;
  mutable rnd_wit : (F.t * pw * pw) option;
  mutable wits : int;
  mutable pts : Ran.t array list;
}

and kind =
  | Top
  | Bot
  | Or of node * node
  | And of node * node
  | Ite of F.t * node * node
  | Exists of node
  | Rnd of rnd * node
  | Call of int * P.t array * node

(* node numbers, unique within a domain; [bound_memo] is keyed by them and is
   per domain too *)
let counter_key = Domain.DLS.new_key (fun () -> ref 0)
let counter () = Domain.DLS.get counter_key

let mk ?(region = F.True) dom kind =
  incr (counter ());
  let ub = match kind with Bot -> [ cmp (v dom) F.Eq zero ] | _ -> [] in
  {
    id = !(counter ());
    dom;
    kind;
    region;
    ub;
    ver = 0;
    rnd_upper = None;
    rnd_budget_upper = None;
    rnd_wit = None;
    wits = 0;
    pts = [];
  }

(* ---------- run statistics (a report, never read by the search) ---------- *)

(* Counters for the report [solve_qfl ~stats:true] prints on stderr at its
   answer: per run of the search (the answering run and each confirmation)
   and per search of a portfolio, the calls of [refine] and the child
   refinements they asked per node kind, the witnesses taken in per node kind
   (total, the largest number at one node, the nodes with any), the deepest
   depth stepped, and why a search stopped.  Counting only adds to these
   tables: no counter is read by the search, so no answer and no question the
   search asks depends on them.  Per domain, like the search's own state. *)
let stats_key : (int * int * string, int) Hashtbl.t Domain.DLS.key =
  Domain.DLS.new_key (fun () -> Hashtbl.create 64)

(* the run (1, 2, ...) and the search within it (1 outside a portfolio)
   now stepping; 0 before the first run *)
let stats_run_key = Domain.DLS.new_key (fun () -> ref 0)
let stats_search_key = Domain.DLS.new_key (fun () -> ref 1)

(* per (run, search): the search's interpolant leaves, for the report *)
let stats_names_key : (int * int, string) Hashtbl.t Domain.DLS.key =
  Domain.DLS.new_key (fun () -> Hashtbl.create 8)

let stats_where () =
  (!(Domain.DLS.get stats_run_key), !(Domain.DLS.get stats_search_key))

let count ?(by = 1) name =
  let t = Domain.DLS.get stats_key in
  let r, s = stats_where () in
  let k = (r, s, name) in
  Hashtbl.replace t k (by + Option.value (Hashtbl.find_opt t k) ~default:0)

let count_max name x =
  let t = Domain.DLS.get stats_key in
  let r, s = stats_where () in
  let k = (r, s, name) in
  match Hashtbl.find_opt t k with
  | Some y when y >= x -> ()
  | _ -> Hashtbl.replace t k x

let kind_name = function
  | Top -> "Top"
  | Bot -> "Bot"
  | Or _ -> "Or"
  | And _ -> "And"
  | Ite _ -> "Ite"
  | Exists _ -> "Exists"
  | Rnd _ -> "Rnd"
  | Call _ -> "Call"

(* one more witness taken in at [nd] *)
let count_wit (nd : node) =
  let k = kind_name nd.kind in
  nd.wits <- nd.wits + 1;
  count ("wit_" ^ k);
  if nd.wits = 1 then count ("witnodes_" ^ k);
  count_max ("witmax_" ^ k) nd.wits

(* the class of a reason a search could not decide, for the stop counters:
   an integrand leaving the polynomial functions of the drawn variable, a
   boundary at an algebraic root of degree > 1, the depth bound, or any
   other *)
let stop_class reason =
  let has sub =
    let n = String.length sub and m = String.length reason in
    let rec at i = i + n <= m && (String.sub reason i n = sub || at (i + 1)) in
    at 0
  in
  if has "closure assumption" then "closure"
  else if has "algebraic pieces" then "algebraic"
  else if has "depth bound" then "depth"
  else "other"

(* ---------- the query primitives ---------- *)

(* [point_pins phi]: the substitution fixing every variable that an equality
   atom a x_i + b = 0 (a, b rational, a <> 0) among [phi]'s top-level
   conjuncts (nested conjunctions flattened) pins to the rational -b/a; the
   [None] when there is none.  On the set [phi] denotes, a polynomial and
   its image under the substitution agree. *)
let point_pins (phi : F.t) =
  let rec go acc = function
    | F.And fs -> List.fold_left go acc fs
    | F.Atom (p, F.Eq) -> (
        match P.vars p with
        | [ i ] when P.degree i p = 1 && not (List.mem_assoc i acc) -> (
            match P.coeffs_in i p with
            | [| P.C b; P.C a |] -> (i, Q.div (Q.neg b) a) :: acc
            | _ -> acc)
        | _ -> acc)
    | _ -> acc
  in
  match go [] phi with
  | [] -> None
  | pins ->
      Some
        (subst_poly (fun w ->
             match List.assoc_opt w pins with Some c -> qc c | None -> v w))

(* [univariate_sat phi]: whether [phi], whose polynomials all lie in one
   variable (or none), has a real solution; [None] when [phi] mentions two
   variables or more.  Exact: the roots of [phi]'s polynomials in that
   variable cut the line into the roots themselves and the open intervals
   between and beyond them, on each of which every polynomial has one sign,
   so [phi] has one truth value per element and holds somewhere iff it holds
   at a point of some element; the points tried are every root and a
   rational inside every interval, and [phi] is evaluated there exactly. *)
let univariate_sat (phi : F.t) =
  let polys = F.polys phi in
  match List.sort_uniq Int.compare (List.concat_map P.vars polys) with
  | [] -> Some (F.eval_at [||] phi)
  | [ x ] ->
      let roots =
        List.sort_uniq Ran.compare (List.concat_map Ran.roots polys)
      in
      let rec samples = function
        | a :: (b :: _ as rest) -> a :: Ran.of_q (Ran.between a b) :: samples rest
        | [ a ] -> [ a; Ran.of_q (Ran.above a) ]
        | [] -> []
      in
      let points =
        match roots with
        | [] -> [ Ran.of_q Q.zero ]
        | r :: _ -> Ran.of_q (Ran.below r) :: samples roots
      in
      let pt = Array.make (x + 1) (Ran.of_q Q.zero) in
      Some
        (List.exists
           (fun a ->
             pt.(x) <- a;
             F.eval_at pt phi)
           points)
  | _ -> None

(* whether [phi] (over at most [nvars] variables) is satisfiable; an
   undecided query keeps the piece, which is safe (a piece is only dropped
   to save work).  Only the yes/no answer is used, so it is decided by any
   exact means: first every variable that a top-level equality pins to a
   rational is substituted (on the set [phi] denotes the variable has that
   value, and the equality itself becomes true, so the substituted formula
   is satisfiable iff [phi] is); then a formula left in one variable is
   decided by its roots ([univariate_sat]) and any other by Z3.  Why: the
   budget split tests the emptiness of every product of pieces, on a
   two-step gap problem about 1,000 tests per unfolding depth, most of them
   on a piece pinned to the query's point and so univariate in the drawn
   variable, and each Z3 query cost 10-20 ms of strategy setup where the
   roots of a few polynomials take well under a millisecond. *)
(* [exists_linear], defined with the interpolants below; a forward reference
   so that [satisfiable] can eliminate a variable that occurs linearly *)
let exists_linear_ref : (var:int -> F.t -> F.t option) ref =
  (* global-ok: set once at module initialisation, never changed *)
  ref (fun ~var:_ _ -> None)

(* [factor_common phi]: for a disjunction whose disjuncts are conjunctions,
   the conjuncts present in every disjunct (structurally equal) taken out
   once: (C /\ A_1) \/ ... \/ (C /\ A_m) = C /\ (A_1 \/ ... \/ A_m), the same
   set; any other formula unchanged.  Why: [exists_linear] keeps the
   conditions on the other variables as one opaque conjunct of every cube,
   so the elimination of one variable from a product of pieces repeated a
   block of about 75 atoms in each of 40-46 cubes (3,500 atom occurrences of
   59 distinct atoms, 270 kB as SMT-LIB), and the satisfiability query on it
   took seconds; factored it is 20 kB. *)
let factor_common (phi : F.t) =
  match phi with
  | F.Or (d0 :: (_ :: _ as rest)) ->
      let conj = function F.And l -> l | f -> [ f ] in
      let others = List.map conj rest in
      let common =
        List.filter (fun c -> List.for_all (List.exists (F.equal c)) others) (conj d0)
      in
      if common = [] then phi
      else
        let residual d =
          F.and_ (List.filter (fun c -> not (List.exists (F.equal c) common)) (conj d))
        in
        F.and_ (common @ [ F.or_ (List.map residual (d0 :: rest)) ])
  | _ -> phi

let rec satisfiable ?rlimit ~site ~nvars phi =
  let phi =
    match point_pins phi with
    | None -> phi
    | Some sub -> (
        match map_formula sub phi with
        | F.True -> F.True
        | F.False -> F.False
        | phi' -> phi')
  in
  match phi with
  | F.True -> true
  | F.False -> false
  | _ -> (
      nvars = 0
      ||
      match univariate_sat phi with
      | Some b ->
          timed ("sat_univariate_" ^ site) ignore;
          b
      | None -> (
          (* A formula in two or three variables in which the highest one
             occurs with degree at most 1 is satisfiable iff its exact
             elimination of that variable is ([exists_linear], Fourier-Motzkin
             with sign cases on parametric coefficients): on a two-step gap
             problem about 1,300 emptiness tests per depth were products of
             pieces over (x, z), linear in z, at 10-20 ms of Z3 each. *)
          let vs = List.sort_uniq Int.compare (List.concat_map P.vars (F.polys phi)) in
          let elim =
            match List.rev vs with
            | top :: _ when List.length vs <= 3 -> (
                match timed ("elim_" ^ site) (fun () -> !exists_linear_ref ~var:top phi) with
                | None ->
                    (* a probe counter: where the elimination declines *)
                    timed ("elim_none_sat_" ^ site) ignore;
                    None
                | r -> r)
            | _ -> None
          in
          match elim with
          | Some f ->
              timed ("sat_eliminated_" ^ site) ignore;
              satisfiable ?rlimit ~site ~nvars (factor_common f)
          | None -> (
              match sat_at ?rlimit site ~nvars phi with
              | S.Unsat -> false
              | S.Sat _ -> true
              | exception S.Unknown _ -> true)))


(* Bound formulas known to be downward closed in their value variable on
   [0, 1]: chi over a domain of [n] variables (value variable [n]) such that
   chi(x, t) /\ 0 <= tau <= t <= 1 implies chi(x, tau).  For such a formula
   the hypograph conjunct "exists t. chi(x, t) /\ tau <= t <= 1" (with
   0 <= tau <= 1) is equivalent to chi(x, tau) itself: from left to right by
   the closure, from right to left with t = tau.  So [hyp] writes chi(x, tau)
   and needs no auxiliary variable for it.  Why: every formula of a bound
   cost one auxiliary variable in every query over the bound, and on a
   two-step gap problem the violation checks at depth 5 had 12-13 variables,
   most of them such auxiliaries, and took seconds each in nlsat, whose cost
   grows steeply with the number of variables.  Per domain, keyed by the
   formula and the domain size; [true] is recorded by construction for the
   weakest interpolant ([mark_down_closed]) and otherwise decided once by an
   exact unsatisfiability check; an undecided check records [false], which
   keeps the auxiliary (always correct). *)
let down_closed_key : bool FormulaTbl.t Domain.DLS.key =
  Domain.DLS.new_key (fun () -> FormulaTbl.create 256)

let mark_down_closed chi ~n =
  FormulaTbl.replace (Domain.DLS.get down_closed_key) (chi, n) true

(* The resource limit of the down-closure check (see [down_closed]):
   Z3's rlimit, about 2.5 s of the Z3 5.1.0 command line on the query that
   motivated it; STOCHASTIC_HORN_DOWN_CLOSED_RLIMIT sets it (0: no limit). *)
let down_closed_rlimit_key =
  Domain.DLS.new_key (fun () ->
      ref
        (Option.value ~default:5_000_000
           (Option.bind
              (Sys.getenv_opt "STOCHASTIC_HORN_DOWN_CLOSED_RLIMIT")
              int_of_string_opt)))

let down_closed_rlimit () =
  match !(Domain.DLS.get down_closed_rlimit_key) with 0 -> None | r -> Some r

let down_closed chi ~n =
  let tbl = Domain.DLS.get down_closed_key in
  match FormulaTbl.find_opt tbl (chi, n) with
  | Some b -> b
  | None ->
      let t = n + 1 in
      let chi_t = rename (fun w -> if w = n then t else w) chi in
      let q =
        F.and_
          [
            chi_t;
            le zero (v n);
            le (v n) (v t);
            le (v t) one;
            F.not_ chi;
          ]
      in
      (* an optional check: an undecided answer keeps the auxiliary, which
         is always correct, so the query gets a resource budget instead of
         running to its end -- one such check over 5 variables (260 kB) did
         not end in 200 s, and inside a sliced portfolio a query cannot give
         way, so it held every search for the rest of the run *)
      let b =
        not
          (satisfiable ?rlimit:(down_closed_rlimit ()) ~site:"down_closed"
             ~nvars:(n + 2) q)
      in
      FormulaTbl.replace tbl (chi, n) b;
      b


(* [hyp u ~xs ~tau ~fresh ~strict]: the (strict) hypograph formula of the
   bound [u] whose formulas are over a domain of [Array.length xs]
   variables plus tau: the argument variable [j] is replaced by [xs.(j)],
   tau by variable [tau], and the [k]-th formula's own value variable by the
   fresh variable [fresh + k].  Returns the formula and the next unused
   index.  Non-strict: 0 <= tau <= 1 /\ AND_k (chi_k(xs, t_k) /\ tau <= t_k <= 1),
   whose upper reading in tau is the minimum of the formulas' upper
   readings.  Strict: tau strictly below every t_k, and for the empty set
   0 < tau < 1 (the paper's 0 < tau <= 1 admits tau = 1 = U(x) there, so a
   comparison that holds would be refused). *)
let hyp (u : F.t list) ~(xs : P.t array) ~tau ~fresh ~strict =
  let n = Array.length xs in
  let sub k w =
    if w < n then xs.(w) else if w = n then v (fresh + k) else v w
  in
  let parts =
    List.mapi
      (fun k chi ->
        if (not strict) && down_closed chi ~n then
          subst_formula
            (fun w -> if w < n then xs.(w) else if w = n then v tau else v w)
            chi
        else
        let tk = v (fresh + k) in
        F.and_
          [
            subst_formula (sub k) chi;
            (if strict then lt (v tau) tk else le (v tau) tk);
            le tk one;
          ])
      u
  in
  let base =
    if strict then
      F.and_
        [ lt zero (v tau); (if u = [] then lt (v tau) one else le (v tau) one) ]
    else F.and_ [ le zero (v tau); le (v tau) one ]
  in
  (F.and_ (base :: parts), fresh + List.length u)

let ident n = Array.init n (fun j -> v j)

(* [find_violation a ~na q ~n]: a model of a /\ Q(x, tau') /\ 0 <= tau' < tau <= 1,
   [a] over 0 .. na-1 (x = 0 .. n-1, tau = n, auxiliaries above), [q] over
   0 .. n; tau' gets index [na].  [None] when the comparison
   (upper reading of a) <= (lower reading of q) holds. *)
(* A cap that is a disjunction of many pieces (the budget [split] writes is
   one disjunct per product of pieces, 200-300 on a two-step gap problem at
   depth 5) is asked one disjunct at a time: a /\ (d_1 \/ ... \/ d_k) /\ R is
   satisfiable iff some a /\ d_i /\ R is, and a model of the latter is a
   model of the former, so the answer is the same set of facts.  The first
   satisfiable disjunct in the cap's order gives the model; an undecided
   disjunct does not stop the others, and "no violation" is answered only
   when every disjunct is decided unsatisfiable.  Why: replayed in the Z3
   command line, one such unsatisfiable check of 49 kB took 53 s (and 8-33 s
   under shuffled variable orders), while its 204 disjuncts took 24 s
   together (median 0.09 s, largest 3 s); and a disjunct query repeats
   exactly across budget attempts that change only some pieces, so the memo
   of [sat_at] answers it again. *)
let violation_split_from =
  (* global-ok: read once; STOCHASTIC_HORN_VIOLATION_SPLIT overrides the
     threshold for an experiment *)
  match Option.bind (Sys.getenv_opt "STOCHASTIC_HORN_VIOLATION_SPLIT") int_of_string_opt with
  | Some k -> k
  | None -> 16

let find_violation a ~na q ~n =
  let q' = rename (fun w -> if w = n then na else w) q in
  let rest = [ le zero (v na); lt (v na) (v n); le (v n) one ] in
  match q' with
  | F.Or ds when List.length ds >= violation_split_from ->
      let rec go undecided = function
        | [] -> (
            match undecided with None -> None | Some r -> raise (Unknown r))
        | d :: ds -> (
            match
              sat_at "violation_part" ~nvars:(na + 1) (F.and_ ((a :: d :: rest)))
            with
            | S.Unsat -> go undecided ds
            | S.Sat m -> Some m
            | exception S.Unknown r -> go (Some r) ds)
      in
      timed "violation_split" (fun () -> go None ds)
  | _ -> (
      let phi = F.and_ (a :: q' :: rest) in
      match sat_at "violation" ~nvars:(na + 1) phi with
      | S.Unsat -> None
      | S.Sat m -> Some m
      | exception S.Unknown r -> raise (Unknown r))

let leq_bound u q ~n =
  let a, na = hyp u ~xs:(ident n) ~tau:n ~fresh:(n + 1) ~strict:false in
  find_violation a ~na q ~n = None

(* Interpolation leaves.  [itp a ~na q ~n] requires a /\ Q(x, tau') /\
   0 <= tau' < tau <= 1 unsatisfiable and returns chi(x, tau) with
   a => chi and chi /\ Q(x, tau') /\ 0 <= tau' < tau <= 1 unsatisfiable, so
   that (upper reading of a) <= (upper reading of chi) <= (lower reading of q).
   [Strongest]: chi = exists auxiliaries. a, as the covering of single-cell
   projections.  [Weakest]: chi = 0 <= tau <= 1 /\ not (exists tau'.
   Q(x, tau') /\ 0 <= tau' < tau <= 1), by the same covering.
   [Strongest_dropped]: the strongest with literals dropped ([drop_literals]).
   [Cvc5]: cvc5's Craig interpolant ([get-interpolant], a syntax-guided search
   that prefers small formulas); [Yices]: Craig interpolation by iterated model
   interpolants of Yices 2 (Jovanovic and Dutertre, CAV 2021); [Mathsat]:
   MathSAT 5's proof-based Craig interpolant over interpolation groups, which
   MathSAT builds for linear arithmetic only (on a nonlinear pair it prints an
   error and the leaf passes).  The external solvers run as separate
   programs; an answer is used only after both halves of the contract are
   checked exactly here, and a leaf that cannot answer (no binary, a timeout,
   an unreadable or unchecked answer, an irrational model value Yices cannot
   be given, a nonlinear pair MathSAT refuses) passes to the next leaf; the
   run report counts, per external leaf, its calls, its answers and its
   passes by reason ([counted_leaf]). *)
type itp_leaf =
  | Strongest
  | Weakest
  | Yices
  | Strongest_dropped
  | Cvc5
  | Farkas
  | Mathsat

(* Which single-cell construction answers every projection and covering.
   Both meet the same contract -- the model satisfies the result, the result
   implies the existential, finitely many results per formula, a function of
   (formula, model) -- so the procedure's answers do not depend on the
   choice.  [Lazard]: the levelwise cell on Lazard's projection
   ([Cad.LazardCell]), which relates each polynomial only to the cell's
   bounding polynomials and so gives coarser cells and fewer covering
   rounds.  [Full_cad]: the cell of the full decomposition adapted to the
   implicant ([Cad.SingleCell]). *)
type cell_impl = Lazard | Full_cad

let cell_impl_key = Domain.DLS.new_key (fun () -> ref Lazard)
let cell_impl () = Domain.DLS.get cell_impl_key

(* Whether a covering of a formula whose polynomials are all linear goes
   through [Cad.LinearCell] (models from Z3, projection by linear
   elimination) instead of the single-cell construction, whose covering
   builds a full decomposition of the uncovered part every round.  Both
   coverings return a formula equivalent to the same existential, so the
   choice changes no bound's meaning, only the formula that denotes it and the
   time; set from the MuCyc field [stochastic_horn_linear].  Measured on
   2026-11-08 it does not pay: the two coverings return the same number of
   disjuncts (the exact bound has that many pieces), and one solver call per
   disjunct costs more than a decomposition that yields many cells per
   round, so it is off by default. *)
let linear_fastpath_key = Domain.DLS.new_key (fun () -> ref false)
let linear_fastpath () = Domain.DLS.get linear_fastpath_key

(* Whether a covering whose first two variables are both kept first lets
   [Cad.Decomp.pair_coords] choose a change of those two coordinates by two
   linear forms, covers the transformed formula and maps the result back; set
   from the MuCyc field [stochastic_horn_cover_coords_pairs].  Exact: with
   x = D z and z = U x (D and U each other's inverse, both fixing every
   variable from x2 on), phi'(z) = phi(D z) has the covering chi' over the
   kept variables with chi'(z) <=> exists aux. phi(D z), so chi(x) = chi'(U x)
   <=> exists aux. phi(D (U x)) = exists aux. phi(x): the change mixes only
   kept variables, so it commutes with the projection.  Why: the formulas
   covered by the strongest interpolant are hypographs of bounds read by
   cells of a union of parallelograms, two families of parallel lines; every
   covering round decomposes the whole uncovered part, and in the given
   coordinates every pair of lines of different families adds a level-0 root
   of its own. *)
let cover_coords_pairs_key = Domain.DLS.new_key (fun () -> ref false)
let cover_coords_pairs () = Domain.DLS.get cover_coords_pairs_key

(* whether that choice skips costing the given coordinates (the MuCyc field
   [stochastic_horn_cover_coords_pairs_skip_base]): on a covered hypograph of
   36 polynomials the estimate in the given coordinates, a projection basis
   of products of lines of the two families, took 244 s of a run *)
let cover_coords_pairs_skip_base_key = Domain.DLS.new_key (fun () -> ref false)
let cover_coords_pairs_skip_base () = Domain.DLS.get cover_coords_pairs_skip_base_key

(* Whether the Lazard covering takes its uncovered models from Z3
   ([Cad.NraSat.sat], every model re-checked exactly there) instead of the
   sample points of a full decomposition of the uncovered part built every
   round; set from the MuCyc field [stochastic_horn_cover_by_models].  The
   same contract: each round adds the Lazard cell projection of the implicant
   at a model outside the earlier disjuncts, which holds at that model and
   implies the existential, and the projections of one formula are finitely
   many, so the loop ends with a disjunction equivalent to the existential.
   Why: on the strongest interpolant's covered hypographs the decomposition
   of the uncovered part is adapted to every pairwise difference of the
   bound's affine pieces, 553 level-0 members and about a million cells per
   round on a 158 kB formula of 43 polynomials, while the covering needs only
   one model per disjunct.  When Z3 answers unknown the covering starts again
   by decompositions. *)
let cover_by_models_key = Domain.DLS.new_key (fun () -> ref false)
let cover_by_models () = Domain.DLS.get cover_by_models_key

(* Whether the covering by models asks its rounds of one incremental Z3
   session ([Cad.NraSat.incr_create]): phi asserted once and the negation of
   each new disjunct added, instead of phi /\ not (psi_1 \/ ... \/ psi_k) sent
   afresh every round.  Round k's query is the same conjunction either way
   (not of a disjunction is the conjunction of the nots), and the session
   meets [Cad.NraSat.sat]'s contract on it (a check it cannot answer goes to
   [sat] on the whole conjunction), so the covering's contract is unchanged.
   Set from the MuCyc field [stochastic_horn_cover_incremental]. *)
let cover_incremental_key = Domain.DLS.new_key (fun () -> ref false)
let cover_incremental () = Domain.DLS.get cover_incremental_key

let lazard_cover_by_models ~nvars ~nkeep phi =
  let disjuncts = (* global-ok: local to one call *) ref [] in
  let current () = F.or_ (List.rev !disjuncts) in
  let session =
    if !(cover_incremental ()) then Some (Cad.NraSat.incr_create ~nvars phi)
    else None
  in
  let rec round k =
    if k > 100_000 then failwith "lazard_cover_by_models: no fixpoint";
    tick ();
    match
      timed "cover_model" (fun () ->
          match session with
          | Some t ->
              let f0 = Atomic.get Cad.NraSat.incr_fallback in
              let r = Cad.NraSat.incr_check t in
              if Atomic.get Cad.NraSat.incr_fallback > f0 then
                count "cover_model_incr_fallback";
              r
          | None -> Cad.NraSat.sat ~nvars (F.and_ [ phi; F.not_ (current ()) ]))
    with
    | Cad.NraSat.Unsat -> ()
    | Cad.NraSat.Sat m ->
        let psi = Cad.LazardCell.mbp ~nkeep phi m in
        (* a projection missing its own model would be found again forever *)
        if not (F.eval_at (Array.sub m 0 nkeep) psi) then
          failwith "lazard_cover_by_models: a projection does not hold at its model";
        disjuncts := psi :: !disjuncts;
        Option.iter (fun t -> Cad.NraSat.incr_add t (F.not_ psi)) session;
        round (k + 1)
  in
  round 0;
  count ~by:(List.length !disjuncts) "cover_model_disjuncts";
  current ()

let cover_one ~nvars ~nkeep phi =
  if !(linear_fastpath ()) && Cad.LinearCell.is_linear phi then
    Cad.LinearCell.cover ~nvars ~nkeep phi
  else if !(cover_by_models ()) && (match !(cell_impl ()) with Lazard -> true | Full_cad -> false) then
    try lazard_cover_by_models ~nvars ~nkeep phi
    with Cad.NraSat.Unknown _ ->
      count "cover_model_unknown";
      Cad.LazardCell.cover ~nvars ~nkeep phi
  else
    match !(cell_impl ()) with
    | Lazard -> Cad.LazardCell.cover ~nvars ~nkeep phi
    | Full_cad -> Cad.SingleCell.cover ~nvars ~nkeep phi

(* Whether a covering of a disjunction covers each top-level disjunct on its
   own and returns the disjunction of the results (the MuCyc field
   [stochastic_horn_cover_by_disjuncts]).  Exact: exists aux. (A \/ B) is
   (exists aux. A) \/ (exists aux. B), and each disjunct's covering is a
   disjunction of cells over the kept variables equivalent to that
   disjunct's existential, so the union of the results is a disjunction of
   cells equivalent to the whole existential -- the covering's contract
   (with nothing to project, each disjunct's covering denotes the disjunct
   itself, and an empty disjunct's covering is false).  Only the formula
   denoting the set changes (cells of one decomposition per disjunct instead
   of cells of one decomposition of all of them), so no bound's meaning
   changes.  Why: a decomposition is adapted to every polynomial of its
   formula at once, and Collins-Hong projection relates the polynomials of
   disjuncts that never meet.  The strongest interpolant's hypograph
   formulas are disjunctions of the pieces of a piecewise bound, many of
   them empty (a piece's guard contradicting the region it was read on);
   one 4-variable covering of such a 15 kB formula, whose disjuncts have
   about a dozen polynomials each, built 4,461 level-0 polynomials of
   degree up to 9 and did not finish lifting within 400 s. *)
let cover_by_disjuncts_key = Domain.DLS.new_key (fun () -> ref false)
let cover_by_disjuncts () = Domain.DLS.get cover_by_disjuncts_key

(* the top-level disjuncts of [f]: [f] is equivalent to their disjunction,
   the empty list standing for false *)
let rec top_disjuncts (f : F.t) =
  match f with
  | F.Or l -> List.concat_map top_disjuncts l
  | F.False -> []
  | _ -> [ f ]

(* Whether a covering first makes linear forms of two kept variables
   coordinates ([Cad.Decomp.form_coords]) while that lowers the number of
   (polynomial, variable) incidences, covers the transformed formula and maps
   the result back (the MuCyc field [stochastic_horn_cover_coords_forms]);
   with [cover_by_disjuncts] each disjunct chooses its own change.  Exact:
   with x = D z and z = U x each other's inverse and fixing every variable
   from nkeep on, phi'(z) = phi(D z) has a covering chi' with chi'(z) <=>
   exists aux. phi(D z), so chi'(U x) <=> exists aux. phi(x); the result is a
   disjunction of the cells mapped back, equivalent to the existential.
   Why: a piece of a bound composed with an argument x1 + x2 holds cubics
   that depend on x1 and x2 only through that sum; in the given coordinates
   one such disjunct (13 polynomials over 4 variables, degree 3) did not
   cover within 600 s, and [cover_coords_pairs] looks only at forms of the
   first two variables. *)
let cover_coords_forms_key = Domain.DLS.new_key (fun () -> ref false)
let cover_coords_forms () = Domain.DLS.get cover_coords_forms_key

let cover_one_coords ~nvars ~nkeep phi =
  match
    if !(cover_coords_forms ()) && nkeep >= 2 then
      timed "cover_coords_forms" (fun () -> Cad.Decomp.form_coords nkeep (F.polys phi))
    else None
  with
  | None -> cover_one ~nvars ~nkeep phi
  | Some k ->
      count "cover_forms_recoordinated";
      let n = Array.length k.Cad.Decomp.down in
      let down w = if w < n then k.Cad.Decomp.down.(w) else v w in
      let up w = if w < n then k.Cad.Decomp.up.(w) else v w in
      subst_formula up (cover_one ~nvars ~nkeep (subst_formula down phi))

let cover_in ~nvars ~nkeep phi =
  match if !(cover_by_disjuncts ()) then top_disjuncts phi else [ phi ] with
  | [] -> F.False
  | [ _ ] -> cover_one_coords ~nvars ~nkeep phi
  | ds ->
      count "cover_by_disjuncts";
      count ~by:(List.length ds) "cover_disjuncts_in";
      (* flattened, so the result is one disjunction of cells as a single
         covering returns it *)
      let cells = List.concat_map (fun d -> top_disjuncts (cover_one_coords ~nvars ~nkeep d)) ds in
      count ~by:(List.length cells) "cover_disjuncts_out";
      F.or_ cells

let cover ~nvars ~nkeep phi =
  (* STOCHASTIC_HORN_DUMP_SLOW_COVER=s: print the formula of every covering
     that took at least s seconds (a diagnostic for the offline replay) *)
  let t0 = Sys.time () in
  let dump_slow () =
    match Option.bind (Sys.getenv_opt "STOCHASTIC_HORN_DUMP_SLOW_COVER") float_of_string_opt with
    | Some s when Sys.time () -. t0 >= s ->
        prerr_endline
          (Printf.sprintf "[stochastic-horn slow-cover] %.1fs %d vars, %d kept\n  formula: %s"
             (Sys.time () -. t0) nvars nkeep (F.to_string phi))
    | _ -> ()
  in
  Common.Timer.protect ~finally:dump_slow @@ fun () ->
  timed "cover"
    ~detail:(fun () ->
      Printf.sprintf "%d vars, %d kept, %d chars" nvars nkeep
        (String.length (F.to_string phi)))
  @@ fun () ->
  (match Sys.getenv_opt "STOCHASTIC_HORN_DUMP_COVER" with
  | Some k ->
      let text = F.to_string phi in
      if String.length text >= Option.value ~default:4000 (int_of_string_opt k)
      then
        prerr_endline
          (Printf.sprintf "[stochastic-horn cover-dump] %d vars, %d kept\n  formula: %s"
             nvars nkeep text)
  | None -> ());
  match
    if !(cover_coords_pairs ()) && nkeep >= 2 && nvars >= 2 then
      timed "cover_coords_pairs" (fun () ->
          Cad.Decomp.pair_coords ~skip_base:!(cover_coords_pairs_skip_base ())
            ~skip_cost:(!(cover_coords_pairs_skip_base ()) && !(cover_by_models ()) && !(cover_incremental ()))
            nvars (F.polys phi))
    else None
  with
  | None -> cover_in ~nvars ~nkeep phi
  | Some k ->
      count "cover_recoordinated";
      let n = Array.length k.Cad.Decomp.down in
      let down w = if w < n then k.Cad.Decomp.down.(w) else v w in
      let up w = if w < n then k.Cad.Decomp.up.(w) else v w in
      subst_formula up (cover_in ~nvars ~nkeep (subst_formula down phi))

(* the budget of exact checks of [coarsen_merge] per strongest interpolant;
   0 (the default) leaves the strongest interpolant as it is; the MuCyc field
   [stochastic_horn_coarsen_budget] *)
let coarsen_budget_key = Domain.DLS.new_key (fun () -> ref 0)
let coarsen_budget () = Domain.DLS.get coarsen_budget_key

(* the denominator of [round_values]'s ladder; 0 (the default) rounds
   nothing; the MuCyc field [stochastic_horn_coarsen_ladder] *)
let coarsen_ladder_key = Domain.DLS.new_key (fun () -> ref 0)
let coarsen_ladder () = Domain.DLS.get coarsen_ladder_key

(* the grid of [round_values]'s box hulls; 0 (the default) keeps the
   regions; the MuCyc field [stochastic_horn_coarsen_box_grid] *)
let coarsen_box_grid_key = Domain.DLS.new_key (fun () -> ref 0)
let coarsen_box_grid () = Domain.DLS.get coarsen_box_grid_key

let itp_leaves_key = Domain.DLS.new_key (fun () -> ref [ Strongest ])
let itp_leaves () = Domain.DLS.get itp_leaves_key

(* see [tighten]; set from the MuCyc field [stochastic_horn_tighten] *)
let tighten_fresh_key = Domain.DLS.new_key (fun () -> ref true)
let tighten_fresh () = Domain.DLS.get tighten_fresh_key

(* whether [refine_rnd] reads its child's bound only inside the child's
   region (1 outside); set from the MuCyc field [stochastic_horn_localise] *)
(* Whether a randomized quantifier whose child is a predicate application reads
   the callee's bound composed with the call's arguments instead of the
   application node's own bound (the MuCyc field
   [stochastic_horn_compose_calls]; see [refine_rnd]). *)
let budget_strict_key = Domain.DLS.new_key (fun () -> ref false)
let budget_strict () = Domain.DLS.get budget_strict_key

(* With [budget_strict_late] (the MuCyc field [stochastic_horn_budget_strict_late]),
   once the zero lemmas show a horizon -- a lemma that was itself split off
   around a counterexample fails to pass to a newer frame ([push_zero]) --
   the strict budget is no longer the first budget a randomized quantifier
   gives its child: it is offered once per call, after a budget of that call
   has failed (the child returned a witness).  Why: a strict request asks the
   child for 0 wherever no witness is known yet; on a loop whose termination
   needs more rounds than the current depth (the diverging loop of Batz et
   al., OOPSLA 2025) that is "0 beyond this frame's horizon", a zero lemma
   true of its frame only, each frame kept its own (its split, too, failed at
   the next frame) and the frames never compared, while the proportional
   budget alone proved the bound.  Where the split cubes do pass (the zero
   set of the two-room heating system), nothing changes: there strict-first
   is what finds the zero set, and offering it late from the start lost those
   files.  Any budget is sound (a success is a checked refinement, a failure
   a witness), so the order changes only progress. *)
let budget_strict_late_key = Domain.DLS.new_key (fun () -> ref false)
let budget_strict_late () = Domain.DLS.get budget_strict_late_key

(* whether a split-born zero lemma has failed to pass to a newer frame since
   the solve began (shared by the searches of a portfolio, like the zero
   lemmas themselves) *)
let zero_horizon_key = Domain.DLS.new_key (fun () -> ref false)
let zero_horizon () = Domain.DLS.get zero_horizon_key
let strict_is_late () = !(budget_strict_late ()) && !(zero_horizon ())
(* whether 0-obligations and 0-regions of the frames are generalised IC3-style
   (the MuCyc field [stochastic_horn_zero_generalise]; see [generalize_zero]
   and [zero_lemmas_in_frames]) *)
let zero_generalise_key = Domain.DLS.new_key (fun () -> ref false)
let zero_generalise () = Domain.DLS.get zero_generalise_key

let budget_uniform_key = Domain.DLS.new_key (fun () -> ref false)
let budget_uniform () = Domain.DLS.get budget_uniform_key
let budget_cap_key = Domain.DLS.new_key (fun () -> ref false)
let budget_cap () = Domain.DLS.get budget_cap_key

(* whether a randomized quantifier first tries the query-anchored budget (the
   MuCyc field [stochastic_horn_budget_anchor]; see [refine_rnd]) *)
let budget_anchor_key = Domain.DLS.new_key (fun () -> ref false)
let budget_anchor () = Domain.DLS.get budget_anchor_key

(* The query of the search whose refinement is running: its predicate and
   the lower reading of its cap over that predicate's arguments (1 where the
   cap says nothing).  Set by [searcher] around each refinement, read by the
   query-anchored budget.  The searches of one portfolio share their query,
   so a turn that pauses inside a refinement leaves the same value for the
   next turn; a sub-search sets its own and restores the outer one. *)
let query_anchor_key : (int * pw) option ref Domain.DLS.key =
  Domain.DLS.new_key (fun () -> ref None)
let query_anchor () = Domain.DLS.get query_anchor_key

let compose_calls_key = Domain.DLS.new_key (fun () -> ref false)
let compose_calls () = Domain.DLS.get compose_calls_key

let localise_draws_key = Domain.DLS.new_key (fun () -> ref false)
let localise_draws () = Domain.DLS.get localise_draws_key

(* see [tighten]; set from the MuCyc field [stochastic_horn_tighten_calls] *)
let tighten_calls_key = Domain.DLS.new_key (fun () -> ref true)
let tighten_calls () = Domain.DLS.get tighten_calls_key

(* see [strengthen] *)
let compact_bounds_key =
  Domain.DLS.new_key (fun () ->
      ref (Sys.getenv_opt "STOCHASTIC_HORN_COMPACT" <> None))
let compact_bounds () = Domain.DLS.get compact_bounds_key

(* [drop_literals chi b ~nvars]: a weakening of the interpolant [chi] (a
   disjunction of conjunctions, as a covering returns it) that still meets
   the interpolant's contract against [b] (over at most [nvars] variables):
   in each disjunct, every literal whose removal leaves the disjunct
   inconsistent with [b] is removed, in order, each removal checked exactly.
   [a => chi] is kept because every disjunct only grows; [chi /\ b]
   unsatisfiable is kept by the checks.  This is the literal dropping by which
   Spacer generalises a blocked cube (Komuravelli, Gurfinkel and Chaki,
   CAV 2014): it moves the bound from the one-step bound towards the cap where
   the cap does not constrain, which is what lets a frame stop depending on
   the unfolding depth.  An undecided check keeps the literal. *)
let drop_literals ?tau chi b ~nvars =
  let disjuncts = match chi with F.Or l -> l | f -> [ f ] in
  let consistent cube =
    match S.sat ~nvars (F.and_ [ cube; b ]) with
    | S.Unsat -> false
    | S.Sat _ -> true
    | exception S.Unknown _ -> true
  in
  F.or_
    (List.map
       (fun cube ->
         let lits = match cube with F.And l -> l | f -> [ f ] in
         (* literals on the value variable last: dropping a condition on x
            first widens the region on which the bound's value holds, which
            is the generalisation an inductive step function needs; dropping
            the value condition first turns the region's bound into 1 *)
         let on_tau l =
           match tau with
           | None -> false
           | Some t -> List.exists (fun p -> List.mem t (P.vars p)) (F.polys l)
         in
         let lits =
           List.filter (fun l -> not (on_tau l)) lits
           @ List.filter on_tau lits
         in
         let rec go kept = function
           | [] -> F.and_ (List.rev kept)
           | l :: rest ->
               if consistent (F.and_ (List.rev_append kept rest)) then
                 go (l :: kept) rest
               else go kept rest
         in
         go [] lits)
       disjuncts)

(* [coarsen_merge chi b ~nvars ~budget]: a coarsening of the interpolant
   [chi] (a disjunction of cubes, as a covering returns it) that still meets
   the interpolant's contract against [b], the region above the cap (over at
   most [nvars] variables).  Two disjuncts are replaced by their syntactic
   join -- the conjunction of the literals they share, a superset of both --
   when the join is inconsistent with [b] (checked exactly); with [~tau],
   the literals on the value variable are kept apart and joined by
   disjunction, so a join of two pieces of different values is the union of
   their value conditions over the shared region (the maximum of the two
   bounds there), not the shared region with no value condition, which would
   meet [b] whenever the values differ.  A disjunct whose other literals
   include the join's and whose value part is the join's is dropped as
   covered by it.  Pairs are tried in decreasing order of shared literals, at most
   [budget] checks in all; a check that fails or is undecided keeps the two
   disjuncts as they were.
   Contract.  Assumes every disjunct of [chi] is inconsistent with [b].
   Guarantees: [chi => result] (each disjunct of [chi] implies a disjunct of
   the result: itself, or a join containing its literals), and [result /\ b]
   unsatisfiable when the assumption holds (every disjunct of the result is
   a disjunct of [chi] or a join checked against [b]).  So the result is an
   interpolant between [a] and the cap whenever [chi] is: an upper bound of
   the frame that is coarser than [chi] and still below the cap.
   Why: on the minimising two-room controller the strongest interpolant
   keeps the one-step bound's every piece, so the bound formulas grow from
   depth to depth (readings of 431-774 polynomials at depth 4); a join of two
   neighbouring cells drops the boundary between them. *)
let coarsen_merge ?tau chi b ~nvars ~budget =
  let lits_of f = match f with F.And l -> l | F.True -> [] | f -> [ f ] in
  let lit_equal a b' =
    match (a, b') with
    | F.Atom (p, r), F.Atom (q, r') -> r = r' && P.equal p q
    | _ -> String.equal (F.to_string a) (F.to_string b')
  in
  let mem l ls = List.exists (lit_equal l) ls in
  let on_tau l =
    match tau with
    | None -> false
    | Some t -> List.exists (fun p -> List.mem t (P.vars p)) (F.polys l)
  in
  (* a piece: its literals not on the value variable, and its value part
     (a formula on the value variable, true when there is none) *)
  let piece_of cube =
    let ls = lits_of cube in
    (List.filter (fun l -> not (on_tau l)) ls, F.and_ (List.filter on_tau ls))
  in
  let same_value t1 t2 = String.equal (F.to_string t1) (F.to_string t2) in
  let consistent f =
    match S.sat ~nvars (F.and_ [ f; b ]) with
    | S.Unsat -> false
    | S.Sat _ -> true
    | exception S.Unknown _ -> true
  in
  let to_formula (xs, t) = F.and_ (xs @ [ t ]) in
  let checks = (* global-ok: local to one call *) ref 0 in
  let rec rounds pieces =
    let arr = Array.of_list pieces in
    let n = Array.length arr in
    let pairs =
      List.concat
        (List.init n (fun i ->
             List.filter_map
               (fun j ->
                 if j <= i then None
                 else
                   let (x1, t1), (x2, t2) = (arr.(i), arr.(j)) in
                   let cx = List.filter (fun l -> mem l x2) x1 in
                   if cx = [] then None
                   else
                     let t = if same_value t1 t2 then t1 else F.or_ [ t1; t2 ] in
                     Some (List.length cx, i, j, (cx, t)))
               (List.init n Fun.id)))
    in
    let pairs =
      List.stable_sort (fun (a, _, _, _) (b', _, _, _) -> Int.compare b' a) pairs
    in
    let rec try_pairs = function
      | [] -> None
      | _ when !checks >= budget -> None
      | (_, i, j, ((cx, t) as joined)) :: rest ->
          incr checks;
          if consistent (to_formula joined) then try_pairs rest
          else
            let kept =
              List.filteri
                (fun k (xs, t') ->
                  k <> i && k <> j
                  && not (List.for_all (fun l -> mem l xs) cx && same_value t t'))
                pieces
            in
            Some (joined :: kept)
    in
    match try_pairs pairs with
    | Some pieces' ->
        count "coarsen_merged";
        rounds pieces'
    | None -> pieces
  in
  match chi with
  | F.Or l when List.length l >= 2 ->
      F.or_ (List.map to_formula (rounds (List.map piece_of l)))
  | _ -> chi

(* [round_values ~tau chi b ~nvars ~ladder]: each disjunct (cube) of the
   interpolant [chi] with its value part replaced by a constant from the
   ladder 0, 1/d, ..., 1 (d = [ladder]): the cube G /\ T (G the literals
   free of the value variable [tau], T those on it) becomes
   G /\ tau <= k/d (and 0 <= tau when the cube implies it), k the least
   level with cube /\ tau > k/d unsatisfiable (a binary search of exact
   checks; an undecided check counts as not contained).  The rounded cube
   is taken only when it is inconsistent with [b], the region above the
   cap; otherwise, or when no level contains the cube, the cube is kept.
   Contract.  Assumes every disjunct of [chi] is inconsistent with [b].
   Guarantees [chi => result] (each rounded cube contains its original:
   same G, and every tau of the original is in [0, k/d] or below k/d) and
   [result /\ b] unsatisfiable (each disjunct is an original or checked).
   So the result is an interpolant whenever [chi] is, as for
   [coarsen_merge]: a pointwise larger bound, still below the cap.
   Why: on the minimising two-room controller the one-step bounds carry
   the exact finite-horizon values, polynomials of the state whose pieces
   multiply with the depth, while the cap leaves room above them; a bound
   with few distinct constant values is what the joins of [coarsen_merge]
   (equal value parts) can then merge into few pieces.  Returns the
   result and the number of cubes rounded. *)
(* [box_hull ~nx ~grid possible g]: the grid bounds (l_i, u_i) of a box
   l_i/grid <= x_i <= u_i/grid (i < nx) containing the set [g], each bound
   the least (greatest) grid point with g /\\ x_i > u_i ([possible] false):
   a galloping search from a model of [g], then a bisection; a side with no
   bound within 2^20 grid steps of the model is [None] (unbounded).  [None] when
   [g] has no model.  [possible] must answer true when undecided, so a bound
   is taken only where g /\\ x_i > u_i was refuted: g implies the box. *)
let box_hull ~nvars ~nx ~grid possible g =
  match S.sat ~nvars g with
  | S.Unsat | (exception S.Unknown _) -> None
  | S.Sat m ->
      let gq k = qc (Q.of_ints k grid) in
      (* least k > k0 with [beyond k], given not (beyond k0) *)
      let search beyond k0 =
        let rec gallop j =
          if j > 20 then None
          else if beyond (k0 + (1 lsl j)) then Some j
          else gallop (j + 1)
        in
        match gallop 0 with
        | None -> None
        | Some j ->
            let rec bis lo hi = (* not beyond lo, beyond hi *)
              if hi - lo <= 1 then hi
              else
                let mid = (lo + hi) / 2 in
                if beyond mid then bis lo mid else bis mid hi
            in
            Some (bis (if j = 0 then k0 else k0 + (1 lsl (j - 1))) (k0 + (1 lsl j)))
      in
      Some
        ((List.init nx (fun i ->
                let mi = Ran.to_float m.(i) *. float_of_int grid in
                let xi = v i in
                (* upper: least k with g /\\ x_i > k/grid impossible *)
                let up =
                  search
                    (fun k -> not (possible (F.and_ [ g; lt (gq k) xi ])))
                    (truncate (floor mi) - 1)
                in
                (* lower: greatest k with g /\\ x_i < k/grid impossible,
                   searched as the least k' = -k *)
                let lo =
                  search
                    (fun k' -> not (possible (F.and_ [ g; lt xi (gq (- k')) ])))
                    (- (truncate (ceil mi)) - 1)
                in
                (Option.map (fun k' -> - k') lo, up))))

(* the literals of a box of grid bounds (lower, upper per variable) *)
let box_lits ~grid bx =
  let gq k = qc (Q.of_ints k grid) in
  List.concat
    (List.mapi
       (fun i (lo, up) ->
         (match up with Some k -> [ le (v i) (gq k) ] | None -> [])
         @ match lo with Some k -> [ le (gq k) (v i) ] | None -> [])
       bx)

(* [box_union a b']: the box that is exactly a's union with b' when there
   is one -- equal intervals on every axis but at most one, and on that one
   intervals that meet (an absent bound is infinite) -- or [None] *)
let box_union a b' =
  let lo_min x y = match (x, y) with Some x, Some y -> Some (min x y) | _ -> None in
  let up_max x y = match (x, y) with Some x, Some y -> Some (max x y) | _ -> None in
  let meets (l1, u1) (l2, u2) =
    (match (u1, l2) with Some u, Some l -> u >= l | _ -> true)
    && match (u2, l1) with Some u, Some l -> u >= l | _ -> true
  in
  let diff = List.filter (fun (x, y) -> x <> y) (List.combine a b') in
  match diff with
  | [] -> Some a
  | [ (x, y) ] when meets x y ->
      Some
        (List.map2
           (fun ((l1, u1) as p) (l2, u2) -> if p = (l2, u2) then p else (lo_min l1 l2, up_max u1 u2))
           a b')
  | _ -> None

let round_values ?(box_grid = 0) ~tau chi b ~nvars ~ladder =
  let possible f =
    match S.sat ~nvars f with
    | S.Unsat -> false
    | S.Sat _ -> true
    | exception S.Unknown _ -> true
  in
  let on_tau l = List.exists (fun p -> List.mem tau (P.vars p)) (F.polys l) in
  let t = v tau in
  let level k = qc (Q.of_ints k ladder) in
  let value_lits k nonneg = (if nonneg then [ le zero t ] else []) @ [ le t (level k) ] in
  let boxed_cube (k, nonneg, bx) = F.and_ (box_lits ~grid:box_grid bx @ value_lits k nonneg) in
  let rounded = (* global-ok: local to one call *) ref 0 in
  (* each cube: kept ([`Cube]), or rounded to a level with its box hull
     ([`Box]) *)
  let round cube =
    let ls = match cube with F.And l -> l | F.True -> [] | f -> [ f ] in
    let g = List.filter (fun l -> not (on_tau l)) ls in
    let fits k = not (possible (F.and_ [ cube; lt (level k) t ])) in
    if not (fits ladder) then `Cube cube
    else
      (* least k in [lo, hi] with [fits k], given [fits hi] *)
      let rec least lo hi =
        if lo >= hi then hi
        else
          let m = (lo + hi) / 2 in
          if fits m then least lo m else least (m + 1) hi
      in
      let k = least 0 ladder in
      let nonneg = not (possible (F.and_ [ cube; lt t zero ])) in
      let c = F.and_ (g @ value_lits k nonneg) in
      if possible (F.and_ [ c; b ]) then `Cube cube
      else (
        incr rounded;
        (* with a grid, the region G is replaced by its grid box hull when
           the boxed cube stays inconsistent with [b]: a superset of the
           rounded cube, so still a superset of the original *)
        let boxed =
          if box_grid <= 0 then None
          else if k = 0 then Some (`Zero (nonneg, F.and_ g, c))
          else
            match box_hull ~nvars ~nx:tau ~grid:box_grid possible (F.and_ g) with
            | None -> None
            | Some bx ->
                if possible (F.and_ [ boxed_cube (k, nonneg, bx); b ]) then None
                else Some (`Box (k, nonneg, bx))
        in
        match boxed with Some bxd -> bxd | None -> `Cube c)
  in
  let pieces = List.map round (match chi with F.Or l -> l | f -> [ f ]) in
  (* the cubes rounded to 0 are boxed together: one box hull of the union of
     their regions (value 0 meets nothing above the cap, which lies above
     0; checked all the same), else each cube boxed on its own as above *)
  let zeros = List.filter_map (function `Zero z -> Some z | _ -> None) pieces in
  let box_one (nonneg, g, c) =
    match box_hull ~nvars ~nx:tau ~grid:box_grid possible g with
    | Some bx when not (possible (F.and_ [ boxed_cube (0, nonneg, bx); b ])) -> `Box (0, nonneg, bx)
    | _ -> `Cube c
  in
  let zero_pieces =
    match zeros with
    | [] -> []
    | [ z ] -> [ box_one z ]
    | _ -> (
        let nonneg = List.for_all (fun (nn, _, _) -> nn) zeros in
        let g = F.or_ (List.map (fun (_, g, _) -> g) zeros) in
        match box_one (nonneg, g, F.False) with
        | `Box _ as x -> [ x ]
        | _ -> List.map box_one zeros)
  in
  let pieces =
    List.filter (function `Zero _ -> false | _ -> true) pieces @ zero_pieces
  in
  (* boxes of one level whose union is a box are replaced by that box (the
     same set, so no check), and a box inside another of its level is
     dropped; repeated until none applies *)
  let boxes = List.filter_map (function `Box x -> Some x | _ -> None) pieces in
  let rec merge acc = function
    | [] -> List.rev acc
    | ((k, nn, bx) as x) :: rest -> (
        match
          List.find_map
            (fun ((k', nn', bx') as y) ->
              if k = k' && nn = nn' then
                match box_union bx bx' with Some u -> Some (y, u) | None -> None
              else None)
            (acc @ rest)
        with
        | Some (y, u) ->
            let drop = List.filter (fun z -> z != y) in
            merge [] ((k, nn, u) :: drop (List.rev_append acc rest))
        | None -> merge (x :: acc) rest)
  in
  let boxes = merge [] boxes in
  let cubes = List.filter_map (function `Cube c -> Some c | _ -> None) pieces in
  (F.or_ (cubes @ List.map boxed_cube boxes), !rounded)

(* the half of a refuted comparison above the cap, with tau' at [idx] *)
let above_cap q ~n ~idx =
  let q' = rename (fun w -> if w = n then idx else w) q in
  F.and_ [ q'; le zero (v idx); lt (v idx) (v n); le (v n) one ]

let unsat ~nvars phi =
  match S.sat ~nvars phi with
  | S.Unsat -> true
  | S.Sat _ -> false
  | exception S.Unknown _ -> false

(* an interpolant candidate over x and tau (variables 0 .. n) is used only if
   a => chi and chi /\ (above the cap) is unsatisfiable, both checked exactly *)
let checked_itp a ~na q ~n chi =
  let mentions_only_shared =
    List.for_all (fun p -> List.for_all (fun w -> w <= n) (P.vars p)) (F.polys chi)
  in
  if
    mentions_only_shared
    && unsat ~nvars:na (F.and_ [ a; F.not_ chi ])
    && unsat ~nvars:(n + 2) (F.and_ [ chi; above_cap q ~n ~idx:(n + 1) ])
  then Some chi
  else None

(* Why an external leaf (cvc5, Yices, MathSAT) passed to the next leaf of its
   chain, for the run report: [Absent], no binary was found; [Timed_out], the
   solver ran to the wall limit of [run_solver]; [No_answer], it printed
   nothing usable (an error, an unreadable or unexpected answer, Yices's model
   loop giving up, or the exact satisfiability check of that loop answering
   unknown); [Rejected], its interpolant failed the exact check of
   [checked_itp]. *)
type leaf_fail = Absent | Timed_out | No_answer | Rejected

let leaf_fail_name = function
  | Absent -> "absent"
  | Timed_out -> "timeout"
  | No_answer -> "unknown"
  | Rejected -> "rejected"

let leaf_fails = [ Absent; Timed_out; No_answer; Rejected ]

(* the report names of the leaves that run an external solver *)
let external_leaf_names = [ "cvc5"; "yices"; "mathsat" ]

(* the wall limit, in seconds, of one external solver process *)
let leaf_wall_s = 20

(* [run_solver name args script]: the S-expressions [name] printed on
   [script], or why there are none.  A process whose wall time reached
   [leaf_wall_s] is reported [Timed_out] even if it printed something (the
   [timeout] wrapper's exit status is not returned by [ExtProcess.run], and
   the elapsed wall time is the cheaper reading); an asynchronous exception
   (a CoAR timeout) is re-raised. *)
let run_solver name args script =
  match ExternalSmt.ExtProcess.binary name with
  | None -> Error Absent
  | Some bin -> (
      let t0 = Unix.gettimeofday () in
      match ExternalSmt.ExtProcess.run ~bin ~args ~wall_s:leaf_wall_s ~prefix:"shorn" script with
      | _ when Unix.gettimeofday () -. t0 >= float_of_int leaf_wall_s -> Error Timed_out
      | text -> (
          match Core.Sexp.scan_sexps (Lexing.from_string text) with
          | l -> Ok l
          | exception exn when not (Common.Timer.is_async exn) -> Error No_answer)
      | exception exn when not (Common.Timer.is_async exn) -> Error No_answer)

(* [checked_itp] as a leaf result *)
let checked_leaf a ~na q ~n chi =
  match checked_itp a ~na q ~n chi with Some chi -> Ok chi | None -> Error Rejected

let cvc5_itp a ~na q ~n =
  let b = above_cap q ~n ~idx:na in
  let script =
    String.concat "\n"
      [
        "(set-logic QF_NRA)";
        "(set-option :produce-interpolants true)";
        CadSmtLib.declarations (na + 1);
        "(assert " ^ CadSmtLib.formula a ^ ")";
        "(get-interpolant I " ^ CadSmtLib.formula (F.not_ b) ^ ")";
      ]
  in
  match run_solver "cvc5" [] script with
  | Ok (Core.Sexp.List [ Atom "define-fun"; Atom "I"; List []; _; body ] :: _) -> (
      match CadSmtLib.read body with
      | Ok chi -> checked_leaf a ~na q ~n chi
      | Error _ -> Error No_answer)
  | Ok _ -> Error No_answer
  | Error e -> Error e

(* [mathsat_itp a ~na q ~n]: MathSAT's interpolant of [a] (group [g1])
   against the region above the cap (group [g2]); MathSAT's
   [(get-interpolant (g1))] returns [I] with [a => I] and [I /\ g2]
   unsatisfiable, the contract of [itp], and [checked_itp] re-checks both
   halves exactly.  MathSAT is found as [./mathsat], [mathsat] on the PATH,
   or the OptiMathSAT executable, which contains MathSAT 5; it reads its
   standard input after the file and [ExtProcess.run] closes that input at
   once, so it does not wait there. *)
let mathsat_names = [ "mathsat"; "optimathsat.exe"; "optimathsat" ]

let mathsat_itp a ~na q ~n =
  let b = above_cap q ~n ~idx:na in
  let script =
    String.concat "\n"
      [
        "(set-option :produce-interpolants true)";
        "(set-logic QF_NRA)";
        CadSmtLib.declarations (na + 1);
        "(assert (! " ^ CadSmtLib.formula a ^ " :interpolation-group g1))";
        "(assert (! " ^ CadSmtLib.formula b ^ " :interpolation-group g2))";
        "(check-sat)";
        "(get-interpolant (g1))";
      ]
  in
  let rec first = function
    | [] -> Error Absent
    | name :: rest -> (
        match ExternalSmt.ExtProcess.binary name with
        | Some _ -> run_solver name [] script
        | None -> first rest)
  in
  match first mathsat_names with
  | Ok (Core.Sexp.Atom "unsat" :: (Core.Sexp.List (Core.Sexp.Atom "error" :: _)) :: _) ->
      Error No_answer
  | Ok (Core.Sexp.Atom "unsat" :: body :: _) -> (
      match CadSmtLib.read body with
      | Ok chi -> checked_leaf a ~na q ~n chi
      | Error _ -> Error No_answer)
  | Ok _ -> Error No_answer
  | Error e -> Error e

(* The formulas of this procedure as formulas of the shared term language,
   over real variables named as [CadSmtLib.var] names them, for the linear
   interpolation of [Interpolation.Interpolant] (and back, through the
   SMT-LIB printer of that language and [CadSmtLib.read]). *)
let old_var i =
  Ast.LogicOld.Term.mk_var (Ast.Ident.Tvar (CadSmtLib.var i)) Ast.LogicOld.T_real.SReal

let rec old_poly (p : P.t) =
  let open Ast.LogicOld in
  match p with
  | P.C q -> T_real.mk_real q
  | P.P (x, cs) ->
      (* Horner in x: cs.(0) + x * (cs.(1) + x * (...)) *)
      let n = Array.length cs in
      let acc = ref (old_poly cs.(n - 1)) in
      for i = n - 2 downto 0 do
        acc := T_real.mk_radd (old_poly cs.(i)) (T_real.mk_rmul (old_var x) !acc)
      done;
      !acc

let rec old_formula (f : F.t) =
  let open Ast.LogicOld in
  let z = T_real.mk_real Q.zero in
  match f with
  | F.True -> Formula.mk_true ()
  | F.False -> Formula.mk_false ()
  | F.Atom (p, rel) -> (
      let t = old_poly p in
      match rel with
      | F.Lt -> Formula.lt t z
      | F.Le -> Formula.leq t z
      | F.Eq -> Formula.eq t z
      | F.Ne -> Formula.neq t z
      | F.Ge -> Formula.geq t z
      | F.Gt -> Formula.gt t z)
  | F.And fs -> Formula.and_of (List.map old_formula fs)
  | F.Or fs -> Formula.or_of (List.map old_formula fs)
  | F.Not g -> Formula.mk_neg (old_formula g)

(* [farkas_itp a ~na q ~n]: a Craig interpolant of linear [a] (over 0 .. na-1)
   against the region above the cap, over x and tau (0 .. n), from Farkas
   certificates of the cube pairs (McMillan's construction, the [Farkas_lra]
   leaf of [Interpolation.Interpolant]); it generalises where the strongest
   interpolant keeps every piece of the exact bound.  None unless both
   formulas are linear, the leaf answers, the answer reads back, and both
   halves of the contract hold exactly ([checked_itp]). *)
let farkas_itp a ~na q ~n =
  let b = above_cap q ~n ~idx:na in
  if not (Cad.LinearCell.is_linear a && Cad.LinearCell.is_linear b) then None
  else
    let args =
      List.init (n + 1) (fun i ->
          (Ast.Ident.Tvar (CadSmtLib.var i), Ast.LogicOld.T_real.SReal))
    in
    match
      Interpolation.Interpolant.farkas_leaf ~integer:false args (old_formula a)
        (Ast.LogicOld.Formula.mk_neg (old_formula b))
    with
    | Interpolation.Interpolant.Interpolant i -> (
        let text = SMT.Smtlib2.str_of_formula i in
        match CadSmtLib.read (Core.Sexp.of_string text) with
        | Ok chi -> checked_itp a ~na q ~n chi
        | Error _ -> None
        | exception e when not (Common.Timer.is_async e) -> None)
    | _ -> None
    | exception e when not (Common.Timer.is_async e) -> None

(* exact rational value of a model coordinate, if it is rational *)
let rational_of (r : Ran.t) =
  match Ran.norm r with Ran.Rat q -> Some q | Ran.Alg _ -> None

let yices_itp a ~na q ~n =
  let b = above_cap q ~n ~idx:(n + 1) in
  let rec loop chi rounds =
    if rounds > 50 then Error No_answer
    else
      match S.sat ~nvars:na (F.and_ [ a; F.not_ chi ]) with
      | exception S.Unknown _ -> Error No_answer
      | S.Unsat -> checked_leaf a ~na q ~n chi
      | S.Sat m -> (
          let vals = List.init (n + 1) (fun j -> rational_of m.(j)) in
          if List.exists Option.is_none vals then Error No_answer
          else
            let vars = String.concat " " (List.init (n + 1) CadSmtLib.var) in
            let values =
              String.concat " "
                (List.map (fun o -> CadSmtLib.rat (Option.get o)) vals)
            in
            let script =
              String.concat "\n"
                [
                  "(set-option :produce-unsat-model-interpolants true)";
                  "(set-logic QF_NRA)";
                  CadSmtLib.declarations (n + 2);
                  "(assert " ^ CadSmtLib.formula b ^ ")";
                  Printf.sprintf "(check-sat-assuming-model (%s) (%s))" vars values;
                  "(get-unsat-model-interpolant)";
                ]
            in
            match run_solver "yices-smt2" [ "--mcsat"; "--incremental" ] script with
            | Ok (Core.Sexp.Atom "unsat" :: i :: _) -> (
                match CadSmtLib.read i with
                | Ok ii -> loop (F.or_ [ chi; F.not_ ii ]) (rounds + 1)
                | Error _ -> Error No_answer)
            | Ok _ -> Error No_answer
            | Error e -> Error e)
  in
  loop F.False 0

(* The weakest interpolant depends on the cap alone (not on the side it is
   asked for), so it is computed once per (cap, domain size): exact
   memoisation of a deterministic covering ([FormulaTbl] is defined with
   the satisfiability memo above). *)
let weakest_memo : F.t FormulaTbl.t = FormulaTbl.create 64

(* How [weakest_itp] eliminates the cap's value variable; set from the MuCyc
   field [stochastic_horn_weakest]. *)
type weakest_by = By_covering | By_reading | By_elimination

let weakest_by_key = Domain.DLS.new_key (fun () -> ref By_elimination)
let weakest_by () = Domain.DLS.get weakest_by_key

(* [stochastic_horn_nonpoly_bound]; read by [integrate_whole] (see there):
   with it on, the bounded integrals put polynomials with the drawn variable
   in a denominator in the frames *)
let nonpoly_bound_key = Domain.DLS.new_key (fun () -> ref false)
let nonpoly_bound () = Domain.DLS.get nonpoly_bound_key

(* [stochastic_horn_nonpoly_split]: the number of equal parts a bounded
   sector is cut into (see [integrate_whole]) *)
let nonpoly_split_key = Domain.DLS.new_key (fun () -> ref 1)
let nonpoly_split () = Domain.DLS.get nonpoly_split_key

let mbp ~nkeep phi (m : Ran.t array) =
  timed "mbp" @@ fun () ->
  match !(cell_impl ()) with
  | Lazard -> (
      (* Lazard's single cell assumes irreducible input polynomials: then
         every requirement it emits (a leading or trailing coefficient, a
         discriminant, a resultant of two distinct factors) is a nonzero
         polynomial.  When the factoriser gives up on a large factor, the
         factor kept may be reducible -- divisible by the level's variable,
         whose trailing coefficient is then zero, or sharing a factor with
         another, whose resultant is then zero -- and the construction
         raises [Zero_requirement] rather than build a cell on a premise
         that does not hold.  That is a refusal of this construction, not of
         the question: the cell of a full decomposition adapted to the
         implicant ([Cad.SingleCell.mbp]) meets the same contract at the
         same model -- the model satisfies the result, the result implies
         (exists nkeep .. n-1. phi), finitely many results per formula, a
         function of (formula, model) -- so it answers instead, and the
         covering or the search that asked goes on.  Only that exception is
         caught: a timeout or any other exception passes through. *)
      try Cad.LazardCell.mbp ~nkeep phi m
      with Cad.LazardCell.Zero_requirement _ ->
        timed "mbp_lazard_zero_fallback" ignore;
        Cad.SingleCell.mbp ~nkeep phi m)
  | Full_cad -> Cad.SingleCell.mbp ~nkeep phi m

let sub_model (m : Ran.t array) k = Array.sub m 0 k

(* ---------- randomized quantifiers: functions as pieces ---------- *)

(* At a randomized quantifier the procedure needs the bounds and caps as
   functions -- to integrate them over the draw and to split the cap into a
   budget -- not only as formulas.  Here a function on a domain of [d]
   variables is held as a list of pieces [(phi_i, r_i)]: the [phi_i] are
   quantifier-free formulas over 0 .. d-1 that partition the domain (pairwise
   disjoint, covering it), and on [phi_i] the function equals the rational
   function [r_i] (its denominator does not vanish there).  Pieces whose
   value would be an algebraic but not rational function of the domain (a
   reading at a root of a polynomial of degree > 1 in the value variable,
   an integration bound at such a root) are refused with [Unknown]: the
   paper allows them through auxiliary variables, which this implementation
   does not build yet. *)


let rconst q = { num = P.const q; den = P.one }

(* the same function with the common factor removed and a denominator of
   rational leading coefficient one, so that equal pieces compare equal more
   often (equality of pieces is only used to merge them) *)
let rat_norm r =
  if P.is_zero r.num then rconst Q.zero
  else
    let g = P.gcd r.num r.den in
    let num, den =
      if P.is_const g then (r.num, r.den)
      else (P.div_exact r.num g, P.div_exact r.den g)
    in
    let c = Q.inv (P.lc_rat den) in
    { num = P.scale c num; den = P.scale c den }

let radd a b =
  rat_norm
    {
      num = P.add (P.mul a.num b.den) (P.mul b.num a.den);
      den = P.mul a.den b.den;
    }

let rsub a b =
  rat_norm
    {
      num = P.sub (P.mul a.num b.den) (P.mul b.num a.den);
      den = P.mul a.den b.den;
    }

let rmul a b = rat_norm { num = P.mul a.num b.num; den = P.mul a.den b.den }
(* [rdiv a b]: [a / b]; requires [b] not the zero function (its numerator a
   nonzero polynomial): a zero divisor would leave a zero denominator, which
   the normalisation turns into a non-finite coefficient (zarith's [1/0]) *)
let rdiv a b =
  if P.is_zero b.num then invalid_arg "rdiv: division by the zero function";
  rat_norm { num = P.mul a.num b.den; den = P.mul a.den b.num }
let rat_equal a b = P.equal a.num b.num && P.equal a.den b.den

(* [rat_cmp a rel b]: the atom (a - b) rel 0, valid where both denominators
   are nonzero: the sign of a - b is the sign of
   (a.num b.den - b.num a.den) a.den b.den. *)
let rat_cmp a rel b =
  F.atom
    (P.mul (P.sub (P.mul a.num b.den) (P.mul b.num a.den)) (P.mul a.den b.den))
    rel

(* [graph_eq ~tau r]: tau * den = num, the graph of [r] where den <> 0 *)
let graph_eq ~tau r = cmp (P.mul (v tau) r.den) F.Eq r.num


(* merge pieces with equal values (disjunction of their formulas) *)
let pw_group (f : pw) : pw =
  List.fold_left
    (fun acc (phi, r) ->
      match List.partition (fun (_, r') -> rat_equal r r') acc with
      | [ (phi', _) ], rest -> rest @ [ (F.or_ [ phi'; phi ], r) ]
      | _ -> acc @ [ (phi, r) ])
    [] f

(* the pointwise minimum of two partitions of the same domain *)
let pw_min ~nvars (a : pw) (b : pw) : pw =
  pw_group
    (List.concat_map
       (fun (phi, r) ->
         List.concat_map
           (fun (psi, s) ->
             if rat_equal r s then
               let both = F.and_ [ phi; psi ] in
               if satisfiable ~site:"min" ~nvars both then [ (both, r) ] else []
             else
               List.filter
                 (fun (chi, _) -> satisfiable ~site:"min" ~nvars chi)
                 [
                   (F.and_ [ phi; psi; rat_cmp r F.Le s ], r);
                   (F.and_ [ phi; psi; rat_cmp r F.Gt s ], s);
                 ])
           b)
       a)

(* the pointwise maximum of two partitions of the same domain *)
let pw_max ~nvars (a : pw) (b : pw) : pw =
  pw_group
    (List.concat_map
       (fun (phi, r) ->
         List.concat_map
           (fun (psi, s) ->
             if rat_equal r s then
               let both = F.and_ [ phi; psi ] in
               if satisfiable ~site:"max" ~nvars both then [ (both, r) ] else []
             else
               List.filter
                 (fun (chi, _) -> satisfiable ~site:"max" ~nvars chi)
                 [
                   (F.and_ [ phi; psi; rat_cmp r F.Ge s ], r);
                   (F.and_ [ phi; psi; rat_cmp r F.Lt s ], s);
                 ])
           b)
       a)

(* the cells with [d] coordinates of a decomposition (d >= 1) *)
let rec at_depth (cs : Cad.Decomp.cell array) d =
  if d <= 1 then Array.to_list cs
  else
    List.concat_map
      (fun (c : Cad.Decomp.cell) -> at_depth c.children (d - 1))
      (Array.to_list cs)

let same_path a b =
  Array.length a = Array.length b && Array.for_all2 Int.equal a b

(* a boundary of a cell in the value variable [tau], read as a rational
   function of the variables below it: the root of a polynomial linear in
   [tau], whose leading coefficient is sign-invariant (hence nonzero) on the
   base cell because the decomposition's basis contains it *)
let rat_of_bound tau = function
  | Cad.Decomp.Root (q, _) -> (
      match P.coeffs_in tau q with
      | [| c0; c1 |] -> rat_norm { num = P.neg c0; den = c1 }
      | _ ->
          raise
            (Unknown
               "a reading at a root of degree > 1 in the value variable \
                (algebraic pieces are not built)"))
  | _ -> raise (Unknown "an unbounded reading of a value in [0, 1]")

(* see [group_cells]; set from the MuCyc field [stochastic_horn_simplify] *)
let simplify_pieces_key = Domain.DLS.new_key (fun () -> ref true)
let simplify_pieces () = Domain.DLS.get simplify_pieces_key

(* [group_cells cells]: the partition whose pieces are the classes of equal
   value of [cells], a list of (cell formula, value) over the base cells of
   one decomposition -- all the cells of one dimension, so they partition the
   space.  Without [simplify_pieces] a piece is the disjunction of its cells'
   formulas ([pw_group]).  With it (the default), a piece is written as a
   union of cubes, each obtained from one of its cells by dropping or
   widening sign conditions while no cell of another piece satisfies the
   cube, and a cell already inside an earlier cube adds none.

   Exactness.  A cell's formula is the sign vector of the whole basis of the
   decomposition (one condition p < 0, p = 0 or p > 0 per basis polynomial of
   its levels), and every cell is sign-invariant for that basis, so a cube of
   conditions on basis polynomials is the union of the cells whose signs
   satisfy it: the cube lies in the piece iff no cell of another piece
   satisfies it, decided by the signs alone, with no solver call.  Every cube
   so obtained lies in the piece and every cell of the piece lies in one of
   them, so the union is the piece.  A cell whose formula is not such a
   sign vector (never produced by [Cad.Decomp]) makes the piece fall back to
   the disjunction.

   Why: a full decomposition's cell lists every basis polynomial of every
   level, and a piece is the union of many cells; the budget split at a
   randomized quantifier multiplies the pieces of five partitions, so on the
   census's timeouts a cap below a randomized quantifier reached 114 kB of
   formula for a set a covering describes in under 1 kB, and every later
   satisfiability check, elimination and interpolant paid for it.  This is
   the expansion step of two-level logic minimisation (Brayton, Hachtel,
   McMullen and Sangiovanni-Vincentelli, Logic Minimization Algorithms for
   VLSI Synthesis, 1984), with a sign condition as the literal.

   [holes]: formulas of further cells of the same decomposition that belong
   to no piece here (the caller writes them separately); no cube is
   expanded over them, so the pieces stay disjoint from them. *)
(* [group_cells_reference]: [group_cells] as it was before the packed
   computation of [expand] below; the same output by construction, kept as
   the oracle of the property test that checks it (test/stochastic_horn.ml) *)
let group_cells_reference ?(holes = []) (cells : (F.t * rat) list) : pw =
  let rec atoms_of = function
    | F.And l -> List.concat_map atoms_of l
    | F.True -> []
    | f -> [ f ]
  in
  let sign_vector f =
    List.map
      (function
        | F.Atom (p, F.Lt) -> Some (p, -1)
        | F.Atom (p, F.Eq) -> Some (p, 0)
        | F.Atom (p, F.Gt) -> Some (p, 1)
        | _ -> None)
      (atoms_of f)
  in
  let vectors = List.map (fun (f, _) -> sign_vector f) cells in
  let nholes = List.length holes in
  let vectors = vectors @ List.map sign_vector holes in
  let aligned =
    match vectors with
    | [] -> None
    | v0 :: _ ->
        let polys0 = List.map (Option.map fst) v0 in
        if
          List.for_all
            (fun v ->
              List.length v = List.length polys0
              && List.for_all2
                   (fun a b ->
                     match (a, b) with
                     | Some (p, _), Some q -> P.equal p q
                     | _ -> false)
                   v polys0)
            vectors
        then
          Some
            ( Array.of_list (List.map (fun o -> fst (Option.get o)) v0),
              List.map
                (fun v -> Array.of_list (List.map (fun o -> snd (Option.get o)) v))
                vectors )
        else None
  in
  match aligned with
  | Some (polys, signs)
    when !(simplify_pieces ()) && List.length cells + nholes > 1 ->
      timed "simplify_reference"
        ~detail:(fun () ->
          Printf.sprintf "%d cells, %d holes, %d polynomials" (List.length cells) nholes
            (Array.length polys))
      @@ fun () ->
      let ncells = List.length cells in
      let hole_signs = List.filteri (fun i _ -> i >= ncells) signs in
      let signs = List.filteri (fun i _ -> i < ncells) signs in
      let cells = List.map2 (fun (_, r) sg -> (sg, r)) cells signs in
      (* classes of equal value, ordered by the position of their last
         member, each with its members in order.  Members are accumulated
         reversed: an append per cell was quadratic in the cells, and
         readings reach tens of thousands of cells. *)
      let classes =
        let acc =
          (* (value, members reversed, position of the last member) *)
          List.fold_left
            (fun acc (k, (sg, r)) ->
              let rec add = function
                | [] -> [ (r, [ sg ], k) ]
                | ((r', l, _) as c) :: rest ->
                    if rat_equal r r' then (r', sg :: l, k) :: rest
                    else c :: add rest
              in
              add acc)
            []
            (List.mapi (fun k c -> (k, c)) cells)
        in
        List.map
          (fun (r, l, _) -> (r, List.rev l))
          (List.stable_sort (fun (_, _, a) (_, _, b) -> Int.compare a b) acc)
      in
      List.map
        (fun (r, members) ->
          let others =
            Array.of_list
              (hole_signs
              @ List.concat_map
                  (fun (r', l) -> if rat_equal r r' then [] else l)
                  classes)
          in
          let no = Array.length others in
          (* a cube: (index of a basis polynomial, relation) list *)
          let sat_cube sg cube =
            List.for_all (fun (i, rel) -> F.holds rel sg.(i)) cube
          in
          let widen = function
            | -1 -> [ F.Le; F.Ne ]
            | 0 -> [ F.Le; F.Ge ]
            | _ -> [ F.Ge; F.Ne ]
          in
          (* [expand sg]: starting from the cube of [sg]'s exact signs, for
             i = n-1 down to 0, drop condition i if no cell of [others]
             satisfies the cube without it, else widen it to the first
             relation of [widen sg.(i)] that keeps every cell of [others]
             out, else keep it.  Assumes every vector has length n.  Returns
             the cube with its conditions in increasing index order.  If a
             cell of [others] has [sg]'s exact signs, no cube containing [sg]
             excludes it, and the exact cube is returned unchanged.

             Cost: O(|others| n) per cube.  [count.(o)] is the number of
             conditions of the current cube that others.(o) violates and
             [viol.(i)] the others violating condition i as first written
             (exact sign); condition i is still exact when it is reached,
             so the others that the cube without i (or widened at i) would
             admit are exactly those of [viol.(i)] with count 1 (that admit
             the widened relation): every other cell violates some
             condition of the current cube (an invariant: true of the exact
             cube when the guard below holds, and kept by every step), so
             one outside [viol.(i)] still violates another.  The same decisions as asking every
             other cell against every candidate cube, which cost
             O(|others| n^2) per cube. *)
          let expand sg =
            let n = Array.length sg in
            let count = Array.make no 0 in
            let viol = Array.make n [] in
            for o = no - 1 downto 0 do
              let so = others.(o) in
              for i = 0 to n - 1 do
                if so.(i) <> sg.(i) then (
                  count.(o) <- count.(o) + 1;
                  viol.(i) <- o :: viol.(i))
              done
            done;
            let lits = Array.init n (fun i -> Some (F.rel_of_sign sg.(i))) in
            if Array.for_all (fun c -> c > 0) count then
              for i = n - 1 downto 0 do
                let crit = List.filter (fun o -> count.(o) = 1) viol.(i) in
                if crit = [] then (
                  lits.(i) <- None;
                  List.iter (fun o -> count.(o) <- count.(o) - 1) viol.(i))
                else
                  match
                    List.find_opt
                      (fun rel ->
                        not
                          (List.exists (fun o -> F.holds rel others.(o).(i)) crit))
                      (widen sg.(i))
                  with
                  | Some rel ->
                      lits.(i) <- Some rel;
                      List.iter
                        (fun o ->
                          if F.holds rel others.(o).(i) then
                            count.(o) <- count.(o) - 1)
                        viol.(i)
                  | None -> ()
              done;
            List.concat
              (List.init n (fun i ->
                   match lits.(i) with Some rel -> [ (i, rel) ] | None -> []))
          in
          let cubes =
            List.fold_left
              (fun acc sg ->
                if List.exists (sat_cube sg) acc then acc else acc @ [ expand sg ])
              [] members
          in
          ( F.or_
              (List.map
                 (fun cube ->
                   F.and_ (List.map (fun (i, rel) -> F.atom polys.(i) rel) cube))
                 cubes),
            r ))
        classes
  | _ -> pw_group cells

(* a diagnostic, off by default: STOCHASTIC_HORN_GROUP_REFERENCE set makes
   [group_cells] call [group_cells_reference] (to time the two in one binary) *)
let group_reference = Sys.getenv_opt "STOCHASTIC_HORN_GROUP_REFERENCE" <> None

let rec group_cells ?(holes = []) (cells : (F.t * rat) list) : pw =
  if group_reference then group_cells_reference ~holes cells else group_cells_packed ~holes cells

and group_cells_packed ?(holes = []) (cells : (F.t * rat) list) : pw =
  let rec atoms_of = function
    | F.And l -> List.concat_map atoms_of l
    | F.True -> []
    | f -> [ f ]
  in
  let sign_vector f =
    List.map
      (function
        | F.Atom (p, F.Lt) -> Some (p, -1)
        | F.Atom (p, F.Eq) -> Some (p, 0)
        | F.Atom (p, F.Gt) -> Some (p, 1)
        | _ -> None)
      (atoms_of f)
  in
  let vectors = List.map (fun (f, _) -> sign_vector f) cells in
  let nholes = List.length holes in
  let vectors = vectors @ List.map sign_vector holes in
  let aligned =
    match vectors with
    | [] -> None
    | v0 :: _ ->
        let polys0 = List.map (Option.map fst) v0 in
        if
          List.for_all
            (fun v ->
              List.length v = List.length polys0
              && List.for_all2
                   (fun a b ->
                     match (a, b) with
                     | Some (p, _), Some q -> P.equal p q
                     | _ -> false)
                   v polys0)
            vectors
        then
          Some
            ( Array.of_list (List.map (fun o -> fst (Option.get o)) v0),
              List.map
                (fun v -> Array.of_list (List.map (fun o -> snd (Option.get o)) v))
                vectors )
        else None
  in
  match aligned with
  | Some (polys, signs)
    when !(simplify_pieces ()) && List.length cells + nholes > 1 ->
      timed "simplify"
        ~detail:(fun () ->
          Printf.sprintf "%d cells, %d holes, %d polynomials" (List.length cells) nholes
            (Array.length polys))
      @@ fun () ->
      let ncells = List.length cells in
      let hole_signs = List.filteri (fun i _ -> i >= ncells) signs in
      let signs = List.filteri (fun i _ -> i < ncells) signs in
      let cells = List.map2 (fun (_, r) sg -> (sg, r)) cells signs in
      (* classes of equal value, ordered by the position of their last
         member, each with its members in order.  Members are accumulated
         reversed: an append per cell was quadratic in the cells, and
         readings reach tens of thousands of cells. *)
      let classes =
        let acc =
          (* (value, members reversed, position of the last member) *)
          List.fold_left
            (fun acc (k, (sg, r)) ->
              let rec add = function
                | [] -> [ (r, [ sg ], k) ]
                | ((r', l, _) as c) :: rest ->
                    if rat_equal r r' then (r', sg :: l, k) :: rest
                    else c :: add rest
              in
              add acc)
            []
            (List.mapi (fun k c -> (k, c)) cells)
        in
        List.map
          (fun (r, l, _) -> (r, List.rev l))
          (List.stable_sort (fun (_, _, a) (_, _, b) -> Int.compare a b) acc)
      in
      List.map
        (fun (r, members) ->
          let others =
            Array.of_list
              (hole_signs
              @ List.concat_map
                  (fun (r', l) -> if rat_equal r r' then [] else l)
                  classes)
          in
          let no = Array.length others in
          (* a cube: (index of a basis polynomial, relation) list *)
          let sat_cube sg cube =
            List.for_all (fun (i, rel) -> F.holds rel sg.(i)) cube
          in
          let widen = function
            | -1 -> [ F.Le; F.Ne ]
            | 0 -> [ F.Le; F.Ge ]
            | _ -> [ F.Ge; F.Ne ]
          in
          (* [expand sg]: starting from the cube of [sg]'s exact signs, for
             i = n-1 down to 0, drop condition i if no cell of [others]
             satisfies the cube without it, else widen it to the first
             relation of [widen sg.(i)] that keeps every cell of [others]
             out, else keep it.  Assumes every vector has length n.  Returns
             the cube with its conditions in increasing index order.  If a
             cell of [others] has [sg]'s exact signs, no cube containing [sg]
             excludes it, and the exact cube is returned unchanged.

             Cost: O(|others| n) per cube.  [count.(o)] is the number of
             conditions of the current cube that others.(o) violates and
             [viol.(i)] the others violating condition i as first written
             (exact sign); condition i is still exact when it is reached,
             so the others that the cube without i (or widened at i) would
             admit are exactly those of [viol.(i)] with count 1 (that admit
             the widened relation): every other cell violates some
             condition of the current cube (an invariant: true of the exact
             cube when the guard below holds, and kept by every step), so
             one outside [viol.(i)] still violates another.  The same decisions as asking every
             other cell against every candidate cube, which cost
             O(|others| n^2) per cube. *)
          (* The sign vectors packed two bits per basis polynomial (sign + 2,
             so 1, 2 or 3), 31 to a word, so that the number of conditions of
             the exact cube that a cell violates -- the number of positions
             where its signs differ from [sg]'s -- is a popcount per word;
             and per basis polynomial the cells of [others] bucketed by their
             sign there, so that [viol.(i)] (the others whose sign at i
             differs from [sg]'s) is two buckets read in place instead of a
             list built per cube.  The decisions are those of the
             description below, made on the same sets; only the way the sets
             are enumerated changes.  Why: one reading of the minimising
             two-room controller had 97,285 cells over 122 basis polynomials,
             and building [count] and [viol] per expanded cube (a list cell
             per differing condition) took 62.6 s. *)
          (* every vector has the length of the class's own members (the
             cells of one decomposition); with no other cell the buckets are
             still one per basis polynomial, all empty *)
          let n0 =
            match members with
            | sg :: _ -> Array.length sg
            | [] -> if no > 0 then Array.length others.(0) else 0
          in
          let words = (n0 + 30) / 31 in
          let pack (sg : int array) =
            let a = Array.make (max words 1) 0 in
            Array.iteri
              (fun j s -> a.(j / 31) <- a.(j / 31) lor ((s + 2) lsl (2 * (j mod 31))))
              sg;
            a
          in
          let low = (* the low bit of every two-bit field of a word *)
            let m = ref 0 in
            for k = 0 to 30 do m := !m lor (1 lsl (2 * k)) done;
            !m
          in
          let packed = Array.map pack others in
          let differ pa pb =
            let c = ref 0 in
            for k = 0 to Array.length pa - 1 do
              let x = pa.(k) lxor pb.(k) in
              c := !c + Base.Int.popcount ((x lor (x lsr 1)) land low)
            done;
            !c
          in
          (* buckets.(i).(s + 1): the others with sign s at i, increasing *)
          let buckets =
            Array.init n0 (fun i ->
                let b = Array.make 3 [] in
                for o = no - 1 downto 0 do
                  let s = others.(o).(i) + 1 in
                  b.(s) <- o :: b.(s)
                done;
                Array.map Array.of_list b)
          in
          (* [expand sg]: starting from the cube of [sg]'s exact signs, for
             i = n-1 down to 0, drop condition i if no cell of [others]
             satisfies the cube without it, else widen it to the first
             relation of [widen sg.(i)] that keeps every cell of [others]
             out, else keep it.  Assumes every vector has length n.  Returns
             the cube with its conditions in increasing index order.  If a
             cell of [others] has [sg]'s exact signs, no cube containing [sg]
             excludes it, and the exact cube is returned unchanged.

             [count.(o)] is the number of conditions of the current cube
             that others.(o) violates and [viol i] the others violating
             condition i as first written (exact sign); condition i is still
             exact when it is reached, so the others that the cube without i
             (or widened at i) would admit are exactly those of [viol i]
             with count 1 (that admit the widened relation): every other
             cell violates some condition of the current cube (an invariant:
             true of the exact cube when the guard below holds, and kept by
             every step), so one outside [viol i] still violates another.
             The same decisions as asking every other cell against every
             candidate cube. *)
          let expand sg =
            let n = Array.length sg in
            let psg = pack sg in
            let count = Array.init no (fun o -> differ packed.(o) psg) in
            let viol_iter i f =
              let s = sg.(i) in
              for t = -1 to 1 do
                if t <> s then Array.iter f buckets.(i).(t + 1)
              done
            in
            let lits = Array.init n (fun i -> Some (F.rel_of_sign sg.(i))) in
            if Array.for_all (fun c -> c > 0) count then
              for i = n - 1 downto 0 do
                let crit = ref [] in
                viol_iter i (fun o -> if count.(o) = 1 then crit := o :: !crit);
                let crit = !crit in
                if crit = [] then (
                  lits.(i) <- None;
                  viol_iter i (fun o -> count.(o) <- count.(o) - 1))
                else
                  match
                    List.find_opt
                      (fun rel ->
                        not
                          (List.exists (fun o -> F.holds rel others.(o).(i)) crit))
                      (widen sg.(i))
                  with
                  | Some rel ->
                      lits.(i) <- Some rel;
                      viol_iter i (fun o ->
                          if F.holds rel others.(o).(i) then
                            count.(o) <- count.(o) - 1)
                  | None -> ()
              done;
            List.concat
              (List.init n (fun i ->
                   match lits.(i) with Some rel -> [ (i, rel) ] | None -> []))
          in
          let cubes =
            List.fold_left
              (fun acc sg ->
                if List.exists (sat_cube sg) acc then acc else acc @ [ expand sg ])
              [] members
          in
          ( F.or_
              (List.map
                 (fun cube ->
                   F.and_ (List.map (fun (i, rel) -> F.atom polys.(i) rel) cube))
                 cubes),
            r ))
        classes
  | _ -> pw_group cells

(* [read ~upper ~nd ~nv phi]: the upper (resp. lower) reading of [phi] as a
   function of the domain 0 .. nd-1: at each point, sup ({0} u T) (resp.
   inf ({1} u T)) of the set T of tau in [0, 1] (tau = variable [nd]) for
   which phi holds for some value of the variables nd+1 .. nv-1.  Computed
   on a decomposition adapted to phi /\ 0 <= tau <= 1: the projection of
   the cells where it holds onto (domain, tau), read per base cell of the
   domain -- exact, since the projection of a union of cells is a union of
   cells of the induced decomposition.  One piece per base cell. *)
let read_by_decomposition ~upper ~nd ~nv (phi : F.t) : pw =
  timed "read"
    ~detail:(fun () ->
      Printf.sprintf "%d of %d vars, %d chars" nd nv
        (String.length (F.to_string phi)))
  @@ fun () ->
  let tau = v nd in
  let phi = F.and_ [ phi; le zero tau; le tau one ] in
  let cad = Cad.Decomp.make nv (F.polys phi) in
  let cells =
    List.filter
      (fun (c : Cad.Decomp.cell) -> F.eval_at c.sample phi)
      (Cad.Decomp.leaves cad)
  in
  let proj = Cad.Decomp.projection cad nd cells in
  let path_of = function
    | None -> [||]
    | Some (c : Cad.Decomp.cell) -> c.path
  in
  let bases =
    if nd = 0 then [ None ]
    else List.map Option.some (at_depth cad.Cad.Decomp.cells nd)
  in
  (* the projection's slabs by base path, looked up in a table rather than
     by a search of the list per base cell (quadratic in the cells) *)
  let by_base = (* global-ok: local to one call *) Hashtbl.create 64 in
  List.iter
    (fun (b, sl) -> Hashtbl.replace by_base (Array.to_list (path_of b)) sl)
    proj;
  group_cells
    (List.map
       (fun base ->
         let formula =
           match base with None -> F.True | Some c -> c.Cad.Decomp.formula
         in
         let value =
           match Hashtbl.find_opt by_base (Array.to_list (path_of base)) with
           | None | Some [] -> rconst (if upper then Q.zero else Q.one)
           | Some slabs ->
               let b, _ =
                 if upper then Cad.Decomp.upper_reading slabs
                 else Cad.Decomp.lower_reading slabs
               in
               rat_of_bound nd b
         in
         (formula, value))
       bases)

(* [pieces_of_regions ~within regions]: a partition of [within] from
   [regions], a list of (formula, value) whose formulas together cover
   [within] (every point of [within] lies in one of them) and may overlap,
   each value being the function's value at every point of its region inside
   [within].  The pieces are the value classes: the union of a class's
   regions, minus the classes before it, inside [within]; the class with the
   most regions goes last and is written as [within] minus the others, which
   is the same set because the regions cover [within].  At a point of a
   piece the piece's value is the value of a region holding the point, so it
   is the function's value there; the pieces are disjoint by the
   subtraction and cover [within] because the regions do. *)
let pieces_of_regions ~within (regions : (F.t * rat) list) : pw =
  let groups =
    List.fold_left
      (fun acc (region, r) ->
        match List.partition (fun (r', _) -> rat_equal r r') acc with
        | [ (_, l) ], rest -> rest @ [ (r, l @ [ region ]) ]
        | _ -> acc @ [ (r, [ region ]) ])
      [] regions
  in
  match groups with
  | [] -> []
  | [ (r, _) ] -> [ (within, r) ]
  | _ ->
      let size (_, l) = List.length l in
      let largest =
        List.fold_left (fun m g -> if size g > size m then g else m)
          (List.hd groups) groups
      in
      let first =
        List.filter (fun (r, _) -> not (rat_equal r (fst largest))) groups
      in
      let earlier, pieces =
        List.fold_left
          (fun (earlier, out) (r, rs) ->
            let union = F.or_ rs in
            ( earlier @ [ union ],
              out @ [ (F.and_ (within :: union :: List.map F.not_ earlier), r) ]
            ))
          ([], []) first
      in
      pieces @ [ (F.and_ (within :: List.map F.not_ earlier), fst largest) ]

(* How [read_tau_linear] covers its domain; all four give the same
   function, with different pieces.  [`Decomposition]: the cells of a
   cylindrical decomposition adapted to every polynomial of B (see there).
   [`Relevant] (the default): above [relevant_above] members of B, the
   cells of a decomposition adapted to the members of B whose signs the
   reading asks, grown until no cell asks for another (see [by_cells]);
   otherwise as [`Decomposition].  [`Cells] and [`Signs]: regions found from
   sample points by satisfiability queries, single cells or sign
   conditions respectively ([by_samples]), falling back to
   [`Decomposition] when a region cannot be built.

   Why [`Relevant]: on a two-step gap problem with a linear density, B had
   42 polynomials over (x, z) and their decomposition made about 103,700
   cells in 43 s for one reading, which then did not finish; most of the 42
   are never asked, because a conjunction stops at its first false member,
   and the decomposition of those asked made that depth's 18 readings take
   1.6 s together.  The sample coverings need one satisfiability query per
   region, against the regions found so far, and on the same problem were
   slower than the full decomposition at the depth before (52 s against
   about 10 s), and their pieces, a value class minus the earlier ones,
   grew the formulas of the checks after them. *)
let domain_covering_key :
    [ `Decomposition | `Relevant | `Cells | `Signs ] ref Domain.DLS.key =
  Domain.DLS.new_key (fun () -> ref `Relevant)

let domain_covering () = Domain.DLS.get domain_covering_key

(* [`Relevant] decomposes for the polynomials asked only when B has more
   than this many members, and otherwise for all of B as [`Decomposition]
   does.  Below it the full decomposition is cheap (on the two-step gap
   problems with a linear density, readings with up to 32 members took
   about 10 s together at a depth, and the one with 42 did not finish), so
   the smaller one would only change the pieces' formulas -- the same
   function, other cubes -- and with them the later satisfiability checks,
   for no gain.  Property tests set it to 0 to exercise the smaller
   decomposition. *)
let relevant_above_key = Domain.DLS.new_key (fun () -> ref 32)
let relevant_above () = Domain.DLS.get relevant_above_key

(* Whether a reading of three or more state variables that [`Relevant] would
   decompose (more than [relevant_above] members of B) first covers its
   domain by sample points and single cells ([by_samples `Cells]), falling
   back to [`Relevant] when a region cannot be built; set from the MuCyc
   field [stochastic_horn_reading_by_models].  The same function either way
   (see [by_samples]).  Why: a reading of the strongest interpolant's bound
   over three variables had 174 members of B, lines of several directions,
   and the decomposition adapted to those asked had about 500 level-0 roots
   (333 s for three readings), while the reading takes one value per region.
   Two-variable readings keep [`Relevant]: there the sample coverings were
   measured slower than the decomposition (52 s against about 10 s at one
   depth of a gap problem). *)
let reading_by_models_key = Domain.DLS.new_key (fun () -> ref false)
let reading_by_models () = Domain.DLS.get reading_by_models_key

(* with [reading_by_models], whether the regions are sign conditions
   ([`Signs]) instead of single cells: a region is then every point where
   the polynomials asked at the sample have its signs, so one region per
   sign vector met instead of one per connected cell (one reading by cells
   made 7660 regions); the MuCyc field
   [stochastic_horn_reading_by_models_signs] *)
let reading_by_models_signs_key = Domain.DLS.new_key (fun () -> ref false)
let reading_by_models_signs () = Domain.DLS.get reading_by_models_signs_key

(* with [reading_by_models]: the fewest polynomials of B for which a reading
   over three or more variables that would be decomposed in full (B at most
   [relevant_above]) is read by sample points first; the MuCyc field
   [stochastic_horn_reading_by_models_min_polys].  Why: with a single
   search, a three-variable reading of 19 polynomials stayed in its full
   decomposition for more than 500 s on the minimising two-room controller. *)
let reading_by_models_min_polys_key = Domain.DLS.new_key (fun () -> ref max_int)
let reading_by_models_min_polys () = Domain.DLS.get reading_by_models_min_polys_key

(* With MuCyc's field [stochastic_horn_reading_max_cells] set to [Some m],
   the reading by cells of [read_tau_linear] gives up with [Unknown] once its
   decomposition has built more than m cells, instead of building on: the
   decomposition holds every cell (its sample and its formula) until the
   reading ends, and on a two-dimensional race with an inner draw one reading
   at the third depth built about 2.8 million cells and the run reached its
   6 GB memory cap within 70-120 s.  [Unknown] is the reading's ordinary
   "cannot decide": each caller handles it as an undecided question (a bound
   left at 1, a refinement that fails), so no answer depends on it; it is
   not [Decline], which would fall back to the full decomposition, larger
   still.  [None]: no bound. *)
(* With MuCyc's field [stochastic_horn_partial_cells], the reading by cells
   of [read_tau_linear] builds a partial decomposition: a cell below the top
   level whose reading the signs of the members of its own and lower levels
   already fix is not lifted further, and that reading is its cylinder's.
   Exact (the lemma in [read_tau_linear]'s header); it changes the cells,
   hence the pieces' formulas, never the function read.  Off by default. *)
let partial_cells_key = Domain.DLS.new_key (fun () -> ref false)
let partial_cells () = Domain.DLS.get partial_cells_key

let reading_max_cells_key = Domain.DLS.new_key (fun () -> ref None)
let reading_max_cells () = Domain.DLS.get reading_max_cells_key

(* whether that bound has been reported on stderr (once per domain) *)
let reading_cells_told_key = Domain.DLS.new_key (fun () -> ref false)

(* With MuCyc's field [stochastic_horn_reading_coords], the reading by cells
   of [read_tau_linear] over a plane (two domain variables) first lets
   [Cad.Decomp.plane_coords] choose the plane's coordinates: when it finds an
   invertible linear change z = U x under which the decomposition adapted to
   the reading's polynomials is estimated at under half the cost, the whole
   reading is done on the formula in z and its pieces are mapped back by U
   (see [read_tau_linear]).  [reading_coords_force], when set, is used in
   place of the choice at every plane reading (property tests). *)
(* With MuCyc's field [stochastic_horn_reading_coords_pairs], the reading by
   cells of [read_tau_linear] over three or more domain variables (adaptive
   or not) first lets [Cad.Decomp.pair_coords] choose a change of the first
   two coordinates to two linear forms shared by the reading's line
   polynomials, under the same rule and with the same mapping back as the
   plane's choice above. *)
let reading_coords_pairs_key = Domain.DLS.new_key (fun () -> ref false)
let reading_coords_pairs () = Domain.DLS.get reading_coords_pairs_key

let reading_coords_key = Domain.DLS.new_key (fun () -> ref false)
let reading_coords () = Domain.DLS.get reading_coords_key

let reading_coords_force_key :
    Cad.Decomp.coords option ref Domain.DLS.key =
  Domain.DLS.new_key (fun () -> ref None)

let reading_coords_force () = Domain.DLS.get reading_coords_force_key

(* whether a reading in other coordinates has been reported on stderr (once
   per domain) *)
let reading_coords_told_key = Domain.DLS.new_key (fun () -> ref false)

(* raised by the reading by cells when it chose other coordinates; caught by
   [read_tau_linear], which reads again in them *)
exception Recoordinate of Cad.Decomp.coords

(* [read_tau_linear ~upper ~nd phi]: the same function as
   [read_by_decomposition ~upper ~nd ~nv:(nd + 1) phi] when the value
   variable tau (variable [nd]) occurs in every atom of [phi] with degree at
   most 1 and no variable above it occurs; [None] otherwise, and also when a
   satisfiability query below is undecided (the caller then decomposes).
   Nothing is lifted in tau.

   The reading at one point.  Write each atom's polynomial as
   a(x) tau + b(x), and add the points tau = 0 and tau = 1 as the atoms
   tau and tau - 1.  Where a(x) <> 0 the atom changes sign only at
   c(x) = -b(x)/a(x).  For two atoms i, j let D_ij = a_i b_j - a_j b_i; then
     c_i - c_j = D_ij / (a_i a_j)     and     a_j c_i + b_j = D_ij / a_i,
   and D_0j = b_j, D_1j = a_j + b_j.  At a point x, the c_i with
   a_i(x) <> 0 that lie in [0, 1] cut [0, 1] into sections and open
   intervals; on each, every atom has one sign: at the section c_i the sign
   of D_ij a_i, on the interval just above c_i the sign of a_j times +1 if
   c_j <= c_i and -1 otherwise (no c_j lies inside the interval), or the
   sign of b_j when a_j = 0.  So the set T(x) of tau in [0, 1] where [phi]
   holds is a known union of these elements, and sup ({0} u T(x)) (resp.
   inf ({1} u T(x))) is c_k(x) for the end k of the highest (resp. lowest)
   element in T(x), or 0 (resp. 1) when T(x) is empty.

   The domain.  It is decomposed adapted to the tau-free polynomials of
   [phi] and every a_i, b_i and a_i + b_i -- not to the D_ij of two atoms,
   which is what the full decomposition's projection would add.  Atoms
   equal up to a rational factor are one point (so the bounds 0 <= tau and
   tau <= 1 are the points 0 and 1, never compared with them).  On a cell
   the tau-free atoms, the atoms with a_i = 0 and the atoms whose c_i lies
   outside [0, 1] have one truth value on all of [0, 1] (the last: the sign
   of a_i if c_i < 0, of -a_i if c_i > 1), and are replaced by it; the
   atoms left (the cell's relevant atoms) have a_i <> 0 and c_i in [0, 1]
   throughout the cell.  [at_point] computes k at a point of the cell from
   these cell-wide signs and the signs of D_ij for relevant i, j, asking for
   the latter only as the sort and the evaluation need them.  The
   computation is a function of the answers it receives and is correct at
   every point, so at every point x' of the cell where the D_ij asked have
   the signs they have at x it returns the same k and the reading at x' is
   c_k(x') (a_k <> 0 on the cell).  If nothing was asked at the cell's
   sample, the cell is one piece.  Otherwise the cell is covered by the
   regions (the cell and the asked sign conditions) of points found outside
   the earlier regions by a satisfiability query, until there is none:
   finitely many, since a region is a conjunction of sign conditions over
   finitely many D_ij and each new one contains a point outside the
   earlier ones.  The regions of a cell are disjoint already -- [at_point]
   is a decision tree over sign questions (the next question depends only
   on the answers so far), so two runs ask the same questions up to their
   first different answer and their regions disagree there -- and they are
   grouped by value, each group minus the earlier ones, which keeps the
   pieces a partition of the domain without relying on that argument.
   At every point the value is the one the full decomposition reads, since
   both compute sup ({0} u T(x)) (resp. inf) there; only the pieces'
   formulas differ.

   Only the polynomials asked.  The argument above needs sign-invariance on
   a cell only of the members of B whose signs the computation at the
   cell's sample asks (a conjunction stops at its first false member, a
   disjunction at its first true one, so many are never asked): at every
   point of the cell those have the sample's signs, so the computation asks
   the same questions and gets the same answers there.  With the covering
   [`Relevant] the domain is decomposed adapted to a subset P of B, starting
   empty; a cell whose computation asks the sign of a member of B that is
   not a product of the decomposition's basis members (and so not
   sign-invariant on the cell by construction) is not read, every such
   member joins P and the domain is decomposed again; when no cell asks
   one, every sign asked is cell-wide and the reading is exact as above.
   It stops after at most |B| rounds, each adding a member, and the last
   decomposition is at worst the one adapted to all of B.

   The partial decomposition (field [stochastic_horn_partial_cells];
   Collins and Hong, "Partial cylindrical algebraic decomposition for
   quantifier elimination", J. Symbolic Computation 12(3), 1991).  Let C be a
   cell of level v < nd - 1 of the decomposition and Z = C x R^(nd-1-v) its
   cylinder.  Every basis member of level <= v is sign-invariant on C and
   does not mention the variables above v, so it is sign-invariant on Z, and
   so is every polynomial that is a rational multiple of a product of such
   members.  Run the procedure on C with only those signs: an atom whose
   sign is not among them is left in place, and if one is still in the
   residual formula after the others have been substituted (a conjunction
   with a false member and a disjunction with a true one are decided
   whatever their other members are), or if choosing the point asks a sign
   not among them, C is lifted as usual.  Otherwise, at every x in Z the
   residual formula is the same and equivalent to phi(x, tau) on [0, 1], and
   every comparison of points asked has the same answer, so the procedure
   returns the same k at every x in Z, correctly at each; the reading on Z is
   c_k, and the piece is C's formula, which defines Z exactly (its atoms are
   members of levels <= v).  The cells without children still partition the
   domain, so the pieces do.  Exact; it changes the cells and the pieces'
   formulas, never the function.

   Why: the full decomposition lifts tau over every cell of the domain, and
   its projection holds every D_ij (they are the resultants in tau of the
   atoms' polynomials).  On a two-step gap problem whose budget quotients
   have degree 8 in x, one reading of (x, z, tau) with 13 atoms linear in tau
   did not finish in 300 s, nor did a decomposition of (x, z) adapted to
   the 105 D_ij, while one adapted to the tau-free polynomials took 1.7 s
   and this reading 2.3 s; a covering of the whole domain by regions of
   asked signs, without the cells, took 100 s on a smaller reading that the
   cells read in 0.2 s, because every tau-free atom's sign entered every
   region. *)
let read_tau_linear_in ~coords ~upper ~nd (phi : F.t) : pw option =
  let polys = Array.of_list (F.polys phi) in
  let exception Decline in
  let exception Undetermined in
  match
    Array.map
      (fun p ->
        if P.level p > nd then raise Decline
        else
          match P.coeffs_in nd p with
          | [||] | [| _ |] -> None
          | [| b; a |] -> Some (a, b)
          | _ -> raise Decline)
      polys
  with
  | exception Decline -> None
  | classes -> (
      timed "read_linear"
        ~detail:(fun () ->
          Printf.sprintf "%d vars, %d chars" nd (String.length (F.to_string phi)))
      @@ fun () ->
      (* [phi] with each atom's polynomial replaced by its index in [polys] *)
      let module I = struct
        type t =
          | True
          | False
          | Atom of int * F.rel
          | And of t list
          | Or of t list
          | Not of t
      end in
      let atom_id =
        let t = (* global-ok: local to one call *) Hashtbl.create 64 in
        Array.iteri (fun i p -> Hashtbl.replace t (P.to_string p) i) polys;
        fun p -> Hashtbl.find t (P.to_string p)
      in
      let rec index = function
        | F.True -> I.True
        | F.False -> I.False
        | F.Atom (p, rel) -> I.Atom (atom_id p, rel)
        | F.And l -> I.And (List.map index l)
        | F.Or l -> I.Or (List.map index l)
        | F.Not g -> I.Not (index g)
      in
      let iphi = index phi in
      let rec ieval sign = function
        | I.True -> true
        | I.False -> false
        | I.Atom (i, rel) -> F.holds rel (sign i)
        | I.And l -> List.for_all (ieval sign) l
        | I.Or l -> List.exists (ieval sign) l
        | I.Not g -> not (ieval sign g)
      in
      (* [isubst decide f]: [f] with every atom [decide] answers replaced by
         its truth value, simplified.  A conjunction stops at its first false
         member and a disjunction at its first true one, so [decide] is not
         asked about the members after it; the result is the same formula as
         substituting everywhere (a conjunction with a false member is false
         whatever the others are), only fewer signs are asked -- which is
         what makes the regions of [cover_by_samples] large. *)
      let rec isubst decide = function
        | I.Atom (i, rel) as f -> (
            match decide i with
            | Some s -> if F.holds rel s then I.True else I.False
            | None -> f)
        | I.And l ->
            let rec go acc = function
              | [] -> (
                  match List.rev acc with
                  | [] -> I.True
                  | [ f ] -> f
                  | l -> I.And l)
              | g :: rest -> (
                  match isubst decide g with
                  | I.False -> I.False
                  | I.True -> go acc rest
                  | g -> go (g :: acc) rest)
            in
            go [] l
        | I.Or l ->
            let rec go acc = function
              | [] -> (
                  match List.rev acc with
                  | [] -> I.False
                  | [ f ] -> f
                  | l -> I.Or l)
              | g :: rest -> (
                  match isubst decide g with
                  | I.True -> I.True
                  | I.False -> go acc rest
                  | g -> go (g :: acc) rest)
            in
            go [] l
        | I.Not g -> (
            match isubst decide g with
            | I.True -> I.False
            | I.False -> I.True
            | g -> I.Not g)
        | (I.True | I.False) as f -> f
      in
      let rec iatoms acc = function
        | I.Atom (i, _) -> if List.mem i acc then acc else i :: acc
        | I.And l | I.Or l -> List.fold_left iatoms acc l
        | I.Not g -> iatoms acc g
        | I.True | I.False -> acc
      in
      (* the points: one per linear polynomial up to a rational factor (its
         [P.normalize]d form), index 0 being tau and index 1 tau - 1; atom i
         linear in tau is [factor.(i)] (a sign) times the positive multiple
         of its point [point_of.(i)]'s polynomial, -1 for a tau-free atom.
         Atoms that differ by a factor share their root, so they are one
         point and are never compared with each other (the bounds
         0 <= tau <= 1 that [read] adds become the points 0 and 1). *)
      let point_of = Array.make (Array.length polys) (-1) in
      let factor = Array.make (Array.length polys) 1 in
      let point_tbl = (* global-ok: local to one call *) Hashtbl.create 16 in
      let normals = (* global-ok: local to one call *) ref [] in
      let point n =
        let key = P.to_string n in
        match Hashtbl.find_opt point_tbl key with
        | Some k -> k
        | None ->
            let k = List.length !normals in
            Hashtbl.replace point_tbl key k;
            normals := n :: !normals;
            k
      in
      ignore (point (v nd));
      ignore (point (P.sub (v nd) P.one));
      Array.iteri
        (fun i ab ->
          if Option.is_some ab then (
            point_of.(i) <- point (P.normalize polys.(i));
            factor.(i) <- Q.sign (P.lc_rat polys.(i))))
        classes;
      let pa =
        Array.of_list
          (List.rev_map
             (fun n ->
               match P.coeffs_in nd n with
               | [| b; a |] -> (a, b)
               | _ -> invalid_arg "read_tau_linear: a point not linear in tau")
             !normals)
      in
      let np = Array.length pa in
      (* the comparisons with 0 and 1, D_0j = b_j and D_1j = a_j + b_j, are
         decided per cell like a_j.  Not those with a constant threshold
         such as tau >= 3/10: on a depth-4 reading of a two-step gap problem
         adding them to the decomposition made it 3.5 times slower (10133
         cells against 4273) and spared no satisfiability call *)
      let known_pair i j = i <= 1 || j <= 1 in
      let dpoly =
        Array.init np (fun i ->
            Array.init np (fun j ->
                lazy
                  (let ai, bi = pa.(i) and aj, bj = pa.(j) in
                   P.sub (P.mul ai bj) (P.mul aj bi))))
      in
      (* the polynomials whose signs are constant on a cell: the tau-free
         atoms' (known.(i) for atom i), each point's a, b and a + b (as
         D_0j and D_1j) *)
      let known =
        Array.mapi (fun i ab -> if Option.is_none ab then polys.(i) else P.one) classes
      in
      let ka = Array.map fst pa in
      let kd =
        List.concat
          (List.init np (fun i ->
               List.filter_map
                 (fun j ->
                   if i < j && known_pair i j then
                     Some ((i, j), Lazy.force dpoly.(i).(j))
                   else None)
                 (List.init np Fun.id)))
      in
      let base_polys =
        let acc = (* global-ok: local to one call *) ref [] in
        let add p =
          if not (P.is_const p) then
            let p = P.normalize p in
            if not (List.exists (P.equal p) !acc) then acc := p :: !acc
        in
        Array.iter add known;
        Array.iter add ka;
        List.iter (fun (_, d) -> add d) kd;
        List.rev !acc
      in
      let value_of k =
        let a, b = pa.(k) in
        rat_norm { num = P.neg b; den = a }
      in
      let sign_at m p =
        match p with
        | P.C q -> Q.sign q
        | P.P _ -> timed "read_linear_sign" (fun () -> Ran.sign_at m p)
      in
      (* The procedure of the lemma above, given its sign oracles:
         [free_sign i] the sign of the tau-free atom i, [sa j] of a_j,
         [dknown i j] of D_ij for i < j where i or j is the point 0 or 1, and
         [dfree i j] of D_ij for i < j two other points.  [residual] replaces
         every atom whose truth value on all of [0, 1] follows from the first
         three (tau-free; a_j = 0; c_j outside [0, 1]) by that value and
         returns the formula left, whose atoms have a_j <> 0 and c_j in
         [0, 1], with their points; [choose] returns the point k whose c_k is
         the reading.  Each asks only what it needs, in an order fixed by the
         answers so far (a decision tree over sign questions). *)
      let residual ?(guard = fun _ f -> f ()) ~free_sign ~sa ~dknown () =
        (* the signs of D_0j = b_j and D_1j = a_j + b_j *)
        let d0 j = if j = 0 then 0 else dknown 0 j
        and d1 j = if j = 1 then 0 else if j = 0 then -dknown 0 1 else dknown 1 j in
        (* the sign of c_j - 0 and of c_j - 1, for a_j nonzero *)
        let vs0 j = -d0 j * sa j and vs1 j = -d1 j * sa j in
        let phi_c =
          isubst
            (fun i ->
              guard i @@ fun () ->
              match point_of.(i) with
              | -1 -> Some (free_sign i)
              | j ->
                  let f = factor.(i) in
                  if sa j = 0 then Some (f * d0 j)
                  else if vs0 j < 0 then Some (f * sa j)
                  else if vs1 j > 0 then Some (-f * sa j)
                  else None)
            iphi
        in
        let relevant =
          List.sort_uniq Int.compare
            (List.map (fun i -> point_of.(i)) (iatoms [] phi_c))
        in
        (phi_c, relevant)
      in
      let choose ~sa ~dknown ~dfree (phi_c, relevant) =
        (* the sign of D_ij, antisymmetric *)
        let rec dsign i j =
          if i = j then 0
          else if i > j then -dsign j i
          else if known_pair i j then dknown i j
          else dfree i j
        in
        (* the sign of c_i - c_j *)
        let cmp_pt i j = dsign i j * sa i * sa j in
        (* the distinct points, increasing; among equal points the first
           in index order (so 0 and 1 stay as themselves) *)
        let pts =
          List.stable_sort cmp_pt (0 :: 1 :: List.filter (fun j -> j > 1) relevant)
        in
        let rec dedup = function
          | a :: b :: rest ->
              if cmp_pt a b = 0 then dedup (a :: rest) else a :: dedup (b :: rest)
          | l -> l
        in
        let pts = Array.of_list (dedup pts) in
        let npts = Array.length pts in
        (* the sign of atom i on the section at point p ([`Sec p]) or on
           the open interval just above it ([`Above p]); every atom left
           in [phi_c] is linear in tau with a_j <> 0 *)
        let atom_sign where i =
          let j = point_of.(i) in
          factor.(i)
          *
          match where with
          | `Sec p -> dsign p j * sa p
          | `Above p -> sa j * if cmp_pt j p <= 0 then 1 else -1
        in
        let holds where = ieval (atom_sign where) phi_c in
        (* the elements of [0, 1] in increasing order, each with the
           index of its upper end *)
        let elements =
          List.concat
            (List.init npts (fun k ->
                 if k + 1 < npts then
                   [ (`Sec pts.(k), pts.(k)); (`Above pts.(k), pts.(k + 1)) ]
                 else [ (`Sec pts.(k), pts.(k)) ]))
        in
        if upper then
          (* the supremum: the upper end of the highest element in T *)
          match List.find_opt (fun (w, _) -> holds w) (List.rev elements) with
          | Some (_, top) -> top
          | None -> 0
        else
          (* the infimum: the lower end of the lowest element in T *)
          match List.find_opt (fun (w, _) -> holds w) elements with
          | Some ((`Sec p | `Above p), _) -> p
          | None -> 1
      in
      (* [by_cells ~adaptive polys]: the reading over the cells of a
         decomposition of the domain adapted to [polys] ([base_polys], or
         with [adaptive] a subset of it); see the header.  [`Done None] when
         a satisfiability query is undecided.  With [adaptive], a cell whose
         reading needs the sign of a polynomial of [B] that is not
         sign-invariant on it by construction (it is not a product of basis
         members) is not read, and the answer is [`More ps], [polys] with
         every such polynomial added. *)
      let by_cells ~adaptive polys =
        (if coords && (not adaptive) && nd = 2 && polys <> [] then
           match !(reading_coords_force ()) with
           | Some k -> raise (Recoordinate k)
           | None ->
               if !(reading_coords ()) then
                 match
                   timed "read_linear_coords" (fun () ->
                       Cad.Decomp.plane_coords polys)
                 with
                 | Some k -> raise (Recoordinate k)
                 | None -> ());
        (if coords && nd >= 3 && polys <> [] && !(reading_coords_pairs ()) then
           match
             timed "read_linear_coords_pairs" (fun () ->
                 Cad.Decomp.pair_coords nd polys)
           with
           | Some k -> raise (Recoordinate k)
           | None -> ());
        let missing = (* global-ok: local to one call *) ref [] in
        (* A cell's formula is the conjunction, level by level in basis order,
           of the sign of every basis member at the cell, and every
           polynomial the decomposition was adapted to is a rational multiple
           of a product of basis members (the basis is a coprime basis of their
           square-free parts and contents); so a constant-sign polynomial reads
           its sign there instead of at the (often algebraic) sample point.
           [where p]: [p]'s factors as (position in that order, multiplicity),
           and the sign of the remaining constant; [None] when [p] does not
           factor so (then the sample is used). *)
        let reader members =
        let where p =
          if P.is_const p then None
          else
            let rest = (* global-ok: local to one call *) ref p in
            let factors =
              List.concat
                (List.mapi
                   (fun k q ->
                     let e = (* global-ok: local to one call *) ref 0 in
                     (try
                        while P.level q <= P.level !rest do
                          rest := P.div_exact !rest q;
                          incr e
                        done
                      with P.Not_divisible -> ());
                     if !e > 0 then [ (k, !e) ] else [])
                   members)
            in
            match !rest with
            | P.C c -> Some (factors, Q.sign c)
            | P.P _ -> None
        in
        let wknown = Array.map where known and wa = Array.map where ka in
        let wd = (* global-ok: local to one call *) Hashtbl.create 64 in
        List.iter (fun (ij, d) -> Hashtbl.replace wd ij (where d, d)) kd;
        (* one cell: [`One r] when its reading is r throughout, or
           [`Split pieces] *)
        let read_cell ~partial (formula, sample) =
          timed (if partial then "read_linear_cell_partial" else "read_linear_cell") @@ fun () ->
          let vector =
            let rec atoms acc = function
              | F.And l -> List.fold_left atoms acc l
              | F.Atom (_, rel) ->
                  (match rel with F.Lt -> -1 | F.Eq -> 0 | _ -> 1) :: acc
              | _ -> acc
            in
            Array.of_list (List.rev (atoms [] formula))
          in
          let constant_sign w p =
            match w with
            | Some (factors, c)
              when List.for_all (fun (k, _) -> k < Array.length vector) factors
              ->
                List.fold_left
                  (fun acc (k, e) ->
                    let s = vector.(k) in
                    acc * if e mod 2 = 0 then s * s else s)
                  c factors
            | _ when partial -> raise Undetermined
            | _ ->
                (if adaptive && nd > 0 then
                   let n = P.normalize p in
                   if
                     not
                       (List.exists (P.equal n) polys
                       || List.exists (P.equal n) !missing)
                   then missing := n :: !missing);
                sign_at sample p
          in
          let missing_before = !missing in
          let memo tbl w p i =
            match tbl.(i) with
            | Some s -> s
            | None ->
                let s = constant_sign w.(i) p.(i) in
                tbl.(i) <- Some s;
                s
          in
          let m_known = Array.make (Array.length known) None
          and m_a = Array.make np None
          and m_d = (* global-ok: local to one call *) Hashtbl.create 64 in
          let free_sign i = memo m_known wknown known i in
          let sa i = memo m_a wa ka i in
          (* the sign of D_ij for i < j and a pair with a constant point *)
          let dknown i j =
            match Hashtbl.find_opt m_d (i, j) with
            | Some s -> s
            | None ->
                let w, d = Hashtbl.find wd (i, j) in
                let s = constant_sign w d in
                Hashtbl.replace m_d (i, j) s;
                s
          in
          let res =
            if not partial then residual ~free_sign ~sa ~dknown ()
            else
              (* an atom whose sign is not fixed below this level is left in
                 the residual; if it is still there after the others have
                 been substituted, the cylinder's reading is not fixed *)
              let unfixed = (* global-ok: local to one call *) ref [] in
              let guard i f =
                try f () with Undetermined -> unfixed := i :: !unfixed; None
              in
              let ((phi_c, _) as res) =
                residual ~guard ~free_sign ~sa ~dknown ()
              in
              if List.exists (fun i -> List.mem i !unfixed) (iatoms [] phi_c)
              then raise Undetermined;
              res
          in
          let at_point (m : Ran.t array) =
            let asked = (* global-ok: local to one call *) ref [] in
            let dmemo = (* global-ok: local to one call *) Hashtbl.create 16 in
            let dfree i j =
              match Hashtbl.find_opt dmemo (i, j) with
              | Some s -> s
              | None ->
                  let p = Lazy.force dpoly.(i).(j) in
                  if partial then (
                    let s = constant_sign (where p) p in
                    Hashtbl.replace dmemo (i, j) s;
                    s)
                  else
                  let s = sign_at m p in
                  Hashtbl.replace dmemo (i, j) s;
                  if not (P.is_const p) then asked := (p, s) :: !asked;
                  s
            in
            let k = choose ~sa ~dknown ~dfree res in
            (k, List.rev_map (fun (p, s) -> F.atom p (F.rel_of_sign s)) !asked)
          in
          match at_point sample with
          | k, [] -> `One (value_of k)
          | k, _ when !missing != missing_before ->
              (* this round is discarded: no covering *)
              `One (value_of k)
          | k, asked ->
              let rec cover acc =
                let outside =
                  F.and_ (formula :: List.map (fun (r, _) -> F.not_ r) acc)
                in
                match sat_at "read_cover" ~nvars:nd outside with
                | S.Unsat -> List.rev acc
                | S.Sat m ->
                    let k, asked = at_point m in
                    cover ((F.and_ asked, value_of k) :: acc)
                | exception S.Unknown _ -> raise Decline
              in
              let regions = cover [ (F.and_ asked, value_of k) ] in
              `Split (pieces_of_regions ~within:formula regions)
        in
          read_cell
        in
        (* The partial decomposition (field [stochastic_horn_partial_cells]):
           a cell below the top level whose reading is fixed by the signs of
           the members of its own and lower levels is not lifted, and its
           reading holds on its whole cylinder (see the header); [pruned]
           keeps those readings by the cell's path. *)
        let pruned = (* global-ok: local to one call *) Hashtbl.create 64 in
        let reader_memo = (* global-ok: local to one call *) ref None in
        let prune =
          if !(partial_cells ()) && nd > 1 then
            Some
              (fun basis ->
                let rd = reader (List.concat (Array.to_list basis)) in
                reader_memo := Some rd;
                fun ~level:_ ~path formula sample ->
                  match rd ~partial:true (formula, sample) with
                  | r ->
                      count "reading_cell_pruned";
                      Hashtbl.replace pruned (Array.to_list path) r;
                      true
                  | exception Undetermined -> false)
          else None
        in
        let cad =
          if nd = 0 || polys = [] then None
          else
            Some
              (timed "read_linear_cells"
                 ~detail:(fun () ->
                   Printf.sprintf "%d polynomials" (List.length polys))
                 (fun () ->
                   (match Sys.getenv_opt "STOCHASTIC_HORN_DUMP_READ" with
                   | Some k
                     when List.length polys
                          >= Option.value ~default:20 (int_of_string_opt k) ->
                       prerr_endline
                         (Printf.sprintf
                            "[stochastic-horn read-dump] %d vars, %d polynomials:\n  %s\n  formula: %s"
                            nd (List.length polys)
                            (String.concat "\n  " (List.map P.to_string polys))
                            (F.to_string phi))
                   | _ -> ());
                   (match !(reading_max_cells ()) with
                   | None -> Cad.Decomp.make ?prune nd polys
                   | Some m -> (
                       try Cad.Decomp.make ?prune ~max_cells:m nd polys
                       with Cad.Decomp.Too_many_cells ->
                         count "reading_too_many_cells";
                         let told = Domain.DLS.get reading_cells_told_key in
                         if not !told then (
                           told := true;
                           prerr_endline
                             (Printf.sprintf
                                "note: stochastic horn: a reading's \
                                 decomposition passed %d cells; left \
                                 undecided"
                                m));
                         raise
                           (Unknown
                              (Printf.sprintf
                                 "a reading's decomposition over %d cells" m))))))
        in
        let cells =
          match cad with
          | None -> [ (F.True, Array.make nd (Ran.of_q Q.zero), [||]) ]
          | Some cad ->
              List.map
                (fun (c : Cad.Decomp.cell) -> (c.formula, c.sample, c.path))
                (Cad.Decomp.leaves cad)
        in
        let read_cell =
          match (!reader_memo, cad) with
          | Some rd, _ -> rd ~partial:false
          | None, None -> reader [] ~partial:false
          | None, Some cad ->
              reader (List.concat (Array.to_list cad.Cad.Decomp.basis)) ~partial:false
        in
        let read_leaf (formula, sample, path) =
          if Array.length sample < nd then
            (formula, Hashtbl.find pruned (Array.to_list path))
          else (formula, read_cell (formula, sample))
        in
        match List.map read_leaf cells with
        | exception Decline -> `Done None
        | _ when !missing <> [] -> `More (polys @ List.rev !missing)
        | read ->
            let whole =
              List.filter_map
                (function f, `One r -> Some (f, r) | _, `Split _ -> None)
                read
            in
            let holes =
              List.filter_map
                (function f, `Split _ -> Some f | _, `One _ -> None)
                read
            in
            let split =
              List.concat_map
                (function _, `Split ps -> ps | _, `One _ -> [])
                read
            in
            `Done (Some (group_cells ~holes whole @ split))
      in
      let rec adaptively polys =
        match by_cells ~adaptive:true polys with
        | `Done r -> r
        | `More polys -> adaptively polys
      in
      let by_cells () =
        match by_cells ~adaptive:false base_polys with
        | `Done r -> r
        | `More _ -> assert false
      in
      (* [by_samples ()]: the reading over a covering of the domain by
         regions found from sample points, with no decomposition of the
         domain.  At a point m every sign the procedure needs is asked at m
         (the tau-free atoms', the a_j, the D_ij, in the order [residual]
         and [choose] ask them, so an atom a conjunction or disjunction no
         longer needs is never asked); the region of m is the set where
         every polynomial asked has the sign it has at m ([Signs]), or the
         single cell around m on which every one of them is sign-invariant
         ([Cells]: the model-based projection [mbp] of that conjunction at
         m, which implies it and holds at m).  On the region the procedure
         asks the same questions, gets the same answers and returns the same
         k, and it is correct at every point, so the reading there is c_k
         (a_k <> 0, its sign having been asked).  The next point is a model
         of the negation of the regions so far, until there is none; this
         terminates, since there are finitely many regions of either kind
         (sign conditions over the finitely many polynomials of [B] and the
         D_ij; [mbp]'s finite image for each of finitely many conjunctions),
         and each new one holds at a point outside the earlier ones, so none
         repeats.  Regions of different points may overlap (both readings
         are then the reading there), so the pieces are the value classes of
         the regions, each minus the earlier ones ([pieces_of_regions]).
         Raises [Decline] when a satisfiability query is undecided or a
         cell cannot be built exactly; the caller then reads by cells. *)
      let by_samples kind =
        timed "read_linear_cover"
          ~detail:(fun () -> Printf.sprintf "%d polynomials" (List.length base_polys))
        @@ fun () ->
        let at_sample (m : Ran.t array) =
          let asked = (* global-ok: local to one call *) ref [] in
          let record p s = if not (P.is_const p) then asked := (p, s) :: !asked in
          let memo_arr tbl ps i =
            match tbl.(i) with
            | Some s -> s
            | None ->
                let s = sign_at m ps.(i) in
                tbl.(i) <- Some s;
                record ps.(i) s;
                s
          in
          let m_known = Array.make (Array.length known) None
          and m_a = Array.make np None
          and m_d = (* global-ok: local to one call *) Hashtbl.create 64 in
          let free_sign i = memo_arr m_known known i and sa j = memo_arr m_a ka j in
          let d i j =
            match Hashtbl.find_opt m_d (i, j) with
            | Some s -> s
            | None ->
                let p = Lazy.force dpoly.(i).(j) in
                let s = sign_at m p in
                Hashtbl.replace m_d (i, j) s;
                record p s;
                s
          in
          let res = residual ~free_sign ~sa ~dknown:d () in
          let k = choose ~sa ~dknown:d ~dfree:d res in
          (k, List.rev !asked)
        in
        let region_of m asked =
          let signs =
            F.and_ (List.map (fun (p, s) -> F.atom p (F.rel_of_sign s)) asked)
          in
          match (kind, asked) with
          | _, [] -> F.True
          | `Signs, _ -> signs
          | `Cells, _ -> (
              match mbp ~nkeep:nd signs m with
              | cell when !(Cad.LazardCell.certified ()) -> cell
              | _ -> raise Decline
              | exception
                  ( Ran.Degenerate | Ran.Nullified
                  | Cad.LazardCell.Zero_requirement _ ) ->
                  raise Decline)
        in
        (* with [cover_incremental], the queries of one covering are asked of
           one incremental session that receives the negation of each new
           region; round k's query is the same conjunction either way *)
        let session = (* global-ok: local to one call *) ref None in
        let rec loop acc m =
          let k, asked = at_sample m in
          let region = region_of m asked in
          let acc = (region, value_of k) :: acc in
          match
            if !(cover_incremental ()) then (
              Cad.Stats.check ();
              tick ();
              let t =
                match !session with
                | Some t ->
                    Cad.NraSat.incr_add t (F.not_ region);
                    t
                | None ->
                    let t = Cad.NraSat.incr_create ~nvars:nd (F.not_ region) in
                    session := Some t;
                    t
              in
              timed "sat_read_cover_incr" (fun () -> Cad.NraSat.incr_check t))
            else
              sat_at "read_cover" ~nvars:nd
                (F.and_ (List.map (fun (r, _) -> F.not_ r) acc))
          with
          | S.Unsat -> List.rev acc
          | S.Sat m -> loop acc m
          | exception S.Unknown _ -> raise Decline
        in
        pieces_of_regions ~within:F.True
          (loop [] (Array.make nd (Ran.of_q Q.zero)))
      in
      (* with [reading_by_models]: a reading whose decomposition passes the
         cell bound ([stochastic_horn_reading_max_cells]) is read by sample
         points instead of being left undecided (the same function; see
         [by_samples]); only that refusal is caught, recognised by the text
         the bound's [Unknown] carries *)
      let or_models (f : unit -> pw option) =
        if not (!(reading_by_models ()) && nd > 0) then f ()
        else
          try f ()
          with Unknown r as e
            when String.length r >= 30
                 && String.sub r 0 30 = "a reading's decomposition over" -> (
            count "reading_too_many_by_models";
            match by_samples (if !(reading_by_models_signs ()) then `Signs else `Cells) with
            | pieces -> Some pieces
            | exception Decline -> raise e)
      in
      match !(domain_covering ()) with
      | (`Signs | `Cells) as kind when nd > 0 -> (
          match by_samples kind with
          | pieces -> Some pieces
          | exception Decline -> by_cells ())
      | `Relevant when nd > 0 && List.length base_polys > !(relevant_above ()) -> (
          let relevant () =
            or_models (fun () ->
            timed "read_linear_relevant"
              ~detail:(fun () ->
                Printf.sprintf "%d polynomials" (List.length base_polys))
              (fun () -> adaptively []))
          in
          (* see [reading_by_models] *)
          if !(reading_by_models ()) && nd >= 3 then
            match by_samples (if !(reading_by_models_signs ()) then `Signs else `Cells) with
            | pieces -> Some pieces
            | exception Decline -> relevant ()
          else relevant ())
      | _
        when !(reading_by_models ()) && nd >= 3
             && List.length base_polys >= !(reading_by_models_min_polys ()) -> (
          match by_samples (if !(reading_by_models_signs ()) then `Signs else `Cells) with
          | pieces -> Some pieces
          | exception Decline -> or_models by_cells)
      | _ -> or_models by_cells)

(* [read_tau_linear ~upper ~nd phi]: [read_tau_linear_in]'s reading, in the
   coordinates the reading by cells chose when it chose other ones.
   Exact: with x = D z and z = U x the chosen change (D and U linear and
   each the other's inverse, the value variable and those above it not
   moved), phi'(z, tau) = phi(D z, tau) has T'(z) = T(D z) at every z, so
   its reading R' is R' (z) = R (D z).  Each piece (psi', r') of phi''s
   reading becomes (psi' (U x), r' (U x)): the pieces' guards still
   partition the domain (preimages of a partition under the bijection U),
   and on psi' (U x), R (x) = R (D (U x)) = R' (U x) = r' (U x).  The
   second reading is asked not to choose again. *)
let read_tau_linear ~upper ~nd (phi : F.t) : pw option =
  match read_tau_linear_in ~coords:true ~upper ~nd phi with
  | r -> r
  | exception Recoordinate k -> (
      let n = Array.length k.Cad.Decomp.down in
      let down w = if w < n then k.Cad.Decomp.down.(w) else v w in
      let up w = if w < n then k.Cad.Decomp.up.(w) else v w in
      count "read_linear_recoordinated";
      (let told = Domain.DLS.get reading_coords_told_key in
       if not !told then (
         told := true;
         prerr_endline
           (Printf.sprintf
              "note: stochastic horn: a plane reading in coordinates z0 = %s, \
               z1 = %s"
              (P.to_string k.Cad.Decomp.up.(0))
              (P.to_string k.Cad.Decomp.up.(1)))));
      match
        read_tau_linear_in ~coords:false ~upper ~nd (subst_formula down phi)
      with
      | None -> None
      | Some pieces ->
          Some
            (List.map
               (fun (psi, (r : rat)) ->
                 ( subst_formula up psi,
                   rat_norm
                     { num = subst_poly up r.num; den = subst_poly up r.den } ))
               pieces))

(* see [read]; false makes every reading decompose (property tests compare
   the two) *)
let linear_reading_key = Domain.DLS.new_key (fun () -> ref true)
let linear_reading () = Domain.DLS.get linear_reading_key

(* [read ~upper ~nd ~nv phi]: [read_by_decomposition]'s function; by
   [read_tau_linear] when there is no variable above the value variable and
   the value variable occurs linearly in every atom, which is exact (see
   there), and by the full decomposition otherwise.  The two may cut the
   domain into different pieces; the function is the same. *)
let read_direct ~upper ~nd ~nv (phi : F.t) : pw =
  match
    if !(linear_reading ()) && nv = nd + 1 then
      read_tau_linear ~upper ~nd (F.and_ [ phi; le zero (v nd); le (v nd) one ])
    else None
  with
  | Some f -> f
  | None -> read_by_decomposition ~upper ~nd ~nv phi

(* ---------- readings in the coordinates a formula depends on ---------- *)

(* [monomials p]: [p] as a list of (exponents, coefficient), the exponents
   an association list from variable to a positive power *)
let rec monomials (p : P.t) : ((int * int) list * Q.t) list =
  match p with
  | P.C q -> if Q.equal q Q.zero then [] else [ ([], q) ]
  | P.P (w, cs) ->
      List.concat
        (List.mapi
           (fun e c ->
             List.map
               (fun (m, q) -> ((if e = 0 then m else (w, e) :: m), q))
               (monomials c))
           (Array.to_list cs))

(* [rref rows ~ncols]: the reduced row echelon form of the rational matrix
   [rows] (fresh arrays; the input is not changed) and its pivot columns,
   in increasing order *)
let rref (rows : Q.t array list) ~ncols : Q.t array list * int list =
  let m = Array.of_list (List.map Array.copy rows) in
  let nr = Array.length m in
  let pivots = (* global-ok: local to one call *) ref [] in
  let r = (* global-ok: local to one call *) ref 0 in
  for c = 0 to ncols - 1 do
    if !r < nr then
      match
        List.find_opt
          (fun i -> not (Q.equal m.(i).(c) Q.zero))
          (List.init (nr - !r) (fun i -> i + !r))
      with
      | None -> ()
      | Some i ->
          let t = m.(i) in
          m.(i) <- m.(!r);
          m.(!r) <- t;
          let inv = Q.inv m.(!r).(c) in
          m.(!r) <- Array.map (fun q -> Q.mul q inv) m.(!r);
          for i' = 0 to nr - 1 do
            if i' <> !r && not (Q.equal m.(i').(c) Q.zero) then
              let f = m.(i').(c) in
              m.(i') <- Array.mapi (fun j q -> Q.sub q (Q.mul f m.(!r).(j))) m.(i')
          done;
          pivots := c :: !pivots;
          incr r
  done;
  (Array.to_list (Array.sub m 0 !r), List.rev !pivots)

(* [invariant_directions ~nd polys]: a basis of the directions d in Q^nd
   (over the variables 0 .. nd-1; the variables above are not moved) along
   which every polynomial of [polys] is constant, i.e. the d with
   sum_i d_i dp/dx_i = 0 identically for every p -- linear equations in d,
   one per polynomial and monomial of the derivatives.  A polynomial whose
   derivative along d vanishes identically is constant on every line in
   direction d. *)
let invariant_directions ~nd (polys : P.t list) : Q.t array list =
  let rows = (* global-ok: local to one call *) Hashtbl.create 64 in
  List.iteri
    (fun pi p ->
      for i = 0 to nd - 1 do
        List.iter
          (fun (m, q) ->
            let key =
              ( pi,
                String.concat ","
                  (List.map (fun (a, b) -> Printf.sprintf "%d^%d" a b) m) )
            in
            let row =
              match Hashtbl.find_opt rows key with
              | Some r -> r
              | None ->
                  let r = Array.make nd Q.zero in
                  Hashtbl.replace rows key r;
                  r
            in
            row.(i) <- Q.add row.(i) q)
          (monomials (P.deriv i p))
      done)
    polys;
  let eqs, pivots = rref (Hashtbl.fold (fun _ r acc -> r :: acc) rows []) ~ncols:nd in
  let eqs = Array.of_list eqs and pivots = Array.of_list pivots in
  (* the null space: one vector per free column f, d_f = 1 and each pivot
     column's entry the negated entry of its row at f *)
  List.filter_map
    (fun f ->
      if Array.exists (Int.equal f) pivots then None
      else
        let d = Array.make nd Q.zero in
        d.(f) <- Q.one;
        Array.iteri (fun k pc -> d.(pc) <- Q.neg eqs.(k).(f)) pivots;
        Some d)
    (List.init nd Fun.id)

(* Whether [read_split] reads a disjunction disjunct by disjunct (see
   there); off unless STOCHASTIC_HORN_READ_SPLIT is set (property tests set
   it). *)
let read_split_on_key =
  Domain.DLS.new_key (fun () ->
      ref (Sys.getenv_opt "STOCHASTIC_HORN_READ_SPLIT" <> None))

let read_split_on () = Domain.DLS.get read_split_on_key

(* The most disjuncts [read_split] reads one at a time; above it the
   formula is read whole (a fold of [pw_max] over many disjuncts multiplies
   pieces). *)
let split_max = 64

(* Whether [read] first reduces a formula to the coordinates it depends on
   (see [read]); false reads every formula in the domain's own coordinates
   (property tests compare the two, and STOCHASTIC_HORN_NO_REDUCE turns it
   off for a same-binary control). *)
let reduce_reading_key =
  Domain.DLS.new_key (fun () ->
      ref (Sys.getenv_opt "STOCHASTIC_HORN_NO_REDUCE" = None))

let reduce_reading () = Domain.DLS.get reduce_reading_key

(* [read ~upper ~nd ~nv phi]: [read_by_decomposition]'s function; by
   [read_tau_linear] when there is no variable above the value variable and
   the value variable occurs linearly in every atom, which is exact (see
   there), and by the full decomposition otherwise.  The two may cut the
   domain into different pieces; the function is the same.

   Reduced coordinates.  When every polynomial of [phi] is constant along a
   direction space K of the domain (r = dim K >= 1; [invariant_directions]),
   [phi] depends on the domain point x only through the k = nd - r
   coordinates of x's class modulo K, and the reading is done there.  With a
   basis of K in reduced row echelon form, pivot columns S and rows kb_j
   (kb_j at S_l is 1 for l = j and 0 otherwise), every x has the point
   x' = x - sum_j x_{S_j} kb_j of its class with x'_S = 0, and phi(x, tau)
   holds iff phi(x', tau) does; so phi is read as the formula q over the
   coordinates outside S (phi with x_S := 0, renumbered), and each piece
   (psi(w), r(w)) of q's reading gives the piece (psi(L x), r(L x)) of phi's,
   with L_i x = x_i - sum_j x_{S_j} kb_j(i) for i outside S.  The function is
   the same at every point (U(x) = U_q(L x) = U_q(x'_{not S}) and phi's
   T(x) = T(x')), and the pieces still partition the domain (preimages of a
   partition under the map L); only the pieces' formulas differ.
   Why: a predicate application's bound is the callee's bound composed with
   its arguments, so below two draws the bound of P(x + 1/2 + u/4, y + v) is
   a formula over (x, y, u, v) whose 24 polynomials, cubic in v, are
   polynomials in x + u/4 and y + v alone; the decomposition of the 4-space
   adapted to them did not finish in 290 s (1 run), while their
   decomposition in the 2 coordinates is the callee's own size. *)
(* The fewest variables (a reading's domain variables; an integral's
   variables, the drawn one included) at which [read] and [integrate]
   restructure a formula -- reduced coordinates, cases on a pin, piecewise
   integration.  Below it they decompose the formula as it is.  All three
   are exact either way; the gate decides only the pieces' formulas and the
   cost.  Why 3: on the one-variable gap problems (readings over (x, z),
   integrals over (x, z)) the whole decomposition is cheap, and the
   restructured pieces -- formulas in substituted linear forms, a pinned
   hyperplane and its complement, sums of the pieces' integrals -- made the
   budgets' violation checks more numerous and dearer (one run: 17,971
   disjunct queries, 42 s, against 21,840, 74 s; the search took 1.5 times
   as long, 3 runs a side), while the walls they were built for were
   decompositions over 3 to 5 variables.  STOCHASTIC_HORN_RESTRUCTURE_MIN_VARS
   sets it (0: always). *)
let restructure_min_vars_key =
  Domain.DLS.new_key (fun () ->
      ref
        (match
           Option.bind
             (Sys.getenv_opt "STOCHASTIC_HORN_RESTRUCTURE_MIN_VARS")
             int_of_string_opt
         with
        | Some k -> k
        | None -> 3))

let restructure_min_vars_ref () = Domain.DLS.get restructure_min_vars_key

(* the gate for one restructuring: STOCHASTIC_HORN_MIN_VARS_<NAME> (REDUCE,
   PIN, INT) overrides the common one (a diagnostic) *)
let restructure_min_vars ?which () =
  match
    Option.bind which (fun w ->
        Option.bind (Sys.getenv_opt ("STOCHASTIC_HORN_MIN_VARS_" ^ w))
          int_of_string_opt)
  with
  | Some k -> k
  | None -> !(restructure_min_vars_ref ())

(* [reduce_coords ~nd polys]: where every polynomial of [polys] (over the
   variables 0 .. nd-1 and variables above them, which are not moved) is
   constant along a direction space K of the first nd variables with
   r = dim K >= 1 and k = nd - r >= 1, [Some (k, down, up)]: [down] maps a
   variable to its polynomial in the reduced coordinates (the first nd to
   the k kept ones or to 0, the variables from nd on shifted down by r) and
   [up] maps the k reduced coordinates back to linear forms of the first nd
   variables (and the shifted ones back), so that p(x, t) = (down p)(L x, t)
   for every p of [polys], with L x = x - sum_j x_{S_j} kb_j read on the kept
   coordinates (see [read]).  [None] when no such direction exists. *)
let reduce_coords ~nd (polys : P.t list) =
  if (not !(reduce_reading ())) || nd < 2 then None
  else
    match invariant_directions ~nd polys with
    | [] -> None
    | ks ->
        let kb, s = rref ks ~ncols:nd in
        let kb = Array.of_list kb and s = Array.of_list s in
        let r = Array.length s in
        let in_s i = Array.exists (Int.equal i) s in
        let keep = List.filter (fun i -> not (in_s i)) (List.init nd Fun.id) in
        let k = List.length keep in
        let pos = Array.make nd (-1) in
        List.iteri (fun l i -> pos.(i) <- l) keep;
        let down w =
          if w < nd then if in_s w then zero else v pos.(w) else v (w - r)
        in
        let lin i =
          Array.fold_left
            (fun acc j ->
              let c = kb.(j).(i) in
              if Q.equal c Q.zero then acc else P.sub acc (P.scale c (v s.(j))))
            (v i)
            (Array.init r Fun.id)
        in
        let keep_a = Array.of_list keep in
        let up w = if w < k then lin keep_a.(w) else v (w + r) in
        if k = 0 then None else Some (k, down, up)

(* [find_pin ~nd phi]: an atom x_i = c (c rational, i < nd) occurring
   anywhere in [phi], as (i, c) *)
let find_pin ~nd (phi : F.t) =
  let exception Found of int * Q.t in
  let rec go = function
    | F.And fs | F.Or fs -> List.iter go fs
    | F.Not f -> go f
    | F.Atom (p, F.Eq) -> (
        match P.vars p with
        | [ i ] when i < nd && P.degree i p = 1 -> (
            match P.coeffs_in i p with
            | [| P.C b; P.C a |] -> raise (Found (i, Q.div (Q.neg b) a))
            | _ -> ())
        | _ -> ())
    | _ -> ()
  in
  match go phi with () -> None | exception Found (i, c) -> Some (i, c)

(* [pin_false i c phi]: [phi] with every atom that says x_i = c (its
   polynomial a rational multiple of x_i - c) replaced by false: [phi]'s
   truth value wherever x_i <> c *)
let pin_false i c (phi : F.t) =
  let target = P.normalize (P.sub (v i) (qc c)) in
  let rec go = function
    | F.And fs -> F.and_ (List.map go fs)
    | F.Or fs -> F.or_ (List.map go fs)
    | F.Not f -> F.not_ (go f)
    | F.Atom (p, F.Eq) as a ->
        if P.equal (P.normalize p) target then F.False else a
    | f -> f
  in
  go phi

let rec read ~upper ~nd ~nv (phi : F.t) : pw =
  match
    if nd < 2 || nd < restructure_min_vars ~which:"PIN" () || nv <> nd + 1
       || Sys.getenv_opt "STOCHASTIC_HORN_NO_PIN_SPLIT" <> None
    then None
    else find_pin ~nd phi
  with
  | Some (i, c) ->
      (* By cases on the hyperplane x_i = c, which a pinned cap (a query at
         a point) puts into the formulas read below it.  On the hyperplane,
         phi(x, tau) is phi with x_i := c, read over the other nd - 1
         variables; off it every atom x_i = c is false, so phi is
         [pin_false i c phi] there.  The pieces of the two readings, cut by
         the hyperplane and its complement, partition the domain and give the
         reading at every point, so the function is [read]'s.  Why: a
         query at (0, 0) of a system with three more draw and choice
         variables made the weakest interpolant of a cap pinned at x = y = 0
         a formula over five variables whose decomposition, adapted to the
         pins and the pinned part's polynomials at once, was killed at 6 GB
         (1 run); on the hyperplane the pinned part has three variables, and
         off it the pinned conjunct is false. *)
      timed "read_pin_split" (fun () -> ());
      let on_plane = cmp (v i) F.Eq (qc c) in
      let down w = if w = i then qc c else if w > i then v (w - 1) else v w in
      let up w = if w >= i then v (w + 1) else v w in
      let on =
        List.map
          (fun (psi, (r : rat)) ->
            ( F.and_ [ on_plane; subst_formula up psi ],
              rat_norm { num = subst_poly up r.num; den = subst_poly up r.den } ))
          (read ~upper ~nd:(nd - 1) ~nv:nd (subst_formula down phi))
      in
      let off =
        List.map
          (fun (psi, r) -> (F.and_ [ F.not_ on_plane; psi ], r))
          (read ~upper ~nd ~nv (pin_false i c phi))
      in
      List.filter
        (fun (psi, _) -> satisfiable ~site:"pin_split" ~nvars:nd psi)
        (on @ off)
  | None -> read_unpinned ~upper ~nd ~nv phi

and read_unpinned ~upper ~nd ~nv (phi : F.t) : pw =
  let reduced =
    if nv <> nd + 1 || nd < restructure_min_vars ~which:"REDUCE" () then None
    else
      let polys = F.polys phi in
      if List.exists (fun p -> P.level p > nd) polys then None
      else
        match reduce_coords ~nd polys with
        | None -> None
        | Some (k, down, up) -> Some (k, subst_formula down phi, up)
  in
  match reduced with
  | None -> read_split ~upper ~nd ~nv phi
  | Some (k, q, up) ->
      timed "read_reduced"
        ~detail:(fun () -> Printf.sprintf "%d of %d vars" k nd)
        (fun () -> ());
      List.map
        (fun (psi, (r : rat)) ->
          ( subst_formula up psi,
            rat_norm { num = subst_poly up r.num; den = subst_poly up r.den } ))
        (read_split ~upper ~nd:k ~nv:(k + 1) q)

(* [read_split ~upper ~nd ~nv phi]: [read_direct]'s function, read one
   disjunct at a time where [phi] is a disjunction (possibly under a
   conjunction with formulas that are not: their conjunction is distributed
   over the disjuncts).  Exact: with T(x) the value variable's set of [phi]
   at x and T_i(x) that of the i-th disjunct, T(x) is the union of the
   T_i(x), so sup ({0} u T(x)) = max_i sup ({0} u T_i(x)) and
   inf ({1} u T(x)) = min_i inf ({1} u T_i(x)); the pieces are combined by
   [pw_max] (resp. [pw_min]), whose pieces are products of the disjuncts'
   pieces kept where satisfiable.
   Why: a decomposition of the whole formula's domain is adapted to every
   polynomial of every disjunct at once, and its projection relates each
   disjunct's polynomials to the others' (resultants of polynomials from
   pieces whose guards are disjoint), whose roots are the algebraic sample
   points the lifting then works over.  On a two-step race with a linear
   density the witnesses' union at a draw over (x, y, u) had 24 polynomials
   in its reduced 2 coordinates, whose decomposition gave 170 univariate
   projection polynomials of degree up to 9 and did not finish in 180 s;
   each disjunct alone has a handful of polynomials of the callee's own
   degree.  Off unless STOCHASTIC_HORN_READ_SPLIT is set: its pieces, the
   satisfiable products of the disjuncts' pieces with comparisons between
   their values, made later checks dearer on two-step gap problems (one
   answered in 106 s whole was not answered in 300 s split, 1 run each) and
   put sector bounds at roots of those comparisons into the integrals. *)
and read_split ~upper ~nd ~nv (phi : F.t) : pw =
  let disjuncts =
    if (not !(read_split_on ())) || nd < 1 then None
    else
      match phi with
      | F.Or ds when List.length ds >= 2 && List.length ds <= split_max -> Some ds
      | F.And l -> (
          match List.partition (function F.Or _ -> true | _ -> false) l with
          | [ F.Or ds ], rest
            when List.length ds >= 2 && List.length ds <= split_max ->
              Some (List.map (fun d -> F.and_ (d :: rest)) ds)
          | _ -> None)
      | _ -> None
  in
  match disjuncts with
  | None -> read_direct ~upper ~nd ~nv phi
  | Some ds ->
      timed "read_split" (fun () -> ());
      let combine = if upper then pw_max ~nvars:nd else pw_min ~nvars:nd in
      let init = [ (F.True, rconst (if upper then Q.zero else Q.one)) ] in
      List.fold_left (fun acc d -> combine acc (read ~upper ~nd ~nv d)) init ds

(* Upper readings of bound formulas, per domain, keyed by the formula and
   the number [nd] of its domain variables (the value variable being [nd]):
   [note_reading chi ~nd f] records that [f] is the upper reading of [chi]
   (the function [read ~upper:true ~nd ~nv:(nd + 1) chi] computes, possibly
   cut into other pieces) and [known_reading] looks one up.  Exact: a reading
   is a function of the formula alone, so a recorded one stays true for the
   rest of the run and across solves.  Why: the domination test of
   [strengthen] compares two formulas by their readings, piece by piece over
   the state, when both are known -- the weakest interpolant of a cap that
   was read anyway or that the budget split wrote from a partition -- instead
   of asking inclusion over (state, tau).  The table is emptied when it holds
   [bound_reading_limit] entries, which bounds its memory. *)
let bound_reading_key : pw FormulaTbl.t Domain.DLS.key =
  Domain.DLS.new_key (fun () -> FormulaTbl.create 256)

let bound_reading_limit = 5_000

let note_reading chi ~nd (f : pw) =
  let tbl = Domain.DLS.get bound_reading_key in
  if FormulaTbl.length tbl >= bound_reading_limit then FormulaTbl.reset tbl;
  FormulaTbl.replace tbl (chi, nd) f

let known_reading chi ~nd =
  FormulaTbl.find_opt (Domain.DLS.get bound_reading_key) (chi, nd)

(* Readings that [read] itself computed, kept apart from the others: a
   reading recorded from a cap's construction ([graph_reading]) is the same
   function but cut into raw pieces (a complement of a disjunction, guards
   on denominators) that [read] would have merged and simplified, and taken
   into the bound's partition it made every later budget split and its
   emptiness tests heavier (on a gap problem with uniform noise depth 3 went
   from 4 s to more than 280 s).  So only the domination test of [strengthen]
   uses the recorded readings, and every computation with a bound's
   partition goes through [read]. *)
let read_memo_key : pw FormulaTbl.t Domain.DLS.key =
  Domain.DLS.new_key (fun () -> FormulaTbl.create 256)

let upper_reading ~nd chi =
  let tbl = Domain.DLS.get read_memo_key in
  match FormulaTbl.find_opt tbl (chi, nd) with
  | Some f ->
      timed "reading_memo" ignore;
      f
  | None ->
      let f = read ~upper:true ~nd ~nv:(nd + 1) chi in
      if FormulaTbl.length tbl >= bound_reading_limit then FormulaTbl.reset tbl;
      FormulaTbl.replace tbl (chi, nd) f;
      note_reading chi ~nd f;
      f

(* Lower readings of caps, per domain, keyed like [bound_reading]: a cap whose
   lower reading is known without reading it -- the cap a randomized
   quantifier read anyway, the budget [split] writes from a partition -- so
   that its weakest interpolant gets a known upper reading ([weakest_itp]).
   Exact for the same reason as [bound_reading]. *)
let cap_reading_key : pw FormulaTbl.t Domain.DLS.key =
  Domain.DLS.new_key (fun () -> FormulaTbl.create 256)

let note_cap_reading q ~n (f : pw) =
  let tbl = Domain.DLS.get cap_reading_key in
  if FormulaTbl.length tbl >= bound_reading_limit then FormulaTbl.reset tbl;
  FormulaTbl.replace tbl (q, n) f

let known_cap_reading q ~n =
  FormulaTbl.find_opt (Domain.DLS.get cap_reading_key) (q, n)

(* [pw_group_compact f]: [f]'s pieces merged by value, as [pw_group] does,
   each class written either as the disjunction of its members' formulas or
   as the negation of the disjunction of every other piece's formula,
   whichever has fewer nodes.  Assumes [f] is a partition of the whole space
   (pairwise disjoint formulas whose union is everything); then the two
   writings denote the same set, so the function is [f]'s.  Classes come in
   the order of their first member.  Why: a split's recorded reading has one
   piece per product and a piece "outside every product" written as the
   complement of their union; merged with the other pieces of value 1 it
   made one piece of 24,845 atom occurrences, and a single emptiness query
   on a product with it did not finish (1 run). *)
let pw_group_compact (f : pw) : pw =
  let rec nodes = function
    | F.True | F.False | F.Atom _ -> 1
    | F.And l | F.Or l -> List.fold_left (fun a g -> a + nodes g) 1 l
    | F.Not g -> 1 + nodes g
  in
  let classes =
    List.fold_left
      (fun acc (phi, r) ->
        if List.exists (fun (r', _) -> rat_equal r r') acc then
          List.map (fun ((r', l) as c) -> if rat_equal r r' then (r', phi :: l) else c) acc
        else acc @ [ (r, [ phi ]) ])
      [] f
  in
  List.map
    (fun (r, members) ->
      let members = List.rev members in
      let union = F.or_ members in
      let others =
        List.concat_map (fun (r', l) -> if rat_equal r r' then [] else List.rev l) classes
      in
      let complement = F.not_ (F.or_ others) in
      ((if nodes complement < nodes union then complement else union), r))
    classes

(* [cap_lower_reading q ~n]: the lower reading of the cap [q] over a domain of
   [n] variables -- [read ~upper:false ~nd:n ~nv:(n + 1) q]'s function.  With
   the environment variable STOCHASTIC_HORN_KNOWN_CAP set (an experiment, off
   by default), a reading recorded for [q] ([known_cap_reading]: the one the
   budget [split] writes from the partitions it builds the cap from, or one
   [read] computed earlier) is returned instead of reading [q] again.  The
   same function, so every check that uses it decides the same way; its
   pieces may differ (a split's are the raw products of the partitions'
   pieces, which [read] would have merged), so later formulas built from it
   differ.  Why: on the two-room system with a minimum controller the
   weakest interpolant of a split cap of 142 disjuncts (465 kB, 161
   polynomials over 3 variables) was read again by decomposition and did not
   finish in 480 s (1 run), although its reading was known by construction;
   with the recorded reading taken as it is, the next budget split's
   products with its ~143 raw pieces became the wall (1693 emptiness checks,
   382 s, 1 run). *)
let known_cap_on =
  (* global-ok: read once from the environment (an experiment switch) *)
  Sys.getenv_opt "STOCHASTIC_HORN_KNOWN_CAP" <> None

let cap_lower_reading q ~n =
  match known_cap_reading q ~n with
  | Some f when known_cap_on ->
      timed "known_cap_used" ignore;
      (* pieces of equal value merged, each class written compactly
         ([pw_group_compact]; the recorded reading is a partition of the whole
         space): the split records one piece per product of partitions and
         per side of its activity test, many with the same value (U, or 1
         outside), and the next budget split multiplies every piece of the
         cap with four partitions *)
      pw_group_compact f
  | _ -> read ~upper:false ~nd:n ~nv:(n + 1) q

(* [graph_reading phi r]: the lower reading, on the part of the domain where
   [phi] holds, of phi /\ tau * den = num (r = num / den), as pieces:
   inf ({1} u {tau in [0, 1] : tau den = num}) is r where den <> 0 and
   0 <= r <= 1, and 1 where den <> 0 and r is outside [0, 1]; where den = 0
   every tau satisfies the equation when num = 0 (reading 0) and none does
   otherwise (reading 1).  Pieces whose formula folds to false are left out;
   every piece's value has a nonzero denominator on it. *)
let graph_reading phi (r : rat) : pw =
  let nz = F.atom r.den F.Ne in
  let inside = F.and_ [ rat_cmp r F.Ge (rconst Q.zero); rat_cmp r F.Le (rconst Q.one) ] in
  List.filter
    (fun (f, _) -> match f with F.False -> false | _ -> true)
    [
      (F.and_ [ phi; nz; inside ], r);
      (F.and_ [ phi; nz; F.not_ inside ], rconst Q.one);
      (F.and_ [ phi; F.atom r.den F.Eq; F.atom r.num F.Eq ], rconst Q.zero);
      (F.and_ [ phi; F.atom r.den F.Eq; F.atom r.num F.Ne ], rconst Q.one);
    ]

(* [pw_leq ~nvars a b]: whether a <= b at every point, for [a] and [b]
   partitions of the same domain of [nvars] variables (each covering the
   domain, as a reading does): no product of a piece of [a] and a piece of
   [b] has a point where a's value exceeds b's.  The comparison atom is valid
   on the product because each piece's denominator is nonzero on its own
   formula.  An undecided product counts as a point ([satisfiable] answers
   true), so [true] is only answered when it holds. *)
let pw_leq ~nvars (a : pw) (b : pw) =
  List.for_all
    (fun (phi, r) ->
      List.for_all
        (fun (psi, s) ->
          rat_equal r s
          || not
               (satisfiable ~site:"dominated" ~nvars
                  (F.and_ [ phi; psi; rat_cmp r F.Gt s ])))
        b)
    a

(* [integrate ~n r f]: the function x |-> integral over z in [lo, hi] of
   f(x, z) * density(z) dz, for [f] a partition of the domain (x, z) (z =
   variable n).  On a decomposition of (x, z) adapted to the pieces'
   formulas and denominators and to z = lo, z = hi, every sector over a base
   cell of x lies inside or outside [lo, hi] and inside one piece, so the
   integral over the base cell is the sum over the sectors inside of the
   exact integral of the piece between the sector's boundaries (sections
   have measure zero).  Refuses ([Unknown]) a piece that is not polynomial
   in z (a denominator mentioning z: the integral can leave the
   semialgebraic functions) and a boundary at a root of degree > 1 in z
   that remains after the polynomials are split into their irreducible
   factors (see [integrate_whole]).
   With [cancel_density] on, a piece whose denominator mentions z is first
   multiplied by the density and divided by the greatest common divisor of
   the product and the denominator (exact polynomial division): the same
   function wherever the piece is defined, so the same integral; it is
   refused only when the reduced denominator still mentions z. *)
let cancel_density_key = Domain.DLS.new_key (fun () -> ref false)
let cancel_density () = Domain.DLS.get cancel_density_key

(* With [bracket_width] set to [Some w] (MuCyc's field
   [stochastic_horn_bracket]), a sector boundary that is an irrational root of
   a polynomial in z alone -- a constant algebraic number xi, where two pieces
   of the integrand cross -- no longer refuses when the caller says which side
   of the integral it needs ([~side]).  xi's isolating interval [r1, r2] is
   narrowed to width at most w (and to exclude the sector's sample point); the
   piece is integrated up to r1 (or from r2), and on [r1, r2] the integrand is
   replaced by 1 for an upper bound and 0 for a lower bound.  Sound because
   every integrand the search integrates takes values in [0, 1] and the
   density is nonnegative on its support: the upper result exceeds the exact
   integral by at most twice the density's mass on [r1, r2], the lower result
   is below it by at most that much -- provided the stand-in lies in the
   sector's fibre at every point of the base cell, not only at its sample,
   which the integration checks when the sector's other end depends on x
   (and splits the cell, or refuses, where it does not hold).  A boundary
   depending on x is refused as before. *)
let bracket_width_key = Domain.DLS.new_key (fun () -> ref None)
let bracket_width () = Domain.DLS.get bracket_width_key

(* With [nonpoly_bound] on (MuCyc's field [stochastic_horn_nonpoly_bound]),
   a sector on which the integrand's piece has the drawn variable z in its
   denominator -- whose exact integral can be a logarithm, outside the
   semialgebraic functions -- no longer refuses when the caller says which
   side of the integral it needs ([~side]).  On such a sector S over a base
   cell C, with r = num/den the piece and mu the density:
   - if d r/d z has one sign on S (the numerator of the derivative,
     num_z den - num den_z, is >= 0 on S, or <= 0, checked on S's defining
     formula), r is monotone on each fibre of S, so its supremum (for an
     upper bound) or infimum (for a lower bound) over the fibre is its value
     at one end b(x) of the fibre; when b is the root of a polynomial linear
     in z and den(x, b(x)) is nonzero on all of C, that value r(x, b(x)) is
     a rational function of x, and the integral of r mu over the fibre is
     bounded by r(x, b(x)) times the density's mass on the fibre;
   - otherwise it is bounded by the mass (upper) or by 0 (lower).
   Sound because the density is nonnegative on its support and every
   integrand the search integrates takes values in [0, 1].  With
   [nonpoly_split] k > 1 and both ends of the sector roots linear in z, the
   fibre is cut into k parts of equal length, each bounded at its own end
   in the same way (r is monotone on each part as on the whole, and an
   interior cut point lies where den is nonzero); the parts' bounds add up.
   Each part's value has its own denominator, so the sum's degree grows with
   k.  Not exact; tried only after the exact integration refused, so inputs
   where it never refuses get the integral they had.  The switches
   ([nonpoly_bound_key], [nonpoly_split_key]) are defined beside [mbp],
   which also reads the first. *)

(* a diagnostic, off unless STOCHASTIC_HORN_NONPOLY_TRACE is set: one line
   per sector bounded by [nonpoly_bound], saying which bound it took *)
let nonpoly_trace = Sys.getenv_opt "STOCHASTIC_HORN_NONPOLY_TRACE" <> None

let nonpoly_note what =
  if nonpoly_trace then prerr_endline ("[stochastic-horn nonpoly] " ^ what)

(* the refusal on a piece with z in its denominator *)
let nonpoly_msg =
  "an integrand not polynomial in the drawn variable (the closure assumption \
   fails)"

(* the refusal [integrate_whole] retries with the polynomials factored *)
let algebraic_bound_msg =
  "an integration bound at a root of degree > 1 (algebraic pieces are not \
   built)"

(* a diagnostic, off unless STOCHASTIC_HORN_FACTOR_TRACE is set: one line
   per polynomial of degree > 1 in the drawn variable that [integrate_whole]
   tries to factor, saying whether it was split *)
let factor_trace = Sys.getenv_opt "STOCHASTIC_HORN_FACTOR_TRACE" <> None

(* Integrals already computed in this solve, keyed by (side, n, the draw, the
   integrand); [integrate_whole] is a function of these and of the solve's
   settings ([cancel_density], [bracket_width], [cell_impl]), which are fixed
   from the start of [solve_qfl], where the table is emptied.  Exact: a hit
   returns the partition the same call computed before.  Why: on the
   minimising two-room controller one integral of a 180 kB integrand was
   computed five times in one run (3.6 s each).  Emptied at 2,000 entries,
   which bounds its memory. *)
module IntegralMemo = Hashtbl.Make (struct
  type t = int * int * rnd * pw

  let equal = Stdlib.( = )
  let hash = Hashtbl.hash_param 100 1000
end)

(* whether an integral is computed in two-form coordinates (the MuCyc field
   [stochastic_horn_integrate_coords_pairs]; see [integrate_whole_compute]) *)
let integrate_coords_pairs_key = Domain.DLS.new_key (fun () -> ref false)
let integrate_coords_pairs () = Domain.DLS.get integrate_coords_pairs_key

let integral_memo_key = Domain.DLS.new_key (fun () -> IntegralMemo.create 64)

(* whether an integral whose polynomials are all linear is computed over the
   faces of a hyperplane arrangement instead of a cylindrical decomposition
   (the MuCyc field [stochastic_horn_integrate_linear_cells]; see
   [integrate_linear_cells]) *)
let integrate_linear_cells_key = Domain.DLS.new_key (fun () -> ref false)
let integrate_linear_cells_flag () = Domain.DLS.get integrate_linear_cells_key

(* [integrate_linear_cells ~n r f]: the integral over the drawn variable
   z = x_n of [f] times the density, as [integrate_whole_gen] computes it,
   when every polynomial of [f]'s formulas and denominators has total degree
   at most one, no denominator mentions z, and every variable is at most n;
   [None] otherwise or when the arrangement is too large (the caller then
   uses the decomposition).

   Procedure.  Each polynomial p mentioning z reads p = c z + q(x) with c a
   nonzero rational, so its zero in z is the affine function
   rho_p = -q / c, and p's sign at (x, z) is sign(c) sign(z - rho_p(x)).
   The planes are the x-only polynomials and the nonconstant differences
   rho_p - rho_q of every two roots, the ends lo and hi of the draw's
   interval counted as roots.  On a face C of their arrangement every x-only
   polynomial has one sign and the roots have one order with ties, so the
   open intervals between consecutive distinct roots correspond across C and
   on each of them every polynomial of [f] keeps its sign: each piece's
   formula has one truth value there, read at the face's rational point and
   the interval's midpoint.  The integral over C is then, for x in C, the sum
   over the intervals inside (lo, hi) of A(x, rho_b(x)) - A(x, rho_a(x)),
   with A the antiderivative in z of the interval's piece times the density,
   a rational function valid on all of C (its denominator is the piece's,
   an x-only polynomial of one sign on C, checked nonzero at the point; the
   roots themselves have measure zero).  The faces partition the space, so
   the cells handed to [group_cells] (one sign vector over the same planes
   per face) are a partition, sign-invariant for the planes as that function
   requires.  The result is the same function as the decomposition's, on a
   coarser partition: on the integration it replaces (four variables, 38
   linear polynomials) the decomposition had 1,386,613 leaf cells, the
   arrangement in the three remaining variables 24 planes and 443 regions.
   Sectors of one piece that follow each other are integrated as one, since
   the antiderivative's differences add up exactly. *)
let integrate_linear_cells ~n (r : rnd) (f : pw) : pw option =
  let z = v n in
  let mentions_z p = List.mem n (P.vars p) in
  let polys =
    List.filter
      (fun p -> not (P.is_const p))
      (List.concat_map (fun (phi, rt) -> rt.den :: F.polys phi) f
      @ [ P.sub z (qc r.lo); P.sub z (qc r.hi) ])
  in
  let module A = Cad.Arrangement in
  let affs = List.map (A.of_poly (n + 1)) polys in
  if
    List.exists Option.is_none affs
    || List.exists (fun (_, rt) -> mentions_z rt.den || P.level rt.num > n) f
    || P.level r.density > n
  then None
  else
    let affs = List.map Option.get affs in
    (* roots in z: (rho as a form over x, the polynomial c z + q) *)
    let roots =
      List.fold_left
        (fun acc ((h : A.aff), p) ->
          let c = h.a.(n) in
          if Q.sign c = 0 then acc
          else
            let rho =
              { A.a = Array.init n (fun i -> Q.neg (Q.div h.a.(i) c)); k = Q.neg (Q.div h.k c) }
            in
            if List.exists (fun (rho', _) -> A.equal rho rho') acc then acc
            else acc @ [ (rho, p) ])
        [] (List.combine affs polys)
    in
    let planes =
      let add acc h =
        match A.normalize h with
        | Some h when not (List.exists (A.equal h) acc) -> acc @ [ h ]
        | _ -> acc
      in
      let xonly =
        List.fold_left
          (fun acc (h : A.aff) ->
            if Q.sign h.a.(n) <> 0 then acc
            else add acc { A.a = Array.sub h.a 0 n; k = h.k })
          [] affs
      in
      let rec pairs acc = function
        | [] -> acc
        | (ra, _) :: rest ->
            pairs
              (List.fold_left
                 (fun acc (rb, _) -> add acc (A.add ra (A.scale Q.minus_one rb)))
                 acc rest)
              rest
      in
      pairs xonly roots
    in
    match timed "integrate_linear_faces" (fun () -> A.faces ~n planes) with
    | exception A.Too_large ->
        count "integrate_linear_too_large";
        None
    | faces ->
        let exception Declined in
        let density = Cad.RootTerm.of_poly (n + 1) r.density in
        let at_root q = Cad.RootTerm.At_root { q; var = n; index = 0 } in
        let plane_polys = List.map A.to_poly planes in
        (try
           let cells =
             List.map
               (fun (signs, s) ->
                 (* the roots at the face's point, sorted, ties merged (a
                    tie at the point is a tie on the whole face) *)
                 let vals =
                   List.sort_uniq
                     (fun (a, _) (b, _) -> Q.compare a b)
                     (List.map (fun (rho, p) -> (A.eval rho s, p)) roots)
                 in
                 let inside =
                   List.filter (fun (x, _) -> Q.geq x r.lo && Q.leq x r.hi) vals
                 in
                 let piece_at zm =
                   let env w = if w < n then s.(w) else zm in
                   let rec go = function
                     | [] -> raise (Unknown "a point outside every piece")
                     | (phi, rt) :: rest -> if F.eval_q env phi then rt else go rest
                   in
                   go f
                 in
                 (* maximal runs of consecutive intervals in one piece *)
                 let rec runs acc = function
                   | (a, pa) :: ((b, _) :: _ as rest) -> (
                       let rt = piece_at (Q.div (Q.add a b) (Q.of_int 2)) in
                       match acc with
                       | (pa', _, rt') :: acc' when rt' == rt -> runs ((pa', rest, rt) :: acc') rest
                       | _ -> runs ((pa, rest, rt) :: acc) rest)
                   | _ -> List.rev acc
                 in
                 let total =
                   List.fold_left
                     (fun acc (plo, rest, (rt : rat)) ->
                       let phi_hi = snd (List.hd rest) in
                       if P.is_zero rt.num then acc
                       else (
                         if Q.sign (P.eval (fun w -> s.(w)) rt.den) = 0 then raise Declined;
                         let t = { Cad.RootTerm.nvars = n + 1; atoms = [||]; num = rt.num; den = rt.den } in
                         let i =
                           Cad.RootTerm.integrate ~var:n ~lo:(at_root plo) ~hi:(at_root phi_hi) ~density t
                         in
                         if Array.length i.atoms > 0 then raise Declined;
                         radd acc { num = i.num; den = i.den }))
                     (rconst Q.zero) (runs [] inside)
                 in
                 let formula =
                   F.and_
                     (List.mapi (fun i p -> F.atom p (F.rel_of_sign signs.(i))) plane_polys)
                 in
                 (formula, total))
               faces
           in
           count "integrate_linear_cells";
           Some (group_cells cells)
         with Declined ->
           count "integrate_linear_declined";
           None)
let integral_memo_off = Sys.getenv_opt "STOCHASTIC_HORN_NO_INTEGRAL_MEMO" <> None

let rec integrate_whole ?side ~n (r : rnd) (f : pw) : pw =
  let tbl = Domain.DLS.get integral_memo_key in
  let key =
    ((match side with None -> 0 | Some `Upper -> 1 | Some `Lower -> 2), n, r, f)
  in
  (* STOCHASTIC_HORN_NO_INTEGRAL_MEMO set: a diagnostic, the memo is bypassed *)
  match if integral_memo_off then None else IntegralMemo.find_opt tbl key with
  | Some g ->
      timed "integrate_memo" ignore;
      g
  | None ->
      let g = integrate_whole_compute ?side ~n r f in
      if IntegralMemo.length tbl >= 2_000 then IntegralMemo.reset tbl;
      IntegralMemo.replace tbl key g;
      g

(* [integrate_whole_compute]: with [integrate_coords_pairs] on, n >= 2 and a
   density of the drawn variable alone, the integral in the two-form
   coordinates of [Cad.Decomp.pair_coords] when it chooses some, mapped back.
   Exact: with x = D w and w = U x (D, U each other's inverse, both fixing
   every variable from index 2 on, so the drawn variable z = x_n too),
   f'(w, z) = f(D w, z) has the integral g'(w) = int f(D w, z) dens(z) dz =
   g(D w), so g(x) = g'(U x); each piece (psi', r') of g' becomes
   (psi'(U x), r'(U x)), whose guards still partition the domain (preimages
   under the bijection U).  Why: an integrand of the minimising two-room
   controller had 270 polynomials, the boundaries of parallelograms of two
   families of parallel lines in (x0, x1), and its decomposition in the given
   coordinates, where every pair of lines of different families meets at an
   abscissa of its own, took 210 s and more.  The given coordinates are
   always costed (no [skip_base]): an integrand also has polynomials in the
   drawn variable, whose projections can be lines of other directions, and
   taking the forms unconditionally ran out of 12 GB at depth 3 on the same
   problem (1 run). *)
and integrate_whole_compute ?side ~n (r : rnd) (f : pw) : pw =
  let choice =
    if !(integrate_coords_pairs ()) && n >= 2
       && List.for_all (fun w -> w = n) (P.vars r.density)
    then
      let polys =
        List.filter
          (fun p -> not (P.is_const p))
          (List.concat_map (fun (phi, rt) -> rt.num :: rt.den :: F.polys phi) f)
      in
      timed "integrate_coords_pairs" (fun () ->
          Cad.Decomp.pair_coords ~skip_base:false (n + 1) polys)
    else None
  in
  match choice with
  | None -> integrate_whole_given ?side ~n r f
  | Some k ->
      count "integrate_recoordinated";
      let m = Array.length k.Cad.Decomp.down in
      let down w = if w < m then k.Cad.Decomp.down.(w) else v w in
      let up w = if w < m then k.Cad.Decomp.up.(w) else v w in
      let map sub (phi, (rt : rat)) =
        ( subst_formula sub phi,
          rat_norm { num = subst_poly sub rt.num; den = subst_poly sub rt.den } )
      in
      List.map (map up) (integrate_whole_given ?side ~n r (List.map (map down) f))

and integrate_whole_given ?side ~n (r : rnd) (f : pw) : pw =
  (* the exact split of (g) below is tried only after the decomposition of
     the polynomials as given refused a boundary at a root of degree > 1 in z:
     everywhere else the integration is the one it was without the split.
     Why lazy: factoring every polynomial of degree > 1 in z up front changed
     the decomposition on inputs that never refused (a gap-jump system with
     noise before the push went from valid in 81 s to a 300 s timeout, 1
     run), and gained nothing there. *)
  let attempt ~bound_nonpoly =
    try integrate_whole_gen ~factor:false ~bound_nonpoly ?side ~n r f
    with Unknown m when String.equal m algebraic_bound_msg ->
      integrate_whole_gen ~factor:true ~bound_nonpoly ?side ~n r f
  in
  (* the bound of [nonpoly_bound] is tried only after the exact integration
     refused a piece with z in its denominator, and only when the caller
     names the side it needs *)
  match
    if !(integrate_linear_cells_flag ()) then integrate_linear_cells ~n r f else None
  with
  | Some g -> g
  | None -> (
  try attempt ~bound_nonpoly:false
  with
  | Unknown m
  when String.equal m nonpoly_msg && Option.is_some side && !(nonpoly_bound ())
  ->
    timed "integrate_nonpoly_retry" ignore;
    nonpoly_note "retry";
    attempt ~bound_nonpoly:true)

and integrate_whole_gen ~factor ~bound_nonpoly ?side ~n (r : rnd) (f : pw) :
    pw =
  timed "integrate"
    ~detail:(fun () ->
      let pdeg p = List.fold_left (fun d w -> max d (P.degree w p)) 0 (P.vars p) in
      let deg = List.fold_left (fun d (_, rt) -> max d (max (pdeg rt.num) (pdeg rt.den))) 0 f in
      Printf.sprintf "%d vars, %d pieces, degree %d, %d chars" (n + 1) (List.length f) deg
        (List.fold_left (fun a (phi, _) -> a + String.length (F.to_string phi)) 0 f))
  @@ fun () ->
  let z = v n in
  let mentions_z p = List.mem n (P.vars p) in
  let polys =
    List.filter
      (fun p -> not (P.is_const p))
      (List.concat_map (fun (phi, rt) -> rt.den :: F.polys phi) f
      @ [ P.sub z (qc r.lo); P.sub z (qc r.hi) ])
  in
  (* A polynomial of degree > 1 in z that factors over Q into factors of
     lower degree in z is replaced by its irreducible factors ([Mfactor]).
     Exact: a cell on which every factor has constant sign is a cell on which
     their product has constant sign, so every piece's formula keeps one truth
     value on every cell of the finer decomposition and every sector still lies
     in one piece; only the sector boundaries change, from the roots of the
     product to the roots of its factors, and when those factors are linear in
     z the boundaries are rational functions of x and the integral stays
     rational.  Why: an integrand read through a state update that multiplies
     the state by the draw, x' = (z - c) x, turns a guard x'^2 > 1 into the
     degree-2 polynomial x^2 (z - c)^2 - 1, whose roots in z are root-of-
     quadratic readings although it is (x (z - c) - 1)(x (z - c) + 1); the
     coprime basis of the decomposition splits a polynomial only against the
     other polynomials it is given, never into its own factors, and the
     integration gave up there (a contracting-noise reach-avoid system,
     every run).  A polynomial whose factors leave its degree in z unchanged
     (an irreducible z-part, possibly with content in x) is kept as it is, so
     inputs where nothing splits get exactly the decomposition they had. *)
  let polys_given = polys in
  let polys =
    if (not factor) || Sys.getenv_opt "STOCHASTIC_HORN_NO_INT_FACTOR" <> None
    then polys
    else
      List.concat_map
        (fun p ->
          let d = P.degree n p in
          if d < 2 then [ p ]
          else
            let fs =
              timed "integrate_factor_check" (fun () ->
                  (Cad.Mfactor.factors p).Cad.Mfactor.factors)
            in
            let split =
              not
                (List.for_all
                   (fun q -> P.degree n q = 0 || P.degree n q = d)
                   fs)
            in
            if factor_trace then
              prerr_endline
                (Printf.sprintf
                   "[stochastic-horn factor] degree %d in z: %s (%d factors)" d
                   (if split then "split" else "kept")
                   (List.length fs));
            if not split then [ p ]
            else (
              timed "integrate_factor_split" ignore;
              fs))
        polys
  in
  (* on the retry, a list in which nothing split would rebuild the same
     decomposition and meet the same refusal: refuse at once (on a planar
     system the useless rebuilds took a decided run from 8 s to 127 s) *)
  if factor && List.length polys = List.length polys_given then
    raise (Unknown algebraic_bound_msg);
  (match Sys.getenv_opt "STOCHASTIC_HORN_DUMP_READ" with
  | Some k when List.length polys >= Option.value ~default:20 (int_of_string_opt k) ->
      prerr_endline
        (Printf.sprintf "[stochastic-horn integrate-dump] %d vars, %d polynomials:\n  %s"
           (n + 1) (List.length polys) (String.concat "\n  " (List.map P.to_string polys)))
  | _ -> ());
  let cad = Cad.Decomp.make (n + 1) polys in
  let bases =
    if n = 0 then [ None ]
    else List.map Option.some (at_depth cad.Cad.Decomp.cells n)
  in
  let density = Cad.RootTerm.of_poly (n + 1) r.density in
  let lo = Ran.of_q r.lo and hi = Ran.of_q r.hi in
  (* [runs slabs]: the slabs of a fibre with every maximal run of sectors
     inside (lo, hi) that lie in the same piece of [f] (the sections between
     them included) merged into one sector from the run's lower bound to its
     upper bound; other slabs as they are.  Exact: the integrand is one
     polynomial over the run (the sections have measure zero), so its
     integral over the run is the sum of the integrals over the sectors.
     Why: a piece's formula may hold on both sides of a root of one of its
     polynomials that does not change its truth value there (a comparison
     r >= s that touches equality without crossing), and a sector bound at
     such a root of degree > 1 was refused although the integrand is the same
     polynomial on both sides; a disjunct-wise reading writes such
     comparisons, and on a two-step gap problem with linear-density noise the
     search gave up there (1 run). *)
  let merge_runs = Sys.getenv_opt "STOCHASTIC_HORN_NO_RUNS" = None in
  let runs (slabs : Cad.Decomp.slab list) =
    let inside (sl : Cad.Decomp.slab) =
      let zs = sl.cell.sample.(n) in
      Ran.compare zs lo > 0 && Ran.compare zs hi < 0
    in
    let piece_of (sl : Cad.Decomp.slab) =
      let rec go i = function
        | [] -> -1
        | (phi, _) :: rest -> if F.eval_at sl.cell.sample phi then i else go (i + 1) rest
      in
      go 0 f
    in
    let close acc = function
      | None -> acc
      | Some ((first : Cad.Decomp.slab), (last : Cad.Decomp.slab), _) ->
          { first with hi = last.hi } :: acc
    in
    let rec go acc cur = function
      | [] -> List.rev (close acc cur)
      | (sl : Cad.Decomp.slab) :: rest ->
          if sl.section then
            (* transparent inside a run; otherwise kept as it is *)
            match cur with
            | Some _ -> go acc cur rest
            | None -> go (sl :: acc) None rest
          else if not (inside sl) then go (sl :: close acc cur) None rest
          else
            let k = piece_of sl in
            (* a sector of a piece with z in its denominator is bounded on
               its own: the monotonicity check reads the sector's formula *)
            let k =
              if
                bound_nonpoly && k >= 0
                && mentions_z (snd (List.nth f k)).den
              then -1
              else k
            in
            match cur with
            | Some (first, _, k') when k = k' && k >= 0 && merge_runs ->
                timed "integrate_run_merged" ignore;
                go acc (Some (first, sl, k)) rest
            | _ -> go (close acc cur) (Some (sl, sl, k)) rest
    in
    go [] None slabs
  in
  group_cells
    (List.concat_map
       (fun base ->
         let formula =
           match base with None -> F.True | Some c -> c.Cad.Decomp.formula
         in
         let total =
           List.fold_left
             (fun acc (s : Cad.Decomp.slab) ->
               let zs = s.cell.sample.(n) in
               if s.section || Ran.compare zs lo <= 0 || Ran.compare zs hi >= 0
               then acc
               else
                 let piece =
                   match
                     List.find_opt
                       (fun (phi, _) -> F.eval_at s.cell.sample phi)
                       f
                   with
                   | Some (_, p) -> p
                   | None -> raise (Unknown "a point outside every piece")
                 in
                 let num, den, density =
                   if !(cancel_density ()) && mentions_z piece.den then (
                     let num = P.mul piece.num r.density in
                     let g = P.gcd num piece.den in
                     timed "integrate_cancel" ignore;
                     ( P.div_exact num g,
                       P.div_exact piece.den g,
                       Cad.RootTerm.of_poly (n + 1) P.one ))
                   else (piece.num, piece.den, density)
                 in
                 let t =
                   { Cad.RootTerm.nvars = n + 1; atoms = [||]; num; den }
                 in
                 let rat_bound q =
                   Cad.RootTerm.At_root
                     { q = P.sub z (qc q); var = n; index = 0 }
                 in
                 (* [brk b ~is_lo]: a rational bound replacing an irrational
                    constant root [b], the interval [r1, r2] around it, and
                    where on the base cell the replacement is valid.
                    Contract (lower end, [is_lo]; the upper end is the
                    mirror): the stand-in r0 > xi may replace xi at a base
                    point x only if r0 lies in the sector's fibre there,
                    r0 < hi(x).  Then [xi, r0] lies in the sector, where the
                    piece is in [0, 1] and the density nonnegative, so the
                    integral from r0 is below the exact one by at most the
                    density's mass on [xi, r0].  Where hi(x) <= r0 instead,
                    the integral from r0 runs over [hi(x), r0], outside the
                    sector, where the piece's polynomial is bounded by
                    nothing and the result can fall on either side (with the
                    piece x - z on the sector between sqrt 2 and x, a lower
                    result (x - r0)^2 / 2 above the exact (x - sqrt 2)^2 / 2
                    for x just above sqrt 2).  The sample point alone does
                    not decide this when the other end depends on x, so:
                    - the other end constant or infinite: the sample decides
                      (r0 is between xi and the sample's z);
                    - otherwise, r0 < hi(x) on the whole base cell when
                      hi(x) = r0 has no solution there, since the base cell
                      is connected, hi is continuous on it and r0 < hi at
                      the sample; asked as "q'(x, r0) = 0 is unsatisfiable on
                      the cell", q' the other end's polynomial (a stronger
                      question, so never a wrong yes);
                    - failing that, an other end linear in z, a(x) z + b(x),
                      splits the cell by the sign of a(x) q'(x, r0) (for the
                      lower end r0 < hi(x) iff a (a r0 + b) < 0, a nonzero on
                      the cell since the root exists on all of it): on the
                      part where r0 is outside the fibre, the whole sector
                      lies in [xi, r0], so 0 bounds its integral from below
                      and the mass on [r1, r2] from above;
                    - any other case: no stand-in, the boundary is refused as
                      it is with the bracket off.
                    The result's third component is [None] when the stand-in
                    is valid on the whole cell, [Some (good, bad, good_sat)]
                    for a split. *)
                 let brk b ~is_lo =
                   match (b, side, !(bracket_width ())) with
                   | Cad.Decomp.Root (q, j), Some _, Some w
                     when P.vars q = [ n ] && P.degree n q > 1 -> (
                       match List.nth_opt (Ran.roots q) j with
                       | None -> None
                       | Some xi -> (
                           match Ran.alg_of xi with
                           | None ->
                               let q0, _ = Ran.bounds xi in
                               Some (rat_bound q0, None, None)
                           | Some al -> (
                               let inside q0 =
                                 let c = Ran.compare (Ran.of_q q0) zs in
                                 if is_lo then c < 0 else c > 0
                               in
                               let rec narrow k =
                                 let r0 = if is_lo then al.hi else al.lo in
                                 if
                                   k > 200
                                   || Q.leq (Q.sub al.hi al.lo) w && inside r0
                                 then r0
                                 else (
                                   Ran.refine al;
                                   narrow (k + 1))
                               in
                               let r0 = narrow 0 in
                               let other = if is_lo then s.hi else s.lo in
                               let on_cell =
                                 if not (inside r0) then `Refuse
                                 else
                                   match other with
                                   | Cad.Decomp.Minus_inf | Cad.Decomp.Plus_inf
                                     ->
                                       `Whole
                                   | Cad.Decomp.Root (q', _)
                                     when List.for_all (fun u -> u = n)
                                            (P.vars q') ->
                                       `Whole
                                   | Cad.Decomp.Root (q', _) -> (
                                       let qr = P.subst n (qc r0) q' in
                                       if
                                         not
                                           (satisfiable ~site:"bracket_cell"
                                              ~nvars:n
                                              (F.and_
                                                 [ formula; F.atom qr F.Eq ]))
                                       then `Whole
                                       else
                                         match P.coeffs_in n q' with
                                         | [| _; a |] ->
                                             let sg = P.mul a qr in
                                             let good =
                                               F.atom sg
                                                 (if is_lo then F.Lt else F.Gt)
                                             and bad =
                                               F.atom sg
                                                 (if is_lo then F.Ge else F.Le)
                                             in
                                             if
                                               not
                                                 (satisfiable
                                                    ~site:"bracket_cell"
                                                    ~nvars:n
                                                    (F.and_ [ formula; bad ]))
                                             then `Whole
                                             else
                                               `Split
                                                 ( good,
                                                   bad,
                                                   satisfiable
                                                     ~site:"bracket_cell"
                                                     ~nvars:n
                                                     (F.and_ [ formula; good ])
                                                 )
                                         | _ -> `Refuse)
                               in
                               let iv =
                                 Some (Q.max al.lo r.lo, Q.min al.hi r.hi)
                               in
                               match on_cell with
                               | `Refuse ->
                                   if inside r0 then
                                     timed "integrate_bracket_refused" ignore;
                                   None
                               | `Whole ->
                                   timed "integrate_bracket" ignore;
                                   Some (rat_bound r0, iv, None)
                               | `Split (good, bad, good_sat) ->
                                   timed "integrate_bracket_split" ignore;
                                   Some
                                     ( rat_bound r0,
                                       iv,
                                       Some (good, bad, good_sat) ))))
                   | _ -> None
                 in
                 let lo_b, lo_iv, lo_split =
                   match brk s.lo ~is_lo:true with
                   | Some (b, iv, sp) -> (b, iv, sp)
                   | None -> (Cad.RootTerm.bound_of_decomp n s.lo, None, None)
                 in
                 let hi_b, hi_iv, hi_split =
                   match brk s.hi ~is_lo:false with
                   | Some (b, iv, sp) -> (b, iv, sp)
                   | None -> (Cad.RootTerm.bound_of_decomp n s.hi, None, None)
                 in
                 (* at most one end splits: a split end's other end depends
                    on x, so it is not a constant root and is not
                    bracketed *)
                 let split =
                   match (lo_split, hi_split) with
                   | Some sp, _ | None, Some sp -> Some sp
                   | None, None -> None
                 in
                 (* the density's mass on the bracketing intervals, added on
                    the upper side.  The density of the draw, not the one
                    [cancel_density] leaves (1, with the density moved into
                    the numerator): the integrand on [r1, r2] is at most
                    the draw's density there, which can exceed 1. *)
                 let extra =
                   match side with
                   | Some `Upper ->
                       List.fold_left
                         (fun acc iv ->
                           match iv with
                           | Some (a, b) when Q.lt a b ->
                               let m =
                                 Cad.RootTerm.integrate ~var:n ~lo:(rat_bound a)
                                   ~hi:(rat_bound b)
                                   ~density:
                                     (Cad.RootTerm.of_poly (n + 1) r.density)
                                   (Cad.RootTerm.of_poly (n + 1) P.one)
                               in
                               radd acc { num = m.num; den = m.den }
                           | _ -> acc)
                         (rconst Q.zero) [ lo_iv; hi_iv ]
                   | _ -> rconst Q.zero
                 in
                 let i =
                   match
                     Cad.RootTerm.integrate ~var:n ~lo:lo_b ~hi:hi_b ~density t
                   with
                   | i -> i
                   | exception Cad.RootTerm.Not_polynomial_in _
                     when bound_nonpoly && mentions_z piece.den -> (
                       (* see [nonpoly_bound]: the original piece and
                          density, not the cancelled ones, since only the
                          piece is known to lie in [0, 1] *)
                       let one = Cad.RootTerm.of_poly (n + 1) P.one in
                       let mass =
                         Cad.RootTerm.integrate ~var:n ~lo:lo_b ~hi:hi_b
                           ~density one
                       in
                       let crude () =
                         timed "integrate_nonpoly_crude" ignore;
                         nonpoly_note "crude";
                         match side with
                         | Some `Upper -> mass
                         | _ -> Cad.RootTerm.zero (n + 1)
                       in
                       let pn = piece.num and pd = piece.den in
                       let dr =
                         P.sub
                           (P.mul (P.deriv n pn) pd)
                           (P.mul pn (P.deriv n pd))
                       in
                       let possible rel =
                         satisfiable ~site:"nonpoly_monotone" ~nvars:(n + 1)
                           (F.and_ [ s.cell.formula; F.atom dr rel ])
                       in
                       let nondecreasing = not (possible F.Lt) in
                       let nonincreasing =
                         (not nondecreasing) && not (possible F.Gt)
                       in
                       let upper =
                         match side with Some `Upper -> true | _ -> false
                       in
                       let endpoint =
                         if nondecreasing then
                           Some (if upper then hi_b else lo_b)
                         else if nonincreasing then
                           Some (if upper then lo_b else hi_b)
                         else None
                       in
                       let base_formula =
                         match base with
                         | None -> F.True
                         | Some c -> c.Cad.Decomp.formula
                       in
                       let linear = function
                         | Cad.RootTerm.At_root a -> (
                             match P.coeffs_in n a.q with
                             | [| c0; c1 |] -> Some (c0, c1)
                             | _ -> None)
                         | _ -> None
                       in
                       (* r(x, b(x)) times the mass between [lo'] and [hi'],
                          b one of them, a root linear in z; None when
                          r(x, b(x)) is not defined on all of the base cell
                          (b's leading coefficient or den(x, b(x)) vanishes
                          somewhere there) *)
                       let at_end b ~lo' ~hi' =
                         let _, nn, dn =
                           Cad.RootTerm.eval_at_bound [||] (n + 1) n b pn
                         in
                         let _, nd, dd =
                           Cad.RootTerm.eval_at_bound [||] (n + 1) n b pd
                         in
                         let vden = P.mul dn nd in
                         let defined = P.mul vden dd in
                         if
                           P.is_zero defined
                           || satisfiable ~site:"nonpoly_endpoint" ~nvars:n
                                (F.and_ [ base_formula; F.atom defined F.Eq ])
                         then None
                         else
                           Some
                             (Cad.RootTerm.mul
                                {
                                  Cad.RootTerm.nvars = n + 1;
                                  atoms = [||];
                                  num = P.mul nn dd;
                                  den = vden;
                                }
                                (Cad.RootTerm.integrate ~var:n ~lo:lo' ~hi:hi'
                                   ~density one))
                       in
                       (* the sector cut into [k] parts of equal length in z
                          (both ends roots linear in z, so every cut point
                          is the root of a polynomial linear in z); r is
                          monotone on each part as on the whole, and each
                          part is bounded at its own end *)
                       let k = max 1 !(nonpoly_split ()) in
                       let parts =
                         match (linear lo_b, linear hi_b) with
                         | Some (a0, a1), Some (b0, b1) when k > 1 ->
                             let z = v n in
                             let cut j =
                               (* ((k-j) a + j b) / k with a = -a0/a1,
                                  b = -b0/b1 *)
                               Cad.RootTerm.At_root
                                 {
                                   q =
                                     P.add
                                       (P.mul
                                          (P.scale (Q.of_int k) (P.mul a1 b1))
                                          z)
                                       (P.add
                                          (P.scale (Q.of_int (k - j))
                                             (P.mul a0 b1))
                                          (P.scale (Q.of_int j) (P.mul b0 a1)));
                                   var = n;
                                   index = 0;
                                 }
                             in
                             List.init k (fun j ->
                                 ( (if j = 0 then lo_b else cut j),
                                   if j = k - 1 then hi_b else cut (j + 1) ))
                         | _ -> [ (lo_b, hi_b) ]
                       in
                       let bounded =
                         match endpoint with
                         | None -> None
                         | Some _ ->
                             let take_hi =
                               (nondecreasing && upper)
                               || (nonincreasing && not upper)
                             in
                             List.fold_left
                               (fun acc (lo', hi') ->
                                 match acc with
                                 | None -> None
                                 | Some sum -> (
                                     let b = if take_hi then hi' else lo' in
                                     match linear b with
                                     | None -> None
                                     | Some _ -> (
                                         match at_end b ~lo' ~hi' with
                                         | None -> None
                                         | Some t ->
                                             Some (Cad.RootTerm.add sum t))))
                               (Some (Cad.RootTerm.zero (n + 1)))
                               parts
                       in
                       match bounded with
                       | Some t ->
                           timed "integrate_nonpoly_endpoint" ignore;
                           nonpoly_note
                             (if List.length parts > 1 then "endpoint-split"
                              else "endpoint");
                           t
                       | None -> crude ())
                   | exception Cad.RootTerm.Not_polynomial_in _ ->
                       raise (Unknown nonpoly_msg)
                 in
                 if Array.length i.atoms > 0 then (
                   (* a diagnostic, off unless STOCHASTIC_HORN_TRACE is
                      set: the sector's boundaries and the partition *)
                   if Sys.getenv_opt "STOCHASTIC_HORN_TRACE" <> None then (
                     let b = function
                       | Cad.Decomp.Root (q, j) ->
                           Printf.sprintf "root %d of %s" j (P.to_string q)
                       | Cad.Decomp.Minus_inf -> "-inf"
                       | Cad.Decomp.Plus_inf -> "+inf"
                     in
                     prerr_endline
                       (Printf.sprintf
                          "[stochastic-horn] algebraic bound at z = x%d, \
                           density %s, sector (%s, %s), piece (%s)/(%s); \
                           partition:\n%s"
                          n (P.to_string r.density) (b s.lo) (b s.hi)
                          (P.to_string num) (P.to_string den)
                          (String.concat "\n"
                             (List.map
                                (fun (phi, q) ->
                                  Printf.sprintf "  %s : (%s)/(%s)"
                                    (F.to_string phi) (P.to_string q.num)
                                    (P.to_string q.den))
                                f))));
                   raise (Unknown algebraic_bound_msg));
                 let value = radd extra { num = i.num; den = i.den } in
                 match split with
                 | None -> List.map (fun (gs, t) -> (gs, radd t value)) acc
                 | Some (good, bad, good_sat) ->
                     (* where the stand-in is outside the fibre ([bad]) the
                        sector lies inside the bracket interval: [extra]
                        alone, 0 on the lower side and the interval's mass
                        on the upper side *)
                     if not good_sat then
                       List.map (fun (gs, t) -> (gs, radd t extra)) acc
                     else
                       let both =
                         List.concat_map
                           (fun (gs, t) ->
                             [
                               (good :: gs, radd t value);
                               (bad :: gs, radd t extra);
                             ])
                           acc
                       in
                       (* a second split crosses the first: keep the parts
                          that meet the cell *)
                       if List.length acc = 1 then both
                       else
                         List.filter
                           (fun (gs, _) ->
                             satisfiable ~site:"bracket_cell" ~nvars:n
                               (F.and_ (formula :: gs)))
                           both)
             [ ([], rconst Q.zero) ]
             (runs (Cad.Decomp.slabs cad n base))
         in
         List.map (fun (gs, t) -> (F.and_ (formula :: gs), t)) total)
       bases)

(* the pointwise sum of two partitions of the same domain: the
   satisfiable intersections of their pieces, each with the sum of the two
   values *)
let pw_add ~nvars (a : pw) (b : pw) : pw =
  pw_group
    (List.concat_map
       (fun (phi, r) ->
         List.filter_map
           (fun (psi, s) ->
             let both = F.and_ [ phi; psi ] in
             if satisfiable ~site:"add" ~nvars both then Some (both, radd r s)
             else None)
           b)
       a)

(* The most nonzero pieces [integrate] integrates one at a time; above it
   the partition is integrated whole (the sum's pieces are products of the
   pieces' integrals' pieces). *)
let integrate_split_max = 32

(* [integrate ?side ~n r f]: [integrate_whole]'s function, as the sum over
   the pieces of [f] of the integral of that piece's value on its own formula
   (0 elsewhere).  Exact: the pieces partition the domain, so f is the sum
   of the functions [phi_i] * r_i, and the integral is linear.  A piece of
   value 0 contributes 0 and is skipped.  Each piece's integral is
   [integrate_whole] of the partition {(phi_i, r_i), (not phi_i, 0)}, so
   its decomposition is adapted to that piece's polynomials alone.  Under
   bracketing ([~side]) each piece's integral is bounded on its own side,
   so the sum is bounded on the same side (the bracket intervals' mass may
   be counted once per piece: a looser upper bound, never a wrong one).
   Why: the decomposition of (x, z) adapted to every piece at once relates
   the pieces' polynomials pairwise by resultants, although the pieces are
   disjoint, and lifts over the algebraic roots of those resultants; on a
   two-step race with a linear density one such integration over
   (x, y, u, v) did not finish in 140 s (1 run).  Off
   (STOCHASTIC_HORN_NO_SPLIT) the partition is integrated whole. *)
let rec integrate ?side ~n (r : rnd) (f : pw) : pw =
  let polys =
    List.concat_map (fun (phi, (q : rat)) -> q.num :: q.den :: F.polys phi) f
  in
  match
    if List.exists (fun p -> P.level p > n) polys || n + 1 < restructure_min_vars ~which:"REDUCE" ()
    then None
    else reduce_coords ~nd:n polys
  with
  | Some (k, down, up) ->
      (* in the coordinates the integrand depends on (see [read]); the drawn
         variable n is not moved (only directions of the first n variables
         are), so the integral over it commutes with the change *)
      timed "integrate_reduced" (fun () -> ());
      let f' =
        List.map
          (fun (phi, (q : rat)) ->
            ( subst_formula down phi,
              { num = subst_poly down q.num; den = subst_poly down q.den } ))
          f
      in
      let r' = { r with density = subst_poly down r.density } in
      List.map
        (fun (psi, (q : rat)) ->
          ( subst_formula up psi,
            rat_norm { num = subst_poly up q.num; den = subst_poly up q.den } ))
        (integrate_pieces ?side ~n:k r' f')
  | None -> integrate_pieces ?side ~n r f

and integrate_pieces ?side ~n (r : rnd) (f : pw) : pw =
  let nonzero =
    List.filter (fun (_, (q : rat)) -> not (P.is_zero q.num)) f
  in
  if
    Sys.getenv_opt "STOCHASTIC_HORN_NO_SPLIT" <> None
    || Sys.getenv_opt "STOCHASTIC_HORN_NO_INT_SPLIT" <> None
    || n + 1 < restructure_min_vars ~which:"INT" ()
    || List.length nonzero < 2
    || List.length nonzero > integrate_split_max
  then integrate_whole ?side ~n r f
  else (
    timed "integrate_split" (fun () -> ());
    List.fold_left
      (fun acc (phi, q) ->
        let part =
          integrate_whole ?side ~n r
            [ (phi, q); (F.not_ phi, rconst Q.zero) ]
        in
        pw_add ~nvars:n acc part)
      [ (F.True, rconst Q.zero) ]
      nonzero)

(* [graph ~tau f]: a quantifier-free formula whose upper and lower readings
   in [tau] are both [f] (on each piece, tau = the piece's value) *)
let graph ~tau (f : pw) =
  F.or_ (List.map (fun (phi, r) -> F.and_ [ phi; graph_eq ~tau r ]) f)

(* [compose f ts]: the partition x |-> f(t(x)), for [f] over the callee's
   variables 0 .. m-1 (m = the length of [ts]) and [ts] polynomials over the
   caller's variables: every piece's formula and value with y_j := t_j(x).
   A piece's denominator, nonzero on its formula, stays nonzero on the
   substituted formula. *)
let compose (f : pw) (ts : P.t array) : pw =
  let m = Array.length ts in
  let sub w = if w < m then ts.(w) else v w in
  pw_group
    (List.map
       (fun (phi, r) ->
         ( subst_formula sub phi,
           rat_norm { num = subst_poly sub r.num; den = subst_poly sub r.den }
         ))
       f)

(* the reading of a node's bound as a partition of its domain, memoised by
   the node's version (a bound only changes by a refinement, which bumps the
   version) *)
let bound_memo_key : (int * int, pw) Hashtbl.t Domain.DLS.key =
  Domain.DLS.new_key (fun () -> Hashtbl.create 64)

let bound_memo () = Domain.DLS.get bound_memo_key

let bound_pw (nd : node) : pw =
  match nd.ub with
  | [] -> [ (F.True, rconst Q.one) ]
  | ub -> (
      match Hashtbl.find_opt (bound_memo ()) (nd.id, nd.ver) with
      | Some f -> f
      | None ->
          let nx = nd.dom in
          let f =
            List.fold_left
              (fun acc chi ->
                pw_min ~nvars:nx acc (upper_reading ~nd:nx chi))
              [ (F.True, rconst Q.one) ]
              ub
          in
          Hashtbl.replace (bound_memo ()) (nd.id, nd.ver) f;
          f)

(* [onestep_reading nd]: with [compose_calls], an upper bound of [nd]'s value
   that lies below [nd]'s own bound, as a partition: a predicate application
   reads as the callee's bound composed with the arguments, a randomized
   quantifier as the integral of its child's [onestep_reading], anything
   else as its own bound.  Sound by induction: the callee's bound lies above
   the callee's value and an integral is monotone; below the node's bound by
   the trace condition (a bound lies above the one-step bound of its
   children's bounds).  Memoised by the versions of the nodes read. *)
let onestep_memo_key : (int, (int * int) list * pw) Hashtbl.t Domain.DLS.key =
  Domain.DLS.new_key (fun () -> Hashtbl.create 64)

let rec onestep_signature (nd : node) =
  match nd.kind with
  | Call (_, _, callee) -> [ (nd.id, nd.ver); (callee.id, callee.ver) ]
  | Rnd (_, c) -> (nd.id, nd.ver) :: onestep_signature c
  | _ -> [ (nd.id, nd.ver) ]

(* a linear polynomial as (constant, [(variable, coefficient)]), or None *)
let lin_form (p : P.t) =
  let vs = P.vars p in
  let c0 = P.eval (fun _ -> Q.zero) p in
  let coeffs =
    List.map
      (fun w -> (w, Q.sub (P.eval (fun u -> if u = w then Q.one else Q.zero) p) c0))
      vs
  in
  let back =
    List.fold_left
      (fun acc (w, a) -> P.add acc (P.scale a (P.var w)))
      (P.const c0) coeffs
  in
  if P.equal back p then Some (c0, coeffs) else None

(* whether [shift_reading] integrates axis-aligned partitions in closed form
   ([box_shift_integrate]); the MuCyc field [stochastic_horn_box_integrate] *)
let box_integrate_key = Domain.DLS.new_key (fun () -> ref false)
let box_integrate () = Domain.DLS.get box_integrate_key

(* [box_shift_integrate ~m h j c r]: for [h] a partition of R^m and a draw
   z with constant density d on [lo, hi], the partition of
     H(y) = integral over [lo, hi] of h(y + c z e_j) d dz,
   computed without a decomposition when [h] is axis-aligned: every atom of
   every piece's formula is linear in one variable, every piece's value is a
   polynomial (constant denominator) not mentioning y_j.  [None] otherwise
   (the caller integrates by decomposition).

   Exactness.  Let T_i be the roots of the atoms in variable i.  Every atom
   has a constant sign on each cell of the grid of the T_i (sections and open
   sectors of each coordinate, crossed), so [h] is one piece there.  Fix a
   cell C of the coordinates other than j.  Along y_j, h(y_-j, .) is, on each
   open interval I = (p, q) between consecutive points of T_j, the value
   v(C, I) of the piece holding at the grid cell C x I -- a polynomial in
   y_-j -- and the points of T_j have measure zero in z.  So
     H(y) = sum over I of v(C, I) * d * |I /\ [y_j + w1, y_j + w2]|,
   w1 = min (c lo, c hi), w2 = max (c lo, c hi); with u = y_j + c z,
   dz = du / |c|, the length is taken in u and divided by |c|.  Each length
   max (0, min (q, y_j + w2) - max (p, y_j + w1)) is continuous and piecewise
   linear in y_j with breaks at p - w2, p - w1, q - w2, q - w1, so between
   consecutive breaks it is one linear form, found at an interior sample
   point (no comparison ties there: every tie point is a break), and by
   continuity it holds on the closed interval, so half-open intervals cover
   every point.  The result's pieces are C x [b_k, b_(k+1)) with the value
   sum_I v(C, I) * L_(I,k)(y_j); they partition R^m.  Pieces of one cell
   with equal values are merged along y_j, and (one other coordinate only)
   neighbouring cells with equal lists are merged, both unions of pieces of
   one value, so the function is unchanged.

   Why: on the two-room minimising controller, with box-hull coarsening of
   the frames, the integrals of [shift_reading] -- the second of which reads
   the first one's output -- were decompositions over three variables of
   50-100 s each, where the frame and the first output are boxes. *)
let box_shift_integrate ~m (h : pw) j c (r : rnd) : pw option =
  let exception Decline in
  let max_cells = 200_000 in
  try
    if not (P.is_const r.density) || Q.equal c Q.zero then raise Decline;
    let dens = Q.div (P.eval (fun _ -> Q.zero) r.density) (Q.abs c) in
    let ts = Array.make m [] in
    List.iter
      (fun (phi, (rt : rat)) ->
        if not (P.is_const rt.den) then raise Decline;
        List.iter
          (fun p ->
            match lin_form p with
            | Some (c0, [ (i, a) ]) when i < m && not (Q.equal a Q.zero) ->
                ts.(i) <- Q.div (Q.neg c0) a :: ts.(i)
            | _ -> raise Decline)
          (F.polys phi))
      h;
    let ts = Array.map (List.sort_uniq Q.compare) ts in
    (* the cells of one coordinate, in order: (lower, upper, sample), a bound
       being (value, strict) *)
    let cells1 t =
      match t with
      | [] -> [ (None, None, Q.zero) ]
      | t1 :: _ ->
          let rec go = function
            | [ tk ] -> [ (Some (tk, false), Some (tk, false), tk); (Some (tk, true), None, Q.add tk Q.one) ]
            | ti :: (tn :: _ as rest) ->
                (Some (ti, false), Some (ti, false), ti)
                :: (Some (ti, true), Some (tn, true), Q.div (Q.add ti tn) (Q.of_int 2))
                :: go rest
            | [] -> []
          in
          (None, Some (t1, true), Q.sub t1 Q.one) :: go t
    in
    let interval_f w (lo, hi, _) =
      F.and_
        ((match lo with
         | None -> []
         | Some (q, s) -> [ F.atom (P.sub (v w) (qc q)) (if s then F.Gt else F.Ge) ])
        @
        match hi with
        | None -> []
        | Some (q, s) -> [ F.atom (P.sub (v w) (qc q)) (if s then F.Lt else F.Le) ])
    in
    let others = List.filter (fun i -> i <> j) (List.init m Fun.id) in
    let ncells =
      List.fold_left (fun a i -> a * ((2 * List.length ts.(i)) + 1)) 1 others
    in
    if ncells > max_cells then raise Decline;
    (* the cells C of the other coordinates: lists of (variable, cell) *)
    let cs =
      List.fold_right
        (fun i acc ->
          List.concat_map (fun cl -> List.map (fun rest -> (i, cl) :: rest) acc) (cells1 ts.(i)))
        others [ [] ]
    in
    (* the open intervals I of y_j: (p, q, sample), p, q None = infinite *)
    let tj = ts.(j) in
    let ints =
      match tj with
      | [] -> [ (None, None, Q.zero) ]
      | t1 :: _ ->
          let rec go = function
            | [ tk ] -> [ (Some tk, None, Q.add tk Q.one) ]
            | ti :: (tn :: _ as rest) ->
                (Some ti, Some tn, Q.div (Q.add ti tn) (Q.of_int 2)) :: go rest
            | [] -> []
          in
          (None, Some t1, Q.sub t1 Q.one) :: go tj
    in
    let lo' = Q.mul c r.lo and hi' = Q.mul c r.hi in
    let w1 = Q.min lo' hi' and w2 = Q.max lo' hi' in
    let breaks =
      List.sort_uniq Q.compare (List.concat_map (fun t -> [ Q.sub t w2; Q.sub t w1 ]) tj)
    in
    (* the y_j cells: [b_k, b_(k+1)), with the first unbounded below *)
    let ycells =
      match breaks with
      | [] -> [ (None, None, Q.zero) ]
      | b1 :: _ ->
          let rec go = function
            | [ bk ] -> [ (Some (bk, false), None, Q.add bk Q.one) ]
            | bi :: (bn :: _ as rest) ->
                (Some (bi, false), Some (bn, true), Q.div (Q.add bi bn) (Q.of_int 2)) :: go rest
            | [] -> []
          in
          (None, Some (b1, true), Q.sub b1 Q.one) :: go breaks
    in
    let yj = v j in
    let value_at env =
      match List.find_opt (fun (phi, _) -> F.eval_q env phi) h with
      | None -> raise Decline
      | Some (_, rt) ->
          let num = P.scale (Q.inv (P.eval (fun _ -> Q.zero) rt.den)) rt.num in
          if List.mem j (P.vars num) then raise Decline;
          num
    in
    let per_cell cell =
      let sample w = match List.assoc_opt w cell with Some (_, _, s) -> s | None -> Q.zero in
      let vs =
        List.filter_map
          (fun (p, q, s) ->
            let vi = value_at (fun w -> if w = j then s else sample w) in
            if P.is_zero vi then None else Some (p, q, vi))
          ints
      in
      let pieces =
        List.map
          (fun ((_, _, s) as yc) ->
            let value =
              List.fold_left
                (fun acc (p, q, vi) ->
                  let up, up_s =
                    match q with
                    | Some q when Q.leq q (Q.add s w2) -> (qc q, q)
                    | _ -> (P.add yj (qc w2), Q.add s w2)
                  in
                  let low, low_s =
                    match p with
                    | Some p when Q.geq p (Q.add s w1) -> (qc p, p)
                    | _ -> (P.add yj (qc w1), Q.add s w1)
                  in
                  if Q.leq up_s low_s then acc
                  else P.add acc (P.mul vi (P.scale dens (P.sub up low))))
                P.zero vs
            in
            (yc, value))
          ycells
      in
      (* merge neighbouring y_j cells of equal value *)
      List.rev
        (List.fold_left
           (fun acc (((lo, hi, s) : _ * _ * Q.t), value) ->
             match acc with
             | ((lo0, _, s0), value0) :: rest when P.equal value value0 ->
                 ((lo0, hi, s0), value0) :: rest
             | _ -> ((lo, hi, s), value) :: acc)
           [] pieces)
    in
    let rows = List.map (fun cell -> (cell, per_cell cell)) cs in
    let eq_bound x y =
      Option.equal (fun (q, b) (q', b') -> Q.equal q q' && Bool.equal b b') x y
    in
    let same a b =
      List.length a = List.length b
      && List.for_all2
           (fun ((l1, h1, _), v1) ((l2, h2, _), v2) ->
             eq_bound l1 l2 && eq_bound h1 h2 && P.equal v1 v2)
           a b
    in
    (* with one other coordinate, merge neighbouring cells with equal rows *)
    let rows =
      match others with
      | [ i ] ->
          List.rev
            (List.fold_left
               (fun acc (cell, row) ->
                 match (acc, cell) with
                 | ([ (_, (lo0, _, s0)) ], row0) :: rest, [ (_, (_, hi, _)) ] when same row row0 ->
                     ([ (i, (lo0, hi, s0)) ], row0) :: rest
                 | _ -> (cell, row) :: acc)
               [] rows)
      | _ -> rows
    in
    let out =
      List.concat_map
        (fun (cell, row) ->
          let cf = F.and_ (List.map (fun (w, cl) -> interval_f w cl) cell) in
          List.map
            (fun (yc, value) -> (F.and_ [ cf; interval_f j yc ], { num = value; den = P.one }))
            row)
        rows
    in
    Some (pw_group out)
  with Decline -> None

(* [shift_reading nd]: for a chain of randomized quantifiers with constant
   densities ending in a predicate application, Rnd z_a. ... Rnd z_b.
   P(t_1, ..., t_m), where each drawn variable occurs in exactly one argument,
   linearly with a constant coefficient, and the arguments without their draws
   mention only the variables outside the chain: the expectation, computed in
   the callee's coordinates -- for each draw, innermost first,
   H(y) := integral of H(y + c z e_j) dz over the draw, starting from the
   callee's bound -- and then composed with the arguments without their
   draws.  Equal to integrating the composed function draw by draw (Fubini;
   the draws enter different arguments), but every integration is over the
   callee's variables and one draw, not over the whole state and all draws.
   [None] when the chain does not have that shape. *)
let shift_reading (nd : node) : pw option =
  let rec chain (n : node) acc =
    match n.kind with
    | Rnd (r, c) when P.is_const r.density -> chain c ((n.dom, r) :: acc)
    | Call (_, ts, callee) -> Some (List.rev acc, ts, callee)
    | _ -> None
  in
  match chain nd [] with
  | None | Some ([], _, _) -> None
  | Some (draws, ts, callee) -> (
      let m = Array.length ts in
      let outer = nd.dom in
      (* for each draw variable k: the argument j it enters and its coefficient *)
      let place (k, _) =
        let hits =
          List.filter_map
            (fun j ->
              match lin_form ts.(j) with
              | None -> None
              | Some (_, coeffs) -> (
                  match List.assoc_opt k coeffs with
                  | Some c when not (Q.equal c Q.zero) -> Some (j, c)
                  | _ -> None))
            (List.init m Fun.id)
        in
        match hits with [ (j, c) ] -> Some (j, c) | _ -> None
      in
      let places = List.map place draws in
      if List.exists Option.is_none places then None
      else
        let places = List.map Option.get places in
        let js = List.map fst places in
        if List.length (List.sort_uniq Int.compare js) <> List.length js then None
        else
          (* the arguments without their draws *)
          let base =
            Array.mapi
              (fun j t ->
                List.fold_left2
                  (fun t (k, _) (j', c) ->
                    if j' = j then P.sub t (P.scale c (v k)) else t)
                  t draws places)
              ts
          in
          if
            Array.exists
              (fun t ->
                match lin_form t with
                | None -> true
                | Some (_, coeffs) -> List.exists (fun (w, _) -> w >= outer) coeffs)
              base
          then None
          else
            try
              let h =
                List.fold_left2
                  (fun h (_, r) (j, c) ->
                    match
                      if !(box_integrate ()) then
                        timed "box_integrate" (fun () -> box_shift_integrate ~m h j c r)
                      else None
                    with
                    | Some g -> g
                    | None ->
                    if !(box_integrate ()) then timed "box_integrate_declined" ignore;
                    let shift =
                      Array.init m (fun i ->
                          if i = j then P.add (v i) (P.scale c (v m)) else v i)
                    in
                    integrate ~n:m r (compose h shift))
                  (bound_pw callee)
                  (List.rev draws) (List.rev places)
              in
              timed "shift_reading" ignore;
              Some (compose h base)
            with Unknown _ -> None)

let rec onestep_reading (nd : node) : pw =
  let sg = onestep_signature nd in
  let tbl = Domain.DLS.get onestep_memo_key in
  match Hashtbl.find_opt tbl nd.id with
  | Some (sg', f) when sg' = sg -> f
  | _ ->
      let f =
        match nd.kind with
        | Call (_, ts, callee) ->
            timed "compose_call" ignore;
            compose (bound_pw callee) ts
        | Rnd (r, c) -> (
            match shift_reading nd with
            | Some f -> f
            | None -> integrate ~n:nd.dom r (onestep_reading c))
        | _ -> bound_pw nd
      in
      Hashtbl.replace tbl nd.id (sg, f);
      f

let tighten_deep =
  (* global-ok: read once from the environment (an experiment) *)
  Sys.getenv_opt "STOCHASTIC_HORN_TIGHTEN_DEEP" <> None

(* [write_tightened nd h]: [h] written as the bound of [nd] unless it is 1
   everywhere; returns [h] *)
let write_tightened (nd : node) (h : pw) =
  if not (List.for_all (fun (_, r) -> rat_equal r (rconst Q.one)) h) then (
    timed "tighten_deep" ignore;
    nd.ub <- [ graph ~tau:nd.dom h ];
    nd.ver <- nd.ver + 1);
  h

(* [tighten nd]: lowers the bound of [nd], when it is still the trivial
   bound 1 (a node created by the last unfolding and not yet refined), to
   its one-step bound -- the node's operation applied to its children's
   bounds, themselves tightened first -- and returns the node's bound as a
   partition.  The one-step bound is computed exactly for the structural
   operations (a leaf, a conditional, a maximum, a minimum); a supremum or an
   expectation keeps the bound it has, and so does a predicate application,
   except where the callee's bound is one constant c (with
   [tighten_calls]): then the one-step bound is that constant whatever the
   arguments, and the node's bound becomes tau = c, a formula of one atom.
   A callee that is itself a predicate application (a chain P = Q, Q = R,
   ...) is tightened first, so a chain ending in bottom reads as 0.

   Why not at a predicate application: its one-step bound is the callee's
   bound composed with the arguments, and writing that into every call node
   put a graph formula into every hypograph query and budget split below
   the node.  On a lower-bound query answered by a refutation at depth 3
   (chatterjee22_fig14_lb_simpl) that made the satisfiability checks of that
   depth five times dearer and three times as many (196 s against 16 s), and
   the run timed out; without the call nodes the same answer comes at the
   same depth in 36 s of checks, and every file the tightening had newly
   decided is still decided.  What the tightening is for -- a branch ending
   in bottom read as 0 rather than 1, so that the budget is not spread over
   it -- needs only the structural nodes, and the constant case below.

   Why the constant case: a predicate defined by a least fixpoint of itself
   (Y = Y, value 0) is a call whose bound stays 1 until a cap reaches it, so
   the proportional budget kept a share for it at every depth, the sibling
   branches got caps below their inductive value, and an equality bound
   (X(x, y) = X(y, y)/3 + X(y, x)/3 + Y/3 for x <> y, exactly 1/2 at (0, 1))
   was not proved in 120 s under the weakest interpolant; with the call
   read as 0 it is proved at depth 3 in about a second.

   Why: a fresh node's bound is 1 everywhere, also where its true value is 0
   (a branch ending in bottom), and the proportional budget at a randomized
   quantifier then spreads the cap over those places and starves the
   branches that need it.  On a recursion F = F/4 + 1/4 asked at exactly 1/3
   the recursive branch got caps 1/9, then 3/11, 41/129, ... below the
   inductive value, every older frame was refined to its own such cap, and
   adjacent frames never compared equal.

   Soundness: the trace condition says that a node's bound lies above its
   one-step bound; setting the bound to the one-step bound keeps that at the
   node (equality) and at every ancestor (an ancestor's one-step bound is
   monotone in this node's bound, which only goes down).  Bounds only
   decrease, which is all the procedure's soundness and termination
   arguments ask of a change to the approximation.  A node left as it is (a
   predicate application, a supremum, an expectation) already lies above its
   own one-step bound, so a conditional computed from it is still a valid
   one-step bound for the node it is written to.  A reading that cannot be
   built ([Unknown]) leaves the bound at 1. *)
let tighten_struct_calls_key =
  Domain.DLS.new_key (fun () ->
      ref false)

let tighten_struct_calls () = Domain.DLS.get tighten_struct_calls_key

(* the callees already lowered to their structural one-step bound, by node
   id (per domain) *)
let struct_done_key : (int, unit) Hashtbl.t Domain.DLS.key =
  Domain.DLS.new_key (fun () -> Hashtbl.create 64)

(* STOCHASTIC_HORN_TRACE_CALLS: every call request printed with its cap (a
   diagnostic, off by default) *)
let trace_calls = Sys.getenv_opt "STOCHASTIC_HORN_TRACE_CALLS" <> None

let rec tighten (nd : node) : pw =
  match (nd.ub, nd.kind) with
  | _, Top -> [ (F.True, rconst Q.one) ]
  | _, Bot -> [ (F.True, rconst Q.zero) ]
  | _ :: _, _ -> bound_pw nd
  | [], Call (_, ts, callee) when !(tighten_calls ()) -> (
      (* through a chain of calls (P = Q, Q = R, ...) the callee is
         tightened first; any other callee only has its bound read *)
      let callee_bound =
        match callee.kind with
        | Call _ | Top | Bot -> tighten callee
        | _ -> bound_pw callee
      in
      let callee_bound =
        if !(tighten_struct_calls ()) then tighten_callee_struct callee callee_bound
        else callee_bound
      in
      let const_piece (_, (r : rat)) = P.is_const r.num && P.is_const r.den in
      match callee_bound with
      | _ :: _ :: _
        when !(tighten_struct_calls ()) && List.for_all const_piece callee_bound
        ->
          (* piecewise constant: the composition keeps constant values and
             substitutes the arguments into the guards only *)
          let h =
            List.filter
              (fun (phi, _) -> satisfiable ~site:"tighten_call_pc" ~nvars:nd.dom phi)
              (compose callee_bound ts)
          in
          if not (List.for_all (fun (_, r) -> rat_equal r (rconst Q.one)) h)
          then (
            timed "tighten_call_pc" ignore;
            nd.ub <- [ graph ~tau:nd.dom h ];
            nd.ver <- nd.ver + 1);
          h
      | [ (F.True, r) ] when P.is_const r.num && P.is_const r.den ->
          if not (rat_equal r (rconst Q.one)) then (
            timed "tighten_call" ignore;
            nd.ub <- [ graph ~tau:nd.dom [ (F.True, r) ] ];
            nd.ver <- nd.ver + 1);
          [ (F.True, r) ]
      | cb when tighten_deep -> (
          (* an experiment, off unless STOCHASTIC_HORN_TIGHTEN_DEEP is set:
             the callee's bound composed with the arguments (the one-step
             bound) *)
          match nd.kind with
          | Call (_, ts, _) -> write_tightened nd (compose cb ts)
          | _ -> bound_pw nd)
      | _ -> bound_pw nd)
  | [], Rnd (r, c) when tighten_deep -> (
      (* the same experiment: the integral of the child's tightened bound *)
      match integrate ~side:`Upper ~n:nd.dom r (tighten c) with
      | h -> write_tightened nd h
      | exception Unknown r ->
          count ("tighten_unknown_" ^ stop_class r);
          bound_pw nd)
  | [], (Exists _ | Rnd _ | Call _) -> bound_pw nd
  | [], _ -> (
      let nx = nd.dom in
      match
        match nd.kind with
        | Ite (c, a, b) ->
            let pa = tighten a and pb = tighten b in
            pw_group
              (List.filter
                 (fun (phi, _) -> satisfiable ~site:"ite" ~nvars:nx phi)
                 (List.map (fun (phi, r) -> (F.and_ [ c; phi ], r)) pa
                 @ List.map (fun (phi, r) -> (F.and_ [ F.not_ c; phi ], r)) pb))
        | Or (a, b) -> pw_max ~nvars:nx (tighten a) (tighten b)
        | And (a, b) -> pw_min ~nvars:nx (tighten a) (tighten b)
        | Top | Bot | Exists _ | Rnd _ | Call _ -> assert false
      with
      | h ->
          if
            not
              (List.for_all (fun (_, r) -> rat_equal r (rconst Q.one)) h)
          then (
            nd.ub <- [ graph ~tau:nx h ];
            nd.ver <- nd.ver + 1);
          h
      | exception Unknown r ->
          (* the bound stays at 1; counted for the report, by class *)
          count ("tighten_unknown_" ^ stop_class r);
          [ (F.True, rconst Q.one) ])

(* [tighten_callee_struct callee b]: [b] is the callee's bound as a partition.
   For a callee whose operation is structural (a conditional, a maximum, a
   minimum: typically a predicate's root, whose body branches on the state
   before any draw), its one-step bound -- the operation applied to its
   children's bounds, the children tightened first -- is computed once and,
   where it is below [b] somewhere, taken into the callee's bound (the minimum
   of the two), and the new bound is returned.  Valid as [tighten] is: the
   one-step bound lies below the callee's bound wherever the trace condition
   holds, so min(b, one-step) still lies above the one-step bound, and the
   callee's callers only see their callee's bound go down.  Why: a branch
   P(x - 1/4) at a state whose argument falls where the callee's body is
   bottom (x - 1/4 < 0) kept the bound 1 when the callee had been refined
   elsewhere, the proportional budget gave it the same share as the branch
   that needed the whole cap, and on a cyclic walk asked at its exact value
   every older frame was capped below the inductive bound at a threshold
   that moved by one step per depth. *)
and tighten_callee_struct (callee : node) (b : pw) : pw =
  match callee.kind with
  | Ite _ | Or _ | And _ -> struct_tighten callee
  | _ -> b

(* [struct_tighten nd]: once per node, the minimum of [nd]'s bound and the
   one-step bound of its structural operation over its children's bounds,
   each child lowered the same way first (a refined node keeps its bound and
   gains the one-step bound beside it); a leaf reads as its constant, any
   other node as its bound. *)
and struct_tighten (nd : node) : pw =
  match nd.kind with
  | Top -> [ (F.True, rconst Q.one) ]
  | Bot -> [ (F.True, rconst Q.zero) ]
  | (Ite _ | Or _ | And _) when not (Hashtbl.mem (Domain.DLS.get struct_done_key) nd.id) -> (
      Hashtbl.replace (Domain.DLS.get struct_done_key) nd.id ();
      let nx = nd.dom in
      match
        match nd.kind with
        | Ite (c, a, bb) ->
            let pa = struct_tighten a and pb = struct_tighten bb in
            pw_group
              (List.filter
                 (fun (phi, _) -> satisfiable ~site:"ite" ~nvars:nx phi)
                 (List.map (fun (phi, r) -> (F.and_ [ c; phi ], r)) pa
                 @ List.map (fun (phi, r) -> (F.and_ [ F.not_ c; phi ], r)) pb))
        | Or (a, bb) -> pw_max ~nvars:nx (struct_tighten a) (struct_tighten bb)
        | And (a, bb) -> pw_min ~nvars:nx (struct_tighten a) (struct_tighten bb)
        | _ -> assert false
      with
      | h when List.for_all (fun (_, r) -> rat_equal r (rconst Q.one)) h -> bound_pw nd
      | h ->
          timed "tighten_callee_struct" ignore;
          if Sys.getenv_opt "STOCHASTIC_HORN_TRACE_STRUCT" <> None then
            prerr_endline
              ("[stochastic-horn struct] node " ^ string_of_int nd.id ^ ": "
              ^ F.to_string (graph ~tau:nx h));
          nd.ub <- nd.ub @ [ graph ~tau:nx h ];
          nd.ver <- nd.ver + 1;
          bound_pw nd
      | exception Unknown r ->
          count ("tighten_unknown_" ^ stop_class r);
          bound_pw nd)
  | _ -> bound_pw nd

(* [refresh nd]: with [tighten_struct_calls], brings [nd]'s bound down to
   its current one-step bound where its children's bounds have changed since
   it was last computed: a predicate application to the callee's bound
   composed with the arguments when that bound is piecewise constant, a
   conditional, maximum or minimum to the operation over its children
   (refreshed first); a supremum or an expectation keeps its bound.  The new
   bound is the minimum of the old one and the one-step bound, stored as the
   graph of that minimum (the same function as the list it replaces when the
   one-step bound is not lower).  Valid as [tighten] is: a node's one-step
   bound lies below its bound, so the minimum still lies above it, and the
   ancestors only see bounds go down.

   Why: [tighten] lowers a node once, when it is fresh, from the callee
   bounds of that moment; a callee refined afterwards (an older frame given
   its cap at a point one step down) left the application at its old bound
   1, and the budget split of the next request at the same randomized
   quantifier divided the cap as if that branch could still take 1.  On a
   fair walk asked at its exact value the step up then got 3/5 where its
   value is 4/5, below the inductive bound. *)
let refresh_memo_key : (int, int list) Hashtbl.t Domain.DLS.key =
  Domain.DLS.new_key (fun () -> Hashtbl.create 64)

let rec refresh (nd : node) : pw =
  let memo = Domain.DLS.get refresh_memo_key in
  let lower_to nx deps h =
    let cur = bound_pw nd in
    Hashtbl.replace memo nd.id deps;
    if List.for_all (fun (_, r) -> rat_equal r (rconst Q.one)) h then cur
    else
      let m = pw_min ~nvars:nx cur h in
      timed "refresh_lower" ignore;
      nd.ub <- [ graph ~tau:nx m ];
      nd.ver <- nd.ver + 1;
      bound_pw nd
  in
  let changed deps =
    match Hashtbl.find_opt memo nd.id with
    | Some d -> not (List.equal Int.equal d deps)
    | None -> true
  in
  match nd.kind with
  | Top -> [ (F.True, rconst Q.one) ]
  | Bot -> [ (F.True, rconst Q.zero) ]
  | Call (_, ts, callee) -> (
      let cb =
        match callee.kind with
        | Ite _ | Or _ | And _ -> struct_tighten callee
        | Call _ -> refresh callee
        | _ -> bound_pw callee
      in
      let deps = [ callee.id; callee.ver ] in
      if not (changed deps) then bound_pw nd
      else
        let const_piece (_, (r : rat)) = P.is_const r.num && P.is_const r.den in
        if not (List.for_all const_piece cb) then (
          Hashtbl.replace memo nd.id deps;
          bound_pw nd)
        else
          match
            List.filter
              (fun (phi, _) -> satisfiable ~site:"tighten_call_pc" ~nvars:nd.dom phi)
              (compose cb ts)
          with
          | h -> lower_to nd.dom deps h
          | exception Unknown _ -> bound_pw nd)
  | Ite (c, a, b) -> (
      let pa = refresh a and pb = refresh b in
      let deps = [ a.id; a.ver; b.id; b.ver ] in
      if not (changed deps) then bound_pw nd
      else
        let nx = nd.dom in
        match
          pw_group
            (List.filter
               (fun (phi, _) -> satisfiable ~site:"ite" ~nvars:nx phi)
               (List.map (fun (phi, r) -> (F.and_ [ c; phi ], r)) pa
               @ List.map (fun (phi, r) -> (F.and_ [ F.not_ c; phi ], r)) pb))
        with
        | h -> lower_to nx deps h
        | exception Unknown _ -> bound_pw nd)
  | Or (a, b) | And (a, b) -> (
      let pa = refresh a and pb = refresh b in
      let deps = [ a.id; a.ver; b.id; b.ver ] in
      if not (changed deps) then bound_pw nd
      else
        let nx = nd.dom in
        match
          match nd.kind with
          | Or _ -> pw_max ~nvars:nx pa pb
          | _ -> pw_min ~nvars:nx pa pb
        with
        | h -> lower_to nx deps h
        | exception Unknown _ -> bound_pw nd)
  | Exists _ | Rnd _ -> bound_pw nd

(* [split ~n r ~l1 ~u1 ~ilo ~ihi ~c]: the cap over (x, z, tau) (tau =
   variable n + 1) whose lower reading is the proportional budget
     D(x, z) = L(x, z) + k(x) (U(x, z) - L(x, z)),
     k(x) = (C(x) - Ilo(x)) / (Ihi(x) - Ilo(x)),
   where z is in the density's support and Ihi(x) > C(x), and D = U
   elsewhere; so L <= D <= U and the integral of D is min(Ihi, C) <= C.
   Requires Ilo <= C (so that 0 <= k <= 1 where Ihi > C >= Ilo).  [l1], [u1]
   are partitions of (x, z); [ilo], [ihi], [c] of x. *)
let split ~n (r : rnd) ~l1 ~u1 ~ilo ~ihi ~c =
  timed "split" @@ fun () ->
  let nvars = n + 1 in
  let z = v n and tau = n + 1 in
  let xs =
    List.concat_map
      (fun (pa, lo) ->
        List.concat_map
          (fun (pb, hi) ->
            (* a product whose first two factors are disjoint is empty
               whatever the third: asked once for the pair, the products
               kept are the same ones in the same order *)
            if not (satisfiable ~site:"split_pair" ~nvars (F.and_ [ pa; pb ]))
            then []
            else
            List.filter_map
              (fun (pc, cc) ->
                let phi = F.and_ [ pa; pb; pc ] in
                if satisfiable ~site:"split_x" ~nvars phi then Some (phi, lo, hi, cc) else None)
              c)
          ihi)
      ilo
  in
  let supp = F.and_ [ le (qc r.lo) z; le z (qc r.hi); F.atom r.density F.Gt ] in
  let parts =
    (List.concat_map
       (fun (pl, l) ->
         List.concat_map
           (fun (pu, u) ->
             (* as above: an empty product of the two bounds' pieces
                leaves every product with a piece of [xs] empty *)
             if not (satisfiable ~site:"split_pair" ~nvars (F.and_ [ pl; pu ]))
             then []
             else
             List.filter_map
               (fun (px, lo, hi, cc) ->
                 let phi = F.and_ [ pl; pu; px ] in
                 if not (satisfiable ~site:"split_piece" ~nvars phi) then None
                 else
                   (* On a piece that pins a variable to a rational (a
                      section of a point cap, x = s0), the five functions
                      are evaluated there: the same values on the piece,
                      and the budget's ratio stays a constant instead of a
                      quotient whose degree grows with every depth (degree
                      8 at depth 4 of a two-step gap problem, which made the
                      reading of the child's bound a decomposition that did
                      not finish in 300 s). *)
                   let l, u, lo, hi, cc =
                     match point_pins phi with
                     | None -> (l, u, lo, hi, cc)
                     | Some sub ->
                         let pin (q : rat) =
                           { num = sub q.num; den = sub q.den }
                         in
                         let pinned = List.map pin [ l; u; lo; hi; cc ] in
                         if List.exists (fun q -> P.is_zero q.den) pinned
                         then (l, u, lo, hi, cc)
                         else (
                           timed "split_pin" ignore;
                           match List.map rat_norm pinned with
                           | [ l; u; lo; hi; cc ] -> (l, u, lo, hi, cc)
                           | _ -> assert false)
                   in
                   let act = F.and_ [ supp; rat_cmp hi F.Gt cc ] in
                   (* where the child's integrals agree on the piece (Ihi =
                      Ilo as functions), L = U almost everywhere and every
                      proportional budget is L; the ratio would divide by the
                      zero function *)
                   let gap = rsub hi lo in
                   let d =
                     if P.is_zero gap.num then l
                     else radd l (rmul (rdiv (rsub cc lo) gap) (rsub u l))
                   in
                   Some
                     ( F.and_
                         [
                           phi;
                           F.or_
                             [
                               F.and_ [ act; graph_eq ~tau d ];
                               F.and_ [ F.not_ act; graph_eq ~tau u ];
                             ];
                         ],
                       phi,
                       graph_reading (F.and_ [ phi; act ]) d
                       @ graph_reading (F.and_ [ phi; F.not_ act ]) u ))
               xs)
           u1)
       l1)
  in
  let cap = F.or_ (List.map (fun (f, _, _) -> f) parts) in
  (* its lower reading, known by construction: the products [phi] are
     pairwise disjoint (products of pieces of partitions), on each the
     cap is the graph of D or U, and outside all of them it holds nowhere
     (reading 1) *)
  note_cap_reading cap ~n:nvars
    (List.concat_map (fun (_, _, f) -> f) parts
    @ [ (F.not_ (F.or_ (List.map (fun (_, phi, _) -> phi) parts)), rconst Q.one) ]);
  cap

(* [exists_linear ~var phi]: a quantifier-free formula equivalent to
   exists x_var. phi over the reals, when x_var occurs in [phi] only with
   degree at most 1; [None] otherwise, or when the case analysis below would
   pass its size limits (then the caller eliminates by another exact means).

   The elimination is the textbook one for a variable occurring linearly
   (Fourier-Motzkin with equalities and parametric coefficients, as in the
   virtual substitution of Loos and Weispfenning, The Computer Journal 36(5),
   1993): negations are pushed to the atoms and a disequality on x_var is
   split into < or >; the formula is put in disjunctive normal form, keeping
   every subformula that does not mention x_var as an opaque conjunct (so a
   large condition on the other variables is never distributed); in each
   cube, every coefficient a(y) of x_var that is not a constant is split by
   its sign (a > 0, a < 0, a = 0, each case adding that atom).  In a case,
   an atom a x + b rel 0 with a = 0 is the atom b rel 0, and otherwise the
   bound x rel' r with r = -b / a and rel' the relation turned when a < 0.
   With an equality x = e, exists x is the cube with e substituted for x
   in every bound (exact: e is a value of x).  Otherwise exists x holds iff
   every lower bound lies below every upper bound, strictly when either is
   strict: the cube's bounds on x define an interval, nonempty exactly then.
   Bounds compare through [rat_cmp], valid because every denominator is a
   coefficient whose sign the case fixes as nonzero. *)
let exists_linear ~var (phi : F.t) : F.t option =
  let exception Decline in
  let max_cubes = 256 and max_params = 3 in
  let mentions f = List.exists (fun p -> List.mem var (P.vars p)) (F.polys f) in
  let neg_rel = function
    | F.Lt -> F.Ge
    | F.Le -> F.Gt
    | F.Eq -> F.Ne
    | F.Ne -> F.Eq
    | F.Ge -> F.Lt
    | F.Gt -> F.Le
  in
  (* disjunctive normal form over the atoms on x and the opaque rest; a cube
     is a list of conjuncts, each an atom on x or a formula without x *)
  let rec dnf pos (f : F.t) : F.t list list =
    if not (mentions f) then [ [ (if pos then f else F.not_ f) ] ]
    else
      match f with
      | F.True | F.False -> assert false
      | F.Not g -> dnf (not pos) g
      | F.Atom (p, rel) -> (
          match if pos then rel else neg_rel rel with
          | F.Ne -> [ [ F.Atom (p, F.Lt) ]; [ F.Atom (p, F.Gt) ] ]
          | r -> [ [ F.Atom (p, r) ] ])
      | F.And fs | F.Or fs -> (
          let conj = match f with F.And _ -> pos | _ -> not pos in
          let parts = List.map (dnf pos) fs in
          if not conj then List.concat parts
          else
            List.fold_left
              (fun acc d ->
                let prod =
                  List.concat_map (fun c1 -> List.map (fun c2 -> c1 @ c2) d) acc
                in
                if List.length prod > max_cubes then (
                  timed "elim_decline_cubes" ignore;
                  raise Decline);
                prod)
              [ [] ] parts)
  in
  let norm (r : rat) =
    match r.den with
    | P.C c -> { num = P.scale (Q.inv c) r.num; den = one }
    | _ -> r
  in
  let elim_cube cube =
    let rest, on_x =
      List.partition_map
        (function
          | F.Atom (p, rel) when List.mem var (P.vars p) -> (
              match P.coeffs_in var p with
              | [| b; a |] -> Right (a, b, rel)
              | _ ->
                  timed "elim_decline_degree" ignore;
                  raise Decline)
          | c -> Left c)
        cube
    in
    let params =
      List.fold_left
        (fun acc (a, _, _) ->
          if P.is_const a || List.exists (P.equal a) acc then acc else a :: acc)
        [] on_x
    in
    if List.length params > max_params then (
      timed "elim_decline_params" ignore;
      raise Decline);
    (* every sign assignment to the parametric coefficients *)
    let cases =
      List.fold_left
        (fun acc a ->
          List.concat_map
            (fun case -> List.map (fun s -> (a, s) :: case) [ -1; 0; 1 ])
            acc)
        [ [] ] params
    in
    List.map
      (fun case ->
        let sign a =
          match a with
          | P.C c -> Q.sign c
          | _ -> snd (List.find (fun (a', _) -> P.equal a a') case)
        in
        let case_atoms = List.map (fun (a, s) -> F.atom a (F.rel_of_sign s)) case in
        (* global-ok: local to one call *)
        let free = ref [] and lows = ref [] and ups = ref [] and eqs = ref [] in
        List.iter
          (fun (a, b, rel) ->
            match sign a with
            | 0 -> free := F.atom b rel :: !free
            | s -> (
                let r = norm { num = P.neg b; den = a } in
                let rel = if s > 0 then rel else match rel with
                  | F.Lt -> F.Gt | F.Le -> F.Ge | F.Gt -> F.Lt | F.Ge -> F.Le
                  | r -> r
                in
                match rel with
                | F.Eq -> eqs := r :: !eqs
                | F.Lt -> ups := (r, true) :: !ups
                | F.Le -> ups := (r, false) :: !ups
                | F.Gt -> lows := (r, true) :: !lows
                | F.Ge -> lows := (r, false) :: !lows
                | F.Ne -> raise Decline (* split by [dnf] *)))
          on_x;
        let derived =
          match !eqs with
          | e :: others ->
              List.map (fun o -> rat_cmp o F.Eq e) others
              @ List.map (fun (l, st) -> rat_cmp l (if st then F.Lt else F.Le) e) !lows
              @ List.map (fun (u, st) -> rat_cmp e (if st then F.Lt else F.Le) u) !ups
          | [] ->
              List.concat_map
                (fun (l, sl) ->
                  List.map
                    (fun (u, su) -> rat_cmp l (if sl || su then F.Lt else F.Le) u)
                    !ups)
                !lows
        in
        F.and_ (rest @ case_atoms @ List.rev !free @ derived))
      cases
  in
  match List.concat_map elim_cube (dnf true phi) with
  | cubes -> Some (F.or_ cubes)
  | exception Decline -> None

let () = exists_linear_ref := fun ~var phi -> exists_linear ~var phi

(* [split_level ~n r ~l1 ~u1 ~ihi ~c]: the water-level budget, another
   budget meeting the same contract as [split] (L <= D <= U, integral of D at
   most C):
     D(x, z) = min(U(x, z), max(L(x, z), theta(x)))  on the density's support
   where Ihi(x) > C(x), with theta(x) in [0, 1] a level at which the
   integral of D equals C(x), and D = U elsewhere.  The level exists: the
   integral is continuous and nondecreasing in theta, Ilo <= C at theta = 0
   and Ihi > C at theta = 1.  Where several levels give the integral C, the
   cap's lower reading is the infimum of their budgets, which still lies
   between L and U and integrates to at most C.  The level is computed
   exactly: the integral of min(U, max(L, theta)) over z is a partition of
   (x, theta), and theta is eliminated from "integral = C /\ tau = D" by
   [exists_linear].  [None] where that is not exact in this representation:
   U or L has a value that depends on z (decided from the values' variables,
   before any integration), the integral refuses, theta does not occur
   linearly, or the elimination declines.

   Why the shape test first: where a value of L (or U) depends on z, the
   boundary L(x, z) = theta of max(L, theta) moves with theta, and the
   integral over z is of degree 2 or more in theta wherever the level
   crosses that value, so the elimination declines and the work is lost; the
   integration itself, over (x, theta, z) with that boundary, is where the
   time goes.  On a two-step gap problem with additive uniform noise (the
   child's bound composed with x + 1/2 + z) one such integration at depth 4
   ran 142 s without returning (1 run, 150 s cap; the proportional budget
   answers the file at depth 4-5 in 5-30 s).  With values constant in z the
   level's boundaries L(x) = theta and U(x) = theta do not mention z, and
   the integral is linear in theta on every piece.

   Why: the proportional budget lowers every outcome by the same fraction of
   its gap to L, so an outcome whose bound is already exact (an older frame
   capped at the query's own value) is pushed below it, and the gap goes to
   the outcomes that do not need it.  On a fair walk with exits on both
   sides asked at its exact value, the point one step above the start split
   its cap 2/5 into 2/15 for the start (whose bound was 1/5) and 2/3 for the
   step up (whose value is 3/5), every older frame took a different cap at
   the start, and adjacent frames never compared.  The water level leaves
   outcomes below it at their bound and cuts only those above it.

   Why [integrate_whole] and not [integrate]: both compute the same
   function, but [integrate] sums the pieces' integrals one piece at a time
   ([pw_add]), and each piece of that sum is a conjunction of one part's
   cell with the complements "not phi" of the other parts' formulas.  The
   theta elimination below puts each conjunction in disjunctive normal form
   and declines past 256 cubes, so on the summed pieces it declined almost
   every time and the budget fell back to the proportional one.  On the
   fair walk above (one variable, so the integral is over x, theta and z)
   the elimination declined on 73 of 75 levels at depth 9 and the
   proportional caps came back (1 run).  With the whole decomposition the
   pieces are conjunctions of sign conditions on its cells, every level was
   eliminated, and the walk was proved at depth 5 within seconds.  The
   whole decomposition over three variables stays cheap here: the values
   of U and L are constant in z (tested above), so the level's boundaries
   L(x) = theta and U(x) = theta do not mention z. *)
let level_density_unmoved = Sys.getenv_opt "STOCHASTIC_HORN_LEVEL_DENSITY_UNMOVED" <> None

let split_level ~n (r : rnd) ~l1 ~u1 ~ihi ~c =
  timed "split_level" @@ fun () ->
  (* the outcome variable z is variable n of [u1] and [l1] *)
  let z_free (f : pw) =
    List.for_all
      (fun (_, (q : rat)) ->
        not (List.mem n (P.vars q.num) || List.mem n (P.vars q.den)))
      f
  in
  if not (z_free u1 && z_free l1) then (
    timed "split_level_decline_z" ignore;
    None)
  else
  (* integration domain: x = 0 .. n-1, theta = n, z = n + 1 *)
  let to_int (f : pw) : pw =
    let m w = if w = n then n + 1 else w in
    List.map
      (fun (phi, (q : rat)) ->
        ( rename m phi,
          { num = subst_poly (fun w -> v (m w)) q.num;
            den = subst_poly (fun w -> v (m w)) q.den } ))
      f
  in
  let theta : pw = [ (F.True, { num = v n; den = one }) ] in
  let nv = n + 2 in
  match
    let m = pw_min ~nvars:nv (to_int u1) (pw_max ~nvars:nv (to_int l1) theta) in
    (* the draw over the integration domain, whose drawn variable is
       z = n + 1: [r]'s density is a polynomial in the caller's z = n, which
       this domain gives to theta.  Integrated with the density unmoved, the
       integrand was weighted by the density at theta instead of z: on a draw
       with density 2z the integral of the integrand theta came out as
       2 theta^2 instead of theta, so on every non-uniform density the level
       solved another equation (the budget still lay between L and U, so no
       answer was wrong, but its integral was not C).  The diagnostic
       STOCHASTIC_HORN_LEVEL_DENSITY_UNMOVED restores the old integral, as
       the property test's mutant. *)
    let r_int =
      if level_density_unmoved then r
      else { r with density = subst_poly (fun w -> if w = n then v (n + 1) else v w) r.density }
    in
    let i = integrate_whole ~n:(n + 1) r_int m in
    (m, i)
  with
  | exception Unknown _ ->
      timed "split_level_none_integral" ignore;
      None
  | m, i -> (
      (* final variables: x, z = n, tau = n + 1, theta = n + 2 *)
      let th = n + 2 in
      let fin w = if w = n then th else if w = n + 1 then n else w in
      let ren_rat (q : rat) =
        { num = subst_poly (fun w -> v (fin w)) q.num;
          den = subst_poly (fun w -> v (fin w)) q.den }
      in
      (* exists distributes over a disjunction, so theta is eliminated from
         each (piece of the integral, piece of the cap, piece of the budget)
         conjunction separately: the normal form of the whole conjunction of
         disjunctions passed the elimination's case limit on a walk whose
         bounds had a dozen pieces *)
      let eqs =
        List.concat_map
          (fun (pi, (ri : rat)) ->
            List.map
              (fun (pc, cc) -> F.and_ [ rename fin pi; pc; rat_cmp (ren_rat ri) F.Eq cc ])
              c)
          i
      in
      let gms =
        List.map
          (fun (psi, q) -> F.and_ [ rename fin psi; graph_eq ~tau:(n + 1) (ren_rat q) ])
          m
      in
      let bounds = F.and_ [ le zero (v th); le (v th) one ] in
      let elim_all () =
        let rec go acc = function
          | [] -> Some (F.or_ (List.rev acc))
          | (e, g) :: rest -> (
              match exists_linear ~var:th (F.and_ [ bounds; e; g ]) with
              | None -> None
              | Some f -> go (f :: acc) rest)
        in
        go [] (List.concat_map (fun e -> List.map (fun g -> (e, g)) gms) eqs)
      in
      match timed "split_level_elim" elim_all with
      | None ->
          timed "split_level_none_elim" ignore;
          None
      | Some f ->
          timed "split_level_some" ignore;
          let z = v n in
          let supp =
            F.and_ [ le (qc r.lo) z; le z (qc r.hi); F.atom r.density F.Gt ]
          in
          let act =
            F.or_
              (List.concat_map
                 (fun (ph, hi) ->
                   List.map (fun (pc, cc) -> F.and_ [ ph; pc; rat_cmp hi F.Gt cc ]) c)
                 ihi)
          in
          let on = F.and_ [ act; supp ] in
          Some (F.or_ [ F.and_ [ on; f ]; F.and_ [ F.not_ on; graph ~tau:(n + 1) u1 ] ]))

let split_level_key =
  Domain.DLS.new_key (fun () -> ref false)

let split_level_on () = Domain.DLS.get split_level_key

(* [weakest_itp q ~n]: the weakest interpolant against the cap [q] (over x =
   0 .. n-1 and tau = n):
     chi = 0 <= tau <= 1 /\ not (exists tau'. B(x, tau, tau')),
     B = Q(x, tau') /\ 0 <= tau' < tau <= 1.
   Three exact ways to eliminate tau', all giving the same set, so the choice
   changes no answer, only the formula that denotes chi and the time
   ([weakest_by]):
   - [By_covering]: the covering of B by single cells keeping (x, tau), one
     decomposition of (x, tau, tau') per round;
   - [By_reading]: with T(x) the set of tau' in [0, 1] where Q holds, a tau'
     of T(x) below tau exists iff T(x) is nonempty with infimum below tau;
     so chi is 0 <= tau <= 1 /\ tau <= inf ({1} u T(x)), the lower reading
     of [q], computed as a partition of x by one decomposition of (x, tau)
     ([read]) and written piecewise;
   - [By_elimination]: [exists_linear] on B, when tau' occurs linearly in Q.
   The reading falls back to the covering where it declines (a lower
   boundary at a root of degree > 1 in tau); the elimination falls back to
   the reading, and then to the covering, where it declines (tau' not
   linear, or the case analysis too large).  Why the reading before the
   covering there: on a two-step gap problem at depth 4 the elimination
   declined for its case count (a disjunctive cap whose normal form passed
   256 cubes), and the covering of that cap (4 variables, 28 kB) did not
   finish in 90 s, while a cap linear in tau is read without lifting in tau.
   Why not always the covering: on every timeout of the stochastic Horn
   census under this leaf the covering took most of a depth's time (97 of
   111 s at depth 2 on one input).  The reading removes that cost, but its
   pieces are cells of a full decomposition, whose formulas made the later
   satisfiability checks over the bound five times dearer (74 s against 13 s
   for the same 134 checks); the elimination keeps chi close to the cap's own
   syntax. *)
let weakest_itp q ~n =
  let chi =
  match FormulaTbl.find_opt weakest_memo (q, n) with
  | Some chi -> chi
  | None ->
      let q' = rename (fun w -> if w = n then n + 1 else w) q in
      let b =
        F.and_ [ q'; le zero (v (n + 1)); lt (v (n + 1)) (v n); le (v n) one ]
      in
      let of_ex ex = F.and_ [ le zero (v n); le (v n) one; F.not_ ex ] in
      let by_cover () = of_ex (cover ~nvars:(n + 2) ~nkeep:(n + 1) b) in
      let by_reading () =
        match cap_lower_reading q ~n with
        | pieces ->
            let tau = { num = v n; den = one } in
            (* tau <= r on a piece whose denominator is nonzero there *)
            Some
              (F.and_
                 [
                   le zero (v n);
                   le (v n) one;
                   F.or_
                     (List.map
                        (fun (phi, r) -> F.and_ [ phi; rat_cmp tau F.Le r ])
                        pieces);
                 ])
        | exception Unknown _ -> None
      in
      let chi =
        match !(weakest_by ()) with
        | By_covering -> by_cover ()
        | By_reading -> (
            match timed "weakest_read" by_reading with
            | Some chi -> chi
            | None -> by_cover ())
        | By_elimination -> (
            match timed "weakest_elim" (fun () -> exists_linear ~var:(n + 1) b) with
            | Some ex -> of_ex ex
            | None -> (
                timed "elim_none_weakest" ignore;
                match timed "weakest_read" by_reading with
                | Some chi -> chi
                | None -> by_cover ()))
      in
      FormulaTbl.add weakest_memo (q, n) chi;
      chi
  in
  (* 0 <= tau <= 1 /\ (no tau' in [0, tau) satisfies the cap) holds at
     every smaller tau in [0, 1] too, since [0, tau'') lies inside [0, tau)
     for tau'' <= tau: the weakest interpolant is downward closed *)
  mark_down_closed chi ~n;
  (* chi is the set 0 <= tau <= L(x), L the lower reading of [q] (no tau' in
     [0, tau) satisfies [q] iff tau <= the infimum of those that do), so its
     upper reading is L whenever L is known *)
  (match known_cap_reading q ~n with
  | Some f -> note_reading chi ~nd:n f
  | None -> ());
  chi

(* [counted_leaf name f]: [f ()], an external leaf's answer, as an option,
   counted for the run report under the current run and search: one
   [leaf_call_NAME] per call, and then either one [leaf_answered_NAME] or one
   [leaf_fail_NAME_REASON] ([leaf_fail_name]).  So for each leaf and search,
   calls = answered + the sum of the failures, and every failure is a call
   passed to the next leaf of the chain.  Counting only adds to the report's
   table: it asks no solver and nothing reads the counts back, so no answer
   depends on them. *)
let counted_leaf name f =
  count ("leaf_call_" ^ name);
  match f () with
  | Ok chi ->
      count ("leaf_answered_" ^ name);
      Some chi
  | Error e ->
      count ("leaf_fail_" ^ name ^ "_" ^ leaf_fail_name e);
      None

(* How the strongest interpolant exists aux. a is computed; set from the
   MuCyc field [stochastic_horn_strongest]. *)
type strongest_by = Strongest_by_covering | Strongest_by_elimination

let strongest_by_key = Domain.DLS.new_key (fun () -> ref Strongest_by_elimination)
let strongest_by () = Domain.DLS.get strongest_by_key

(* Whether the strongest interpolant is taken as the hypograph formula itself
   when that formula has no variable above the value variable (the MuCyc
   field [stochastic_horn_strongest_uncovered]): the covering by single-cell
   projections then has nothing to project and denotes the same set, so the
   interpolant is the same; only its formula differs (the hypograph's own
   atoms instead of cells of a decomposition).  Why: on the two-room heating
   system the strongest search spent 299 s of a 600 s run in two such
   coverings at depth 4. *)
let strongest_uncovered_key = Domain.DLS.new_key (fun () -> ref false)
let strongest_uncovered () = Domain.DLS.get strongest_uncovered_key

(* whether the frame comparison leaves out the predicates no body calls (the
   MuCyc field [stochastic_horn_closure_uncalled]; see the comparison in
   [searcher]) *)
let closure_uncalled_key = Domain.DLS.new_key (fun () -> ref false)
let closure_uncalled () = Domain.DLS.get closure_uncalled_key

(* [strongest_itp a ~na ~n]: the strongest interpolant exists x_{n+1} ..
   x_{na-1}. a over x_0 .. x_n (x_n the value variable), as the covering of
   single-cell projections over x_0 .. x_n.  The auxiliaries are the
   hypograph's value variables, one per bound formula, and each normally
   occurs with degree at most 1 (a bound formula is linear in its value
   variable wherever its pieces have rational values).  Covering [a] itself
   decomposes the space of every auxiliary at once, and lifting over sample
   points with several algebraic coordinates is where such a decomposition
   spends its time: on a two-step gap problem one round over (x, tau, t), with
   twelve quadratic pieces of t in x, did not finish in 90 s.  So, with
   [Strongest_by_elimination], the auxiliaries are first eliminated
   exactly one at a time by [exists_linear], highest first, and the
   auxiliary-free result is covered over x_0 .. x_n alone (0.55 s on the same
   formula); where an elimination declines, [a] is covered as it was.  Both
   ways the result is a covering of the same set, exists aux. a, so only the
   formula denoting the interpolant can differ. *)
(* whether a variable above [n] occurs in [f] *)
let free_above f n = List.exists (fun p -> List.exists (fun w -> w > n) (P.vars p)) (F.polys f)

let strongest_itp a ~na ~n =
  let rec elim f k =
    if k <= n then Some f
    else
      match timed "strongest_elim" (fun () -> exists_linear ~var:k f) with
      | Some f' -> elim f' (k - 1)
      | None ->
          timed "elim_none_strongest" ignore;
          None
  in
  match
    match !(strongest_by ()) with
    | Strongest_by_elimination when na > n + 1 -> elim a (na - 1)
    | _ -> None
  with
  | Some f when !(strongest_uncovered ()) && free_above f n = false -> f
  | Some f -> cover ~nvars:(n + 1) ~nkeep:(n + 1) f
  | None when !(strongest_uncovered ()) && na <= n + 1 && free_above a n = false -> a
  | None -> cover ~nvars:na ~nkeep:(n + 1) a

let itp a ~na q ~n =
  timed "itp" @@ fun () ->
  let coarsen_on () = !(coarsen_budget ()) > 0 || !(coarsen_ladder ()) > 0 in
  (* see [round_values] and [coarsen_merge]; an interpolant (the strongest,
     or MathSAT's after its exact check) is consistent with nothing above
     the cap, so their assumption holds *)
  let coarsen chi =
    let q' = rename (fun w -> if w = n then n + 1 else w) q in
    let b =
      F.and_ [ q'; le zero (v (n + 1)); lt (v (n + 1)) (v n); le (v n) one ]
    in
    let ndis f = match f with F.Or l -> List.length l | _ -> 1 in
    timed "coarsen" (fun () ->
        let chi', nr =
          if !(coarsen_ladder ()) > 0 then
            round_values ~box_grid:!(coarsen_box_grid ()) ~tau:n chi b ~nvars:(n + 2)
              ~ladder:!(coarsen_ladder ())
          else (chi, 0)
        in
        let chi'' =
          if !(coarsen_budget ()) > 0 then
            coarsen_merge ~tau:n chi' b ~nvars:(n + 2) ~budget:!(coarsen_budget ())
          else chi'
        in
        prerr_endline
          (Printf.sprintf "[stochastic-horn coarsen] %d -> %d disjuncts (%d rounded), %d -> %d chars"
             (ndis chi) (ndis chi'') nr
             (String.length (F.to_string chi)) (String.length (F.to_string chi'')));
        chi'')
  in
  let rec go = function
    | [] -> raise (Unknown "no interpolation leaf answered")
    | Strongest :: _ when coarsen_on () -> coarsen (strongest_itp a ~na ~n)
    | Strongest :: _ -> strongest_itp a ~na ~n
    | Weakest :: _ -> weakest_itp q ~n
    | Strongest_dropped :: _ ->
        let q' = rename (fun w -> if w = n then n + 1 else w) q in
        let b =
          F.and_ [ q'; le zero (v (n + 1)); lt (v (n + 1)) (v n); le (v n) one ]
        in
        drop_literals ~tau:n (strongest_itp a ~na ~n) b ~nvars:(n + 2)
    | Cvc5 :: rest -> (
        match counted_leaf "cvc5" (fun () -> cvc5_itp a ~na q ~n) with
        | Some chi -> chi
        | None -> go rest)
    | Yices :: rest -> (
        match counted_leaf "yices" (fun () -> yices_itp a ~na q ~n) with
        | Some chi -> chi
        | None -> go rest)
    | Mathsat :: rest -> (
        match
          timed "mathsat" (fun () -> counted_leaf "mathsat" (fun () -> mathsat_itp a ~na q ~n))
        with
        | Some chi when coarsen_on () -> coarsen chi
        | Some chi -> chi
        | None -> go rest)
    | Farkas :: rest -> (
        match timed "farkas" (fun () -> farkas_itp a ~na q ~n) with
        | Some chi -> chi
        | None -> go rest)
  in
  go !(itp_leaves ())

(* ---------- refinement ---------- *)

(* Whether a predicate application asks its callee for the exact projection
   of its whole cap ([call_request]) rather than a single cell around the
   violation's model; set from the MuCyc field
   [stochastic_horn_exact_requests]. *)
let exact_requests_key = Domain.DLS.new_key (fun () -> ref false)
let exact_requests () = Domain.DLS.get exact_requests_key

(* [eliminate_exact ~nkeep phi]: a quantifier-free formula over
   0 .. nkeep-1 equivalent to exists x_nkeep .. x_top. phi over the reals,
   or [None].  Each step removes one variable by one of two exact steps,
   pins first: a top-level conjunct a * x + b = 0 with [a] a nonzero
   constant ([b] free of x) gives exists x. phi = phi[-b/a / x] (x has that
   value on the set phi denotes, whatever degree x has elsewhere); when no
   variable left to eliminate is so pinned, the highest one is eliminated by
   [exists_linear] (exact where it occurs with degree at most 1).  [None]
   when that declines.  Every step is exact, so the result is a function of
   [phi] alone, and the steps end since each removes a variable. *)
let eliminate_exact ~nkeep (phi : F.t) : F.t option =
  let rec flat = function F.And fs -> List.concat_map flat fs | f -> [ f ] in
  let pin var phi =
    List.find_map
      (function
        | F.Atom (p, F.Eq) -> (
            match P.coeffs_in var p with
            | [| b; P.C a |] when not (Q.equal a Q.zero) ->
                Some (P.scale (Q.neg (Q.inv a)) b)
            | _ -> None)
        | _ -> None)
      (flat phi)
  in
  let rec go phi =
    match phi with
    | F.True | F.False -> Some phi
    | _ -> (
        let vs =
          List.sort_uniq (fun a b -> Int.compare b a)
            (List.filter (fun k -> k >= nkeep) (List.concat_map P.vars (F.polys phi)))
        in
        match vs with
        | [] -> Some phi
        | top :: _ -> (
            match List.find_map (fun k -> Option.map (fun e -> (k, e)) (pin k phi)) vs with
            | Some (k, e) -> go (subst_formula (fun w -> if w = k then e else v w) phi)
            | None -> (
                match exists_linear ~var:top phi with
                | Some phi' -> go phi'
                | None -> None)))
  in
  go phi

(* [call_request ~nkeep phi model]: the request a predicate application
   sends its callee, over the callee's arguments and tau (variables
   0 .. nkeep-1), for phi = (y = t(x) /\ cap(x, tau)) at a violation
   [model].  It meets the projection contract the procedure needs of a
   request ([model] restricted to the kept variables satisfies it, it
   implies exists x. phi, and only finitely many requests arise per phi):
   with [exact_requests], it is exists x. phi itself, computed by
   [eliminate_exact] one disjunct of the cap at a time
   (exists x. (a /\ (d_1 \/ ... \/ d_k)) = \/_i exists x. (a /\ d_i)), so it
   is a function of phi alone; where some disjunct's elimination declines,
   the union of the disjuncts that were eliminated, joined with the
   single-cell projection around the model ([mbp]) unless that union already
   holds at the model, and the single cell alone, as without the field, when
   none was.  Every form contains the model and implies exists x. phi; the
   union is a function of phi and the cell has finitely many values, so
   finitely many requests arise per phi.

   Why: the lower reading of exists x. phi at an argument y is the least cap
   over all states x with t(x) = y, which is exactly what the application's
   bound must meet before the application can succeed, so asking it once
   asks nothing the search would not have to establish anyway; a single cell
   asks it piece by piece, one violation, one callee refinement and one more
   formula in the callee's bound at a time.  Where a state variable that the
   arguments do not determine (an adversary's choice made before a draw)
   enters the cap through the budget's ratio, every budget piece is
   different along it, and on a two-step gap problem with such a push one
   application handled 35 violations at one depth, each adding a formula to
   its callee's bound, until the inclusion checks and readings over that
   bound no longer finished.  A failure of the callee against the larger
   request is still a failure of the application: a witness above the least
   cap at some y is above the cap at some x with t(x) = y.

   The disjuncts of the cap that pin tau to a constant of at least 1 are
   left out, so the exact request is exists x. phi less parts whose cap
   value is at least 1.  This keeps the contract: a violation's model has
   its cap value below the callee's bound, which is at most 1
   ([find_violation] asks 0 <= tau' < tau <= 1), so it lies in a disjunct
   that is kept; the rest still implies exists x. phi; and it is still a
   function of phi.  And it asks the same: a cap of 1 or more bounds nothing
   a bound in [0, 1] must meet, and the weakest interpolant built from the
   request (not exists tau'. Q /\ 0 <= tau' < tau <= 1) is the same set with
   or without those disjuncts.  Why: where the cap reads 1 (the parts of the
   caller's domain its own cap says nothing about), the exact projection
   carried those parts too, and on two-step gap problems they were 97 % of
   the request's tau atoms -- one new translated slice of the state space
   per depth, 4, 15, 72, 260, 588, 1,044, 1,628, 2,340 disjuncts up to
   depth 8 -- each adding guards to the callee's bound that change no
   value, so two frames never compared and a reading over 126 polynomials
   did not finish where the single-cell requests proved the bound at
   depth 5.

   Only a search whose interpolant leaf is the weakest one sends exact
   requests; the others send the single cell as before.  Every search is
   sound on its own whichever projection it sends, so this decides cost
   only.  Why: the weakest leaf's bound is the minimum of the caps it
   received, so one request carrying the whole least cap is what lets it
   reach the inductive bound, while the strongest interpolant does not
   depend on the cap at all (it is the one-step bound), so a larger request
   only widens the region over which a strongest search computes its exact
   iterates.  On the two-room heating system (two state variables) every
   run of the three-search portfolio with exact requests in all three
   searches was killed by a 6 GB memory cap (the last report inside a
   strongest-interpolant covering over five variables), where the base ran
   to its 900 s limit; and a refutation found by the strongest-and-MathSAT
   search at depth 19 took 1.5-2x as long. *)
(* STOCHASTIC_HORN_FIRING: print one line the first time an exact request
   is sent (a census of where the field acts; diagnostic, off by default) *)
let firing_trace = Sys.getenv_opt "STOCHASTIC_HORN_FIRING" <> None
let request_fired = (* global-ok: one diagnostic line per process *) Atomic.make false

(* STOCHASTIC_HORN_REQUEST_TRACE: per request, how many disjuncts were
   eliminated exactly and the first one that declined (diagnostic) *)
let request_trace = Sys.getenv_opt "STOCHASTIC_HORN_REQUEST_TRACE" <> None

let call_request ~nkeep phi (model : Ran.t array) =
  let at_model psi = F.eval_at (sub_model model nkeep) psi in
  (* whether a cap disjunct pins tau (variable nkeep - 1) to a constant
     c >= 1 by a top-level equality atom a tau + b = 0 *)
  let cap_at_least_one d =
    let tau = nkeep - 1 in
    let rec flat = function F.And fs -> List.concat_map flat fs | f -> [ f ] in
    List.exists
      (function
        | F.Atom (p, F.Eq) -> (
            match P.vars p with
            | [ i ] when i = tau && P.degree i p = 1 -> (
                match P.coeffs_in i p with
                | [| P.C b; P.C a |] -> Q.geq (Q.div (Q.neg b) a) Q.one
                | _ -> false)
            | _ -> false)
        | _ -> false)
      (flat d)
  in
  let exact () =
    let rec flat = function F.And fs -> List.concat_map flat fs | f -> [ f ] in
    let conjs = flat phi in
    let disjuncts =
      match List.partition (function F.Or _ -> true | _ -> false) conjs with
      | F.Or ds :: ors, rest ->
          List.filter_map
            (fun d -> if cap_at_least_one d then None else Some (F.and_ ((d :: ors) @ rest)))
            ds
      | _ -> [ phi ]
    in
    let parts = List.map (eliminate_exact ~nkeep) disjuncts in
    if request_trace then
      prerr_endline
        (Printf.sprintf "[stochastic-horn request] %d disjuncts, %d eliminated%s"
           (List.length parts)
           (List.length (List.filter Option.is_some parts))
           (match
              List.find_opt (fun (_, p) -> Option.is_none p) (List.combine disjuncts parts)
            with
           | Some (d, _) ->
               let t = F.to_string d in
               "; first declined: "
               ^ if String.length t > 3000 then String.sub t 0 3000 ^ "..." else t
           | None -> ""));
    let exact_part = F.or_ (List.filter_map Fun.id parts) in
    let has_exact = List.exists Option.is_some parts in
    if firing_trace && has_exact
       && not (Atomic.exchange request_fired true)
    then prerr_endline "[stochastic-horn firing] exact call request";
    if List.for_all Option.is_some parts && at_model exact_part then (
      count "request_exact";
      exact_part)
    else if has_exact then (
      (* the disjuncts whose elimination declined are asked through the
         cell around the model, as without the field *)
      count "request_partial";
      if at_model exact_part then exact_part
      else F.or_ [ exact_part; mbp ~nkeep phi model ])
    else (
      count "request_cell";
      mbp ~nkeep phi model)
  in
  let weakest_search =
    match !(itp_leaves ()) with Weakest :: _ -> true | _ -> false
  in
  if !(exact_requests ()) && weakest_search then timed "request_exact" exact
  else mbp ~nkeep phi model

type outcome = Success | Failure of F.t

(* ---------- relative-inductive zero lemmas (off by default) ---------- *)

(* Whether a blocked 0-obligation at a call is generalised by relative
   induction (the MuCyc field [stochastic_horn_zero_induct]; see
   [induct_zero] and [add_zero]). *)
let zero_induct_key = Domain.DLS.new_key (fun () -> ref false)
let zero_induct () = Domain.DLS.get zero_induct_key

(* Whether a minimum asks first the child that met an earlier request in the
   region of the current violation (the MuCyc field
   [stochastic_horn_min_prefer]); [min_pref_key] maps a minimum node's id to
   the regions of the last 64 requests a child met, newest first, with that
   child's id.  Only the order of the two asks changes, never what is
   checked.  Why: on the two-room system with a minimising controller, the
   minimum asked the branch "heat room 2" first everywhere, and on the states
   where room 1 must be heated it failed, leaving a witness, before the other
   branch was asked; depth 3 then read bounds of 124 polynomials. *)
let min_prefer_key = Domain.DLS.new_key (fun () -> ref false)
let min_prefer () = Domain.DLS.get min_prefer_key
let min_pref_key : (int, (F.t * int) list) Hashtbl.t Domain.DLS.key =
  Domain.DLS.new_key (fun () -> Hashtbl.create 16)

(* the zero lemmas learnt so far, as (predicate, its arity, region over its
   arguments); every one of them is offered to each new frame ([push_zero]) *)
let zero_lemmas_key : (int * int * F.t) list ref Domain.DLS.key =
  Domain.DLS.new_key (fun () -> ref [])

(* the regions that a split produced ([push_zero]); they are not split again.
   Why: on an integer countdown the split of a split of ... produced a new
   bounded lemma at every depth (0 above k), each held only by the older
   frames, and the frames never closed (a file decided in 0.4 s ran to depth
   32) *)
let zero_split_born_key : (string, unit) Hashtbl.t Domain.DLS.key =
  Domain.DLS.new_key (fun () -> Hashtbl.create 16)

(* the bound formulas that are zero lemmas (added by [add_zero]): the
   relative-induction checks read only these of a root's bound -- reading
   fewer formulas makes a bound larger, so a check can only fail more often,
   the safe direction -- because the other formulas of a strongest search's
   bound are whole partitions whose hypographs made single checks run for
   minutes *)
let zero_formulas_key : unit FormulaTbl.t Domain.DLS.key =
  Domain.DLS.new_key (fun () -> FormulaTbl.create 64)

(* the zero-lemma regions each root (by node id) carries *)
let zero_regions_key : (int, F.t list) Hashtbl.t Domain.DLS.key =
  Domain.DLS.new_key (fun () -> Hashtbl.create 64)

(* (node id, region) pairs known to carry the lemma "0 on region" *)
let zero_memo_key : (int * string, unit) Hashtbl.t Domain.DLS.key =
  Domain.DLS.new_key (fun () -> Hashtbl.create 64)

(* [positive_formula nd env fresh ~self]: an existential formula over the
   query variables (the node's own variables mapped by [env], the draws,
   suprema and value variables numbered from [!fresh] up) that is
   satisfiable at a point x iff the one-step value of [nd] at x, computed
   from the current bounds of the predicate roots its calls point to, can be
   positive -- with every call of predicate i additionally read as 0 on the
   region r when [self] is [Some (i, r)].  Exact for every constructor but the
   draw, where "some draw in the closed support with positive density gives a
   positive value" stands for "the expectation is positive": implied by it,
   so the formula can only be satisfiable more often, the safe direction for
   [zero_check].  A call's bound is positive at its arguments iff some value
   tau > 0 lies below every formula's upper reading there ([hyp]). *)
let rec positive_formula ?abs (nd : node) (env : P.t array) (fresh : int ref)
    ~(self : (int * F.t) option) : F.t =
  let pos c env = positive_formula ?abs c env fresh ~self in
  match nd.kind with
  | Top -> F.True
  | Bot -> F.False
  | Or (a, b) -> F.or_ [ pos a env; pos b env ]
  | And (a, b) -> F.and_ [ pos a env; pos b env ]
  | Ite (c, a, b) ->
      let c = subst_formula (fun w -> env.(w)) c in
      F.or_ [ F.and_ [ c; pos a env ]; F.and_ [ F.not_ c; pos b env ] ]
  | Exists a ->
      let z = !fresh in
      incr fresh;
      pos a (Array.append env [| v z |])
  | Rnd (r, a) ->
      let z = !fresh in
      incr fresh;
      let env' = Array.append env [| v z |] in
      F.and_
        [
          le (qc r.lo) (v z);
          le (v z) (qc r.hi);
          F.atom (subst_poly (fun w -> env'.(w)) r.density) F.Gt;
          pos a env';
        ]
  | Call (j, ts, callee) ->
      let args = Array.map (subst_poly (fun w -> env.(w))) ts in
      let t = !fresh in
      ignore t;
      (* the zero-lemma formulas of the callee's bound say exactly "0 on the
         union of its lemma regions" ([add_zero]), so its value is read as
         positive at the arguments iff they lie outside that union (the base
         frame is 0 everywhere): the same reading as the formulas' hypograph,
         without its value variable.  Why: on the two-room safe-set query one
         such check over 19 variables (a value variable per call) ran 205 s *)
      let h =
        match (abs, callee.kind) with
        | Some regions_of, _ ->
            (* the absolute reading: the callee's frame is ignored and the
               call is read as positive outside the given regions of its
               predicate (a closure question, true at every depth) *)
            F.not_ (F.or_ (List.map (fun r -> subst_formula (fun w -> args.(w)) r) (regions_of j)))
        | None, Bot -> F.False
        | None, _ ->
            let regions =
              Option.value ~default:[] (Hashtbl.find_opt (Domain.DLS.get zero_regions_key) callee.id)
            in
            F.not_ (F.or_ (List.map (fun r -> subst_formula (fun w -> args.(w)) r) regions))
      in
      let outside =
        match self with
        | Some (i, r) when i = j -> [ F.not_ (subst_formula (fun w -> args.(w)) r) ]
        | _ -> []
      in
      F.and_ (h :: outside)

(* [zero_check nd ~pred ~region ~self]: whether the one-step value of the
   root [nd] (of predicate [pred]) is 0 everywhere on [region], from the
   current bounds of the roots below and, with [self], the lemma "0 on
   region" assumed of the calls of [pred] (relative induction, as in IC3).
   Decided as unsatisfiability of region /\ [positive_formula]; an undecided
   query counts as satisfiable, so [true] is only ever answered exactly. *)
let zero_check (nd : node) ~pred ~region ~self =
  let m = nd.dom in
  let fresh = ref (m + 1) in
  timed "zero_induct_check" @@ fun () ->
  match
    let p =
      positive_formula nd (Array.init m (fun w -> v w)) fresh
        ~self:(if self then Some (pred, region) else None)
    in
    satisfiable ~site:"zero_induct" ~nvars:!fresh (F.and_ [ region; p ])
  with
  | b -> not b
  | exception (Unknown _ | Cad.Ran.Degenerate | Cad.Ran.Nullified) -> false

(* the roots of predicate [pred] that the calls in [nd]'s body point to *)
let callee_roots (nd : node) ~pred =
  let acc = ref [] in
  let rec go (c : node) =
    match c.kind with
    | Top | Bot -> ()
    | Or (a, b) | And (a, b) | Ite (_, a, b) -> go a; go b
    | Exists a | Rnd (_, a) -> go a
    | Call (j, _, callee) ->
        if j = pred && not (List.exists (fun (d : node) -> d.id = callee.id) !acc)
        then acc := callee :: !acc
  in
  (match nd.kind with Call _ -> () | _ -> go nd);
  !acc

(* [add_zero nd ~pred ~region]: adds the lemma "0 on region, 1 elsewhere" to
   the root [nd] of predicate [pred] and, first, to the roots below it, each
   only where it is checked: a root takes it when its one-step value is 0 on
   the region from the bounds of the roots below, the lemma counted among
   those bounds exactly when every root below took it (otherwise the check
   is made without it).  Returns whether [nd] carries the lemma.  Sound: by
   induction from the base frame (the bottom, 0 everywhere), every root that
   takes the lemma has a one-step value 0 on the region from bounds that lie
   above the true values of the frame below, so "0 on region" lies above the
   frame's true values there, and the frame's bound stays above its one-step
   bound (the trace condition): the lemma only lowers a bound to a function
   that still lies above the one-step bound of the frame below. *)
let rec add_zero (nd : node) ~pred ~region =
  match nd.kind with
  | Bot -> true
  | _ -> (
      let tbl = Domain.DLS.get zero_memo_key in
      let key = (nd.id, F.to_string region) in
      match Hashtbl.find_opt tbl key with
      | Some () -> true
      | None ->
          let below = callee_roots nd ~pred in
          let self = List.for_all (fun c -> add_zero c ~pred ~region) below in
          let ok = zero_check nd ~pred ~region ~self in
          if ok then (
            put_zero nd ~region;
            timed "zero_induct_added" ignore);
          ok)

(* [put_zero nd ~region]: adds "0 on region" to the root [nd]'s bound
   without a check (the caller has established it) and memoises it *)
and put_zero (nd : node) ~region =
  let tbl = Domain.DLS.get zero_memo_key in
  let key = (nd.id, F.to_string region) in
  if not (Hashtbl.mem tbl key) then (
    let m = nd.dom in
    (* one formula per root for all its zero lemmas, "0 on the union
       of their regions": every formula of a bound costs a piece
       product in each reading of the bound, and the lemmas of the
       two-room system came in tens of cubes *)
    let regions = Domain.DLS.get zero_regions_key in
    let union = region :: Option.value (Hashtbl.find_opt regions nd.id) ~default:[] in
    Hashtbl.replace regions nd.id union;
    let chi =
      F.and_
        [ le zero (v m); le (v m) one; F.or_ [ F.not_ (F.or_ union); le (v m) zero ] ]
    in
    mark_down_closed chi ~n:m;
    let ftbl = Domain.DLS.get zero_formulas_key in
    nd.ub <- chi :: List.filter (fun c -> not (FormulaTbl.mem ftbl (c, m))) nd.ub;
    FormulaTbl.replace ftbl (chi, m) ();
    nd.ver <- nd.ver + 1;
    Hashtbl.replace tbl key ())

(* ---------- closed zero sets (the field [stochastic_horn_zero_closed]) ----------

   A zero lemma "0 on Z" learnt by relative induction ([induct_zero]) holds
   of the frame it was checked at, and of the frames above it only when it
   passes their checks: on the diverging loop "x > k - 1" is 0 at the k-th
   unfolding only (k rounds do not reach the exit from there), every frame
   carried its own such lemma, and the frames never became equal.  A lemma
   whose region (with the other closed regions of its predicate) is closed
   -- from every point of it, every draw in the support with positive
   density and every branch leads into the union again or to 0, never to
   the top -- is 0 at every depth, so it is true of the least model and is
   added to every frame without a check ([put_zero]).  A lemma that is not
   closed is bounded by its frame; inside the strict budget's attempt its
   request is declined ([Zero_frame_bounded]), and the proportional budget
   asks instead.  The closure question is [positive_formula] read
   absolutely: a call is positive outside its predicate's candidate regions,
   whatever the callee's frame says. *)

exception Zero_frame_bounded

(* whether closure is checked (the MuCyc field) *)
let zero_closed_key = Domain.DLS.new_key (fun () -> ref false)
let zero_closed () = Domain.DLS.get zero_closed_key

(* how many strict-budget attempts are in flight, per search of a
   portfolio: the searches of a sliced portfolio are fibers of one domain
   that pause anywhere, so a count shared by them would let one search see
   another's attempt (and raise where nothing catches) *)
let strict_active_key : (int, int ref) Hashtbl.t Domain.DLS.key =
  Domain.DLS.new_key (fun () -> Hashtbl.create 4)

let strict_active () =
  let tbl = Domain.DLS.get strict_active_key in
  let i = !(Domain.DLS.get stats_search_key) in
  match Hashtbl.find_opt tbl i with
  | Some r -> r
  | None ->
      let r = ref 0 in
      Hashtbl.replace tbl i r;
      r

(* a diagnostic, off by default: with STOCHASTIC_HORN_ZERO_CLOSED_LENIENT
   set, a lemma that is not closed declines the strict attempt only once some
   zero lemma of its predicate has failed to pass to a newer frame (the
   bounded-horizon pattern seen once), so the first lemma of a predicate is
   kept even when it is not closed, as the safe-box lemma of the two-room
   system, whose split around its counterexample is what is closed *)
let zero_closed_lenient = Sys.getenv_opt "STOCHASTIC_HORN_ZERO_CLOSED_LENIENT" <> None

(* the predicates one of whose zero lemmas failed to pass to a newer frame *)
let zero_push_failed_key : (int, unit) Hashtbl.t Domain.DLS.key =
  Domain.DLS.new_key (fun () -> Hashtbl.create 4)

(* the regions proved closed, per predicate *)
let zero_true_key : (int, F.t list) Hashtbl.t Domain.DLS.key =
  Domain.DLS.new_key (fun () -> Hashtbl.create 16)

let zero_true_of j =
  Option.value ~default:[] (Hashtbl.find_opt (Domain.DLS.get zero_true_key) j)

(* [closed_check nd ~pred ~cand ~cube]: whether no point of [cube] has a
   positive one-step value of [nd] (a root of [pred], read for its body
   only) when every call of [pred] is read as 0 exactly on the union of
   [cand] and every call of another predicate as 0 exactly on its closed
   regions.  Undecided counts as not closed. *)
let closed_check (nd : node) ~pred ~cand ~cube =
  let m = nd.dom in
  let fresh = ref (m + 1) in
  let regions_of j = if j = pred then cand else zero_true_of j in
  timed "zero_closed_check" @@ fun () ->
  match
    let p = positive_formula ~abs:regions_of nd (Array.init m (fun w -> v w)) fresh ~self:None in
    satisfiable ~site:"zero_closed" ~nvars:!fresh (F.and_ [ cube; p ])
  with
  | b -> not b
  | exception (Unknown _ | Cad.Ran.Degenerate | Cad.Ran.Nullified) -> false

(* [close_zero nd ~pred ~region]: whether [region] is part of a closed union
   of candidate regions of [pred]: the candidates are the closed regions
   known, the zero lemmas offered so far and [region]; a candidate whose
   successors leave the union of the others is dropped until none is
   (Houdini, Flanagan and Leino, FME 2001: the greatest closed subfamily).
   The survivors are recorded as closed and added to every frame below and
   at [nd] ([put_zero]).  Guarantee: with U the union of the survivors and
   T_j the closed regions of the other predicates (closed without U), the
   function 0 on U and on every T_j and 1 elsewhere is a pre-fixpoint of the
   one-step operator (on U the one-step value is 0 because no draw with
   positive density and no branch reaches the top or a positive call), so
   the least model is 0 on U: the lemma lowers no frame below the least
   model, and added to every frame it keeps the trace condition. *)
let close_zero (nd : node) ~pred ~region =
  let key r = F.to_string r in
  let known = zero_true_of pred in
  if List.exists (fun r -> key r = key region) known then true
  else
    let offered =
      List.filter_map
        (fun (p, a, r) -> if p = pred && a = nd.dom then Some r else None)
        !(Domain.DLS.get zero_lemmas_key)
    in
    let cands =
      List.fold_left
        (fun acc r -> if List.exists (fun r' -> key r' = key r) acc then acc else acc @ [ r ])
        [] (known @ offered @ [ region ])
    in
    let rec houdini cs =
      let cs' = List.filter (fun c -> closed_check nd ~pred ~cand:cs ~cube:c) cs in
      if List.length cs' = List.length cs then cs else houdini cs'
    in
    let survivors = houdini cands in
    let closed = List.exists (fun r -> key r = key region) survivors in
    let fresh_ones = List.filter (fun r -> not (List.exists (fun k -> key k = key r) known)) survivors in
    if fresh_ones <> [] then begin
      Hashtbl.replace (Domain.DLS.get zero_true_key) pred (known @ fresh_ones);
      (* every frame from [nd] down takes them *)
      let rec down (c : node) =
        match c.kind with
        | Bot -> ()
        | _ ->
            List.iter (fun r -> put_zero c ~region:r) fresh_ones;
            List.iter down (callee_roots c ~pred)
      in
      down nd;
      let lemmas = Domain.DLS.get zero_lemmas_key in
      List.iter
        (fun r ->
          if not (List.exists (fun (p, _, r') -> p = pred && key r' = key r) !lemmas) then
            lemmas := (pred, nd.dom, r) :: !lemmas)
        fresh_ones
    end;
    if Sys.getenv_opt "STOCHASTIC_HORN_TRACE" <> None then
      prerr_endline
        (Printf.sprintf "[stochastic-horn closed] pred %d node %d: %s %s (%d of %d candidates closed)"
           pred nd.id (F.to_string region) (if closed then "closed" else "frame-bounded")
           (List.length survivors) (List.length cands));
    closed

(* [zero_counterexample nd ~pred ~region]: a point of [region] (rational
   coordinates, the lower ends of the model's isolating intervals) at which
   the one-step value of the root [nd] can be positive from the bounds below
   with the lemma assumed of the recursive calls, or [None]; with
   [restrict], a point of [region] /\ [restrict], the lemma assumed still
   being "0 on region" *)
let zero_counterexample ?restrict (nd : node) ~pred ~region =
  let m = nd.dom in
  let fresh = ref (m + 1) in
  match
    let p =
      positive_formula nd (Array.init m (fun w -> v w)) fresh ~self:(Some (pred, region))
    in
    sat_at "zero_induct_cex" ~nvars:!fresh
      (F.and_ (match restrict with None -> [ region; p ] | Some r -> [ r; region; p ]))
  with
  | S.Sat md when Array.length md >= m ->
      Some (Array.init m (fun j -> fst (Ran.bounds md.(j))))
  | _ -> None
  | exception (S.Unknown _ | Unknown _ | Cad.Ran.Degenerate | Cad.Ran.Nullified) -> None

(* [split_zero nd ~pred ~region]: when a lemma "0 on region" fails to pass
   to the root [nd] of a newer frame, its counterexample x* (a point of the
   region where the one-step value can be positive) is excluded the way the
   generalisation of a counterexample does it in IC3 for linear arithmetic:
   for each coordinate j, the cubes region /\ x_j >= c and region /\ x_j <= c
   with the threshold c moved from x*_j by bisection (eight halvings over a
   distance of 4) to the weakest value at which the cube is relatively
   inductive at [nd] ([zero_check] with the cube assumed of the recursive
   calls); the cubes found are returned (each is then added where it is
   checked, [add_zero]).  Why: the lemma "0 on the safe box", true at the
   first frame, fails at the second at the corner from which a room can
   leave the box, and the cubes x1 >= c1, x2 >= c2 around that corner are the
   ones whose union is closed. *)
let split_zero (nd : node) ~pred ~region =
  match zero_counterexample nd ~pred ~region with
  | None -> []
  | Some xs ->
      let m = nd.dom in
      (* an empty cube passes every check and says nothing *)
      let ok r =
        satisfiable ~site:"zero_split_nonempty" ~nvars:m r
        && zero_check nd ~pred ~region:r ~self:true
      in
      List.concat
        (List.init m (fun j ->
             List.filter_map
               (fun up ->
                 let cube c =
                   F.and_ [ region; (if up then le (qc c) (v j) else le (v j) (qc c)) ]
                 in
                 (* the far end: the first of distances 4, 2, 1, 1/2, 1/4
                    at which the cube is non-empty and passes *)
                 let rec far_end d k =
                   if k = 0 then None
                   else
                     let c = if up then Q.add xs.(j) d else Q.sub xs.(j) d in
                     if ok (cube c) then Some c else far_end (Q.div d (Q.of_int 2)) (k - 1)
                 in
                 match far_end (Q.of_int 4) 5 with
                 | None -> None
                 | Some far ->
                   (* bad end [b] (fails, or is the counterexample), good end [g] *)
                   let rec bis b g k =
                     if k = 0 then g
                     else
                       let mid = Q.div (Q.add b g) (Q.of_int 2) in
                       if ok (cube mid) then bis b mid (k - 1) else bis mid g (k - 1)
                   in
                   Some (cube (bis xs.(j) far 8)))
               [ true; false ]))

(* [push_zero roots]: offers every zero lemma learnt so far to the new roots
   of a frame (lemma propagation, as in IC3 and Spacer): each root takes it
   where [add_zero] checks it; a lemma that fails is replaced by the cubes
   [split_zero] finds around its counterexample, where they pass *)
let push_zero (roots : node array) =
  if !(zero_induct ()) then begin
    let lemmas = Domain.DLS.get zero_lemmas_key in
    let next =
      List.concat_map
        (fun ((pred, arity, region) as l) ->
          if pred < Array.length roots && roots.(pred).dom = arity then
            if
              (!(zero_closed ())
              && List.exists (fun r -> F.to_string r = F.to_string region) (zero_true_of pred)
              && (put_zero roots.(pred) ~region; true))
              || add_zero roots.(pred) ~pred ~region
            then [ l ]
            else
              let () = Hashtbl.replace (Domain.DLS.get zero_push_failed_key) pred () in
              (* the lowest frame that does not take the lemma although every
                 frame below it does: the counterexample is taken there,
                 relative to bounds that carry the lemma *)
              let tbl = Domain.DLS.get zero_memo_key in
              let carries (c : node) =
                (match c.kind with Bot -> true | _ -> false)
                || Hashtbl.mem tbl (c.id, F.to_string region)
              in
              let rec first_fail (nd : node) =
                match List.find_opt (fun c -> not (carries c)) (callee_roots nd ~pred) with
                | Some c -> first_fail c
                | None -> nd
              in
              let at = first_fail roots.(pred) in
              let born = Domain.DLS.get zero_split_born_key in
              if Hashtbl.mem born (F.to_string region) then zero_horizon () := true;
              let cubes =
                if Hashtbl.mem born (F.to_string region) then [] else split_zero at ~pred ~region
              in
              List.iter (fun r -> Hashtbl.replace born (F.to_string r) ()) cubes;
              (* each cube is added bottom-up; a second pass lets cubes whose
                 union is closed support each other in the newer frames *)
              List.iter (fun r -> ignore (add_zero roots.(pred) ~pred ~region:r)) cubes;
              ignore (List.filter (fun r -> add_zero roots.(pred) ~pred ~region:r) cubes);
              (* the cubes taken at the failing frame are remembered, so that
                 later frames are offered them although this one may not
                 take them yet *)
              let kept = List.filter (fun r -> Hashtbl.mem tbl (at.id, F.to_string r)) cubes in
              if Sys.getenv_opt "STOCHASTIC_HORN_TRACE" <> None then
                prerr_endline
                  (Printf.sprintf "[stochastic-horn induct] push failed at node %d (first failing node %d): %s split into %d cubes, %d added: %s"
                     roots.(pred).id at.id (F.to_string region) (List.length cubes) (List.length kept)
                     (String.concat " | " (List.map F.to_string kept)));
              (* the cubes replace the failed lemma; with none, it stays
                 offered (it holds in the older frames and may pass later) *)
              if kept = [] then [ l ] else List.map (fun r -> (pred, arity, r)) kept
          else [ l ])
        !lemmas
    in
    (* duplicates by text are dropped *)
    lemmas :=
      List.fold_left
        (fun acc ((p, _, r) as l) ->
          if List.exists (fun (p', _, r') -> p = p' && F.to_string r = F.to_string r') acc then acc
          else acc @ [ l ])
        [] next
  end

(* [induct_zero ~pred callee psi]: when [psi], a request to [callee] (the
   root of [pred], over its m variables and tau = m), is a 0-obligation
   on a cube R -- the strict budget's request "this predicate is 0 there",
   a counterexample to induction found by the search -- R is generalised by
   relative induction as in IC3 (Bradley, VMCAI 2011; the inductive
   generalisation of Spacer, Komuravelli et al., CAV 2014): each literal is
   dropped in turn and kept dropped while the one-step value of [callee] is
   0 on the larger cube from the bounds below with the larger lemma itself
   assumed of the recursive calls ([zero_check] with [~self:true]); the
   result is added where it is checked ([add_zero]) and remembered for the
   newer frames ([push_zero]).  One satisfiability question per literal and
   per frame; nothing is iterated to a fixpoint.  Why: on the two-room
   heating system every frame carried the bounds the threshold needed on the
   initial region but never "0 on the safe set" as one region, so the frames
   did not close; the safe set there is a union of a few cubes on each of
   which the controller's successors stay inside the union. *)
let induct_zero ~pred ?(point = [||]) (callee : node) psi =
  let m = callee.dom in
  let conj = match psi with F.And fs -> fs | f -> [ f ] in
  let mentions_tau f = List.exists (fun p -> List.mem m (P.vars p)) (F.polys f) in
  let tau_part, region = List.partition mentions_tau conj in
  if
    m = 0 || region = [] || tau_part = []
    || satisfiable ~site:"induct" ~nvars:(m + 1) (F.and_ (psi :: [ lt zero (v m) ]))
  then false
  else
    let ok lits = zero_check callee ~pred ~region:(F.and_ lits) ~self:true in
    (* an equality is two inequalities, so that each side can be dropped or
       moved on its own *)
    let region =
      List.concat_map
        (function
          | F.Atom (p, F.Eq) -> [ F.atom p F.Le; F.atom p F.Ge ]
          | a -> [ a ])
        region
    in
    (* when the counterexample's cell is not relatively inductive (it
       reaches points from which the value is positive), the cell is cut to
       a small box around the counterexample's point, the request's own
       state: IC3 starts its generalisation from that state, not from a
       region around it *)
    let ok0 = ok region in
    let boxed = (not ok0) && Array.length point = m in
    let region =
      if not boxed then region
      else
        let eps = Q.of_ints 1 64 in
        region
        @ List.concat
            (List.init m (fun j ->
                 let lo, hi = Ran.bounds point.(j) in
                 [ le (qc (Q.sub lo eps)) (v j); le (v j) (qc (Q.add hi eps)) ]))
    in
    let first = if boxed then ok region else ok0 in
    if Sys.getenv_opt "STOCHASTIC_HORN_TRACE" <> None then
      prerr_endline
        (Printf.sprintf "[stochastic-horn induct] offered: pred %d node %d, %d literals, %s" pred
           callee.id (List.length region) (if first then "relatively inductive" else "not"));
    if not first then false
    else (
      let kept =
        List.fold_left
          (fun kept a ->
            let without = List.filter (fun b -> b != a) kept in
            if ok without then without else kept)
          region region
      in
      (* each remaining inequality p ~ 0 is then moved outward (p + d >= 0,
         p - d <= 0) by the largest d among sums of 1, 1/2, ..., 1/64 that
         keeps the check: the literal's bound is weakened as far as relative
         induction allows, as an interval generalisation of IC3 does for
         linear arithmetic.  Why: the cells of the counterexamples carry
         bounds at the successor points they came from (a room at 18.6),
         while the cubes whose union is closed have their bounds at the edge
         of the zero set (about 17.9) *)
      let weaken kept a =
        let shift d =
          match a with
          | F.Atom (p, ((F.Ge | F.Gt) as r)) -> Some (F.atom (P.add p (qc d)) r)
          | F.Atom (p, ((F.Le | F.Lt) as r)) -> Some (F.atom (P.sub p (qc d)) r)
          | _ -> None
        in
        let others = List.filter (fun b -> b != a) kept in
        let rec go d step k =
          if k = 0 then d
          else
            let d' = Q.add d step in
            match shift d' with
            | Some a' when ok (a' :: others) -> go d' (Q.div step (Q.of_int 2)) (k - 1)
            | _ -> go d (Q.div step (Q.of_int 2)) (k - 1)
        in
        match shift Q.zero with
        | None -> kept
        | Some _ -> (
            let d = go Q.zero Q.one 7 in
            if Q.equal d Q.zero then kept
            else match shift d with Some a' -> a' :: others | None -> kept)
      in
      let kept = List.fold_left weaken kept kept in
      let r = F.and_ kept in
      (* with [zero_closed]: a closed region is added to every frame; one
         that is not, offered inside the strict budget's attempt, declines
         that attempt (it would leave a lemma bounded by this frame) *)
      if !(zero_closed ()) && not (close_zero callee ~pred ~region:r) then begin
        if
          !(strict_active ()) > 0
          && ((not zero_closed_lenient) || Hashtbl.mem (Domain.DLS.get zero_push_failed_key) pred)
        then (
          count "zero_frame_bounded_declined";
          raise Zero_frame_bounded)
      end;
      let added = add_zero callee ~pred ~region:r in
      let lemmas = Domain.DLS.get zero_lemmas_key in
      if added && not (List.exists (fun (p, _, r') -> p = pred && F.to_string r' = F.to_string r) !lemmas)
      then lemmas := (pred, m, r) :: !lemmas;
      if Sys.getenv_opt "STOCHASTIC_HORN_TRACE" <> None then
        prerr_endline
          (Printf.sprintf "[stochastic-horn induct] pred %d node %d: cube of %d literals -> %d, %s: %s"
             pred callee.id (List.length region) (List.length kept)
             (if added then "added" else "not added below")
             (F.to_string r));
      added)

(* [refine node q]: see the header.  Lowers [ub] fields only, each time to
   the minimum with an interpolant computed when the one-step bound is below
   the cap, so every node's bound stays above the one-step bound of its
   children's bounds (the trace condition). *)
(* how many of a bound's newest formulas [strengthen] compares a new one with *)
(* [anchor_reading ~z nd]: for the query-anchored budget, the query's cap
   composed with the arguments of every application of the query's
   predicate that [nd] reaches through conditionals alone, as two partitions
   of [nd]'s domain [(lo, hi)]: both equal to that composed cap where the
   cap constrains (a value below 1), and [lo] = 0, [hi] = 1 everywhere else
   (the free part, which the budget leaves to the proportional split).  Only
   an application whose arguments do not mention the drawn variable [z] is
   anchored: its composed cap is then constant along the draw (the shape of
   a weighted sum over discrete outcomes), while an argument moving with
   the draw meets a point cap on a set of measure zero, where holding it
   changes no integral and only adds pieces.  [None] when nothing is
   anchored.  Assumes [query_anchor] holds the running search's query;
   reads no bound, so it decides nothing about the child's value. *)
let rec anchor_reading ~z (nd : node) : (pw * pw) option =
  match (!(query_anchor ()), nd.kind) with
  | Some (init, a), Call (j, ts, _)
    when j = init && Array.for_all (fun t -> not (List.mem z (P.vars t))) ts ->
      let f = compose a ts in
      let one = rconst Q.one in
      if List.for_all (fun (_, r) -> rat_equal r one) f then None
      else
        Some
          ( List.map (fun (phi, r) -> (phi, if rat_equal r one then rconst Q.zero else r)) f,
            f )
  | Some _, Ite (c, a, b) -> (
      match (anchor_reading ~z a, anchor_reading ~z b) with
      | None, None -> None
      | ra, rb ->
          let free = ([ (F.True, rconst Q.zero) ], [ (F.True, rconst Q.one) ]) in
          let la, ha = Option.value ra ~default:free
          and lb, hb = Option.value rb ~default:free in
          let side c' f = List.map (fun (phi, r) -> (F.and_ [ c'; phi ], r)) f in
          let keep f =
            pw_group
              (List.filter (fun (phi, _) -> satisfiable ~site:"anchor" ~nvars:nd.dom phi) f)
          in
          Some
            ( keep (side c la @ side (F.not_ c) lb),
              keep (side c ha @ side (F.not_ c) hb) ))
  | _ -> None

let prune_window = 16

let rec refine (node : node) (q : F.t) : outcome =
  let n = node.dom in
  tick ();
  count ("call_" ^ kind_name node.kind);
  if
    let a, na = hyp node.ub ~xs:(ident n) ~tau:n ~fresh:(n + 1) ~strict:false in
    match find_violation a ~na q ~n with
    | None -> true
    | Some m ->
        node.pts <- sub_model m (n + 1) :: List.filteri (fun i _ -> i < 15) node.pts;
        false
  then Success
  else
    match node.kind with
    | Top | Bot -> Failure (F.and_ [ le zero (v n); le (v n) one ])
    | Or (c1, c2) -> (
        match child node c1 q with
        | Failure w -> Failure w
        | Success -> (
            match child node c2 q with
            | Failure w -> Failure w
            | Success ->
                let a1, f1 =
                  hyp c1.ub ~xs:(ident n) ~tau:n ~fresh:(n + 1) ~strict:false
                in
                let a2, f2 =
                  hyp c2.ub ~xs:(ident n) ~tau:n ~fresh:f1 ~strict:false
                in
                strengthen node (itp (F.or_ [ a1; a2 ]) ~na:f2 q ~n);
                Success))
    | Ite (c, c1, c2) -> (
        match child node c1 (F.and_ [ q; c ]) with
        | Failure w -> Failure (F.and_ [ w; c ])
        | Success -> (
            match child node c2 (F.and_ [ q; F.not_ c ]) with
            | Failure w -> Failure (F.and_ [ w; F.not_ c ])
            | Success ->
                let a1, f1 =
                  hyp c1.ub ~xs:(ident n) ~tau:n ~fresh:(n + 1) ~strict:false
                in
                let a2, f2 =
                  hyp c2.ub ~xs:(ident n) ~tau:n ~fresh:f1 ~strict:false
                in
                strengthen node
                  (itp
                     (F.or_ [ F.and_ [ c; a1 ]; F.and_ [ F.not_ c; a2 ] ])
                     ~na:f2 q ~n);
                Success))
    | And (c1, c2) -> refine_and node c1 c2 q
    | Exists c -> (
        (* the child's domain is (x, z), z = variable n, its tau n + 1 *)
        let q1 = rename (fun w -> if w = n then n + 1 else w) q in
        match child node c q1 with
        | Success ->
            let xs = Array.append (ident n) [| v (n + 1) |] in
            let a, na = hyp c.ub ~xs ~tau:n ~fresh:(n + 2) ~strict:false in
            strengthen node (itp a ~na q ~n);
            Success
        | Failure w1 -> (
            (* order (x, tau, z) so that z is eliminated *)
            let w1' =
              rename
                (fun w -> if w = n then n + 1 else if w = n + 1 then n else w)
                w1
            in
            match find_violation w1' ~na:(n + 2) q ~n with
            | None -> raise (Unknown "a child witness does not violate the cap")
            | Some m -> Failure (mbp ~nkeep:(n + 1) w1' (sub_model m (n + 2)))))
    | Rnd (r, c) -> refine_rnd node r c q
    | Call (_, ts, c) -> refine_call node ts c q

(* [child node c q]: [refine c q] asked by [node], counted for the report *)
and child node c q =
  count ("child_" ^ kind_name node.kind);
  refine c q

(* [generalize_zero callee psi ~m]: when the cap [psi] asked of [callee] (over
   its m variables and tau = m) is a 0-obligation -- it holds only at tau = 0
   -- on a cube R of the callee's domain, the obligation is generalised as in
   IC3: each literal of R is dropped in turn, and kept dropped when the callee
   blocks the larger obligation too (its refinement succeeds; a failure is
   only a failed attempt, its witness is discarded).  Sound: every success is
   a checked strengthening of the callee's bound.  Returns the obligation with
   the literals dropped (already blocked), or [psi] unchanged.  Why: the
   strict budget's 0-obligations were blocked cell by cell, and the bounds of
   the two-room system grew to about 160 formulas by depth 4. *)
and generalize_zero callee psi ~m =
  let conj = match psi with F.And fs -> fs | f -> [ f ] in
  let mentions_tau f = List.exists (fun p -> List.mem m (P.vars p)) (F.polys f) in
  let tau_part, region = List.partition mentions_tau conj in
  if
    region = [] || tau_part = []
    || satisfiable ~site:"generalize" ~nvars:(m + 1) (F.and_ (psi :: [ lt zero (v m) ]))
  then psi
  else (
    timed "generalize_zero" ignore;
    let kept =
      List.fold_left
        (fun kept a ->
          let without = List.filter (fun b -> b != a) kept in
          match refine callee (F.and_ (without @ tau_part)) with
          | Success -> without
          | Failure _ -> kept
          | exception Unknown _ -> kept)
        region region
    in
    F.and_ (kept @ tau_part))

(* [strengthen node chi]: lowers the bound at [node] to its minimum with the
   upper reading of [chi].  With [compact_bounds] (off unless the environment
   variable STOCHASTIC_HORN_COMPACT is set) the formulas
   of the bound are then replaced by the single graph formula of that minimum
   when every one of them reads as a partition with rational pieces: the same
   function, so the bound's meaning is unchanged, but every formula of a bound
   costs one auxiliary variable in each hypograph query over it, and a bound
   refined at every depth otherwise grows by one formula per refinement (on
   the overview example's equality case the frames reached 8 formulas and the
   query dimension with them).  When a reading refuses, the list is kept. *)
and strengthen node chi =
  (* Redundancy pruning, exact: when an old formula's upper reading is below
     [chi]'s everywhere the minimum is unchanged and [chi] is not added, and
     an old formula whose reading is above [chi]'s everywhere no longer
     lowers the minimum and is dropped.  When both readings are known
     ([known_reading]) the comparison is made on them, piece by piece
     ([pw_leq], over the domain without the value variable); otherwise it is
     asked as inclusion of the sets (a set included in another has an upper
     reading below the other's, a supremum over a subset), as
     unsatisfiability of a /\ not b.  An undecided query keeps both
     formulas.  Without the pruning every refinement adds one formula and one
     auxiliary variable to every later hypograph query over the bound.  Why
     the readings first: at the inner draw node of a two-dimensional noise
     the inclusion query over (x, z, tau) reached 70-140 kB, linear in tau
     but with quadratic atoms in the state, and one such query had not
     returned after 211 s, while the readings of both formulas -- the caps the
     expectation above had already read -- compare as products of pieces
     over the state alone. *)
  let nd = node.dom in
  let included a b =
    (* a recorded violation point in a but not in b refutes the inclusion
       exactly (the formulas are evaluated there in exact arithmetic); the
       point of the violation that led to [chi] lies in every old formula
       that is downward closed and outside [chi], and on the two-room
       problem nearly every inclusion query (1,778 of 1,781 at depth 3) was
       satisfiable *)
    (not
       (timed "included_point" (fun () ->
            List.exists
              (fun p -> F.eval_at p a && not (F.eval_at p b))
              node.pts)))
    && not
         (satisfiable ~site:"included" ~nvars:(nd + 1) (F.and_ [ a; F.not_ b ]))
  in
  let below a b =
    match (known_reading a ~nd, known_reading b ~nd) with
    | Some fa, Some fb -> timed "dominated" (fun () -> pw_leq ~nvars:nd fa fb)
    | _ -> included a b
  in
  (* on a long bound only the newest [prune_window] formulas are compared
     (pruning is optional, so comparing fewer is sound): with the strict
     budget the two-room bounds reached about 160 formulas and the pairwise
     inclusion queries 25,000 per depth *)
  let len = List.length node.ub in
  let recent old_index = len <= prune_window || old_index >= len - prune_window in
  if not (List.exists (fun x -> x) (List.mapi (fun i old -> recent i && below old chi) node.ub)) then (
    node.ub <-
      List.filteri (fun i old -> not (recent i && below chi old)) node.ub @ [ chi ];
    node.ver <- node.ver + 1);
  if !(compact_bounds ()) && List.length node.ub > 1 then
    let nd = node.dom in
    match
      List.fold_left
        (fun acc chi ->
          pw_min ~nvars:nd acc (upper_reading ~nd chi))
        [ (F.True, rconst Q.one) ]
        node.ub
    with
    | f ->
        node.ub <- [ graph ~tau:nd f ];
        node.ver <- node.ver + 1
    | exception Unknown r -> count ("compact_unknown_" ^ stop_class r)

(* A conjunction (the minimum of two children over the same domain), after
   Tsukada and Unno, PLDI 2024, Algorithm 5: ask the second child for a cap
   that suffices on the cell of the current violation where the first
   child's bound does not meet the cap; when it fails, ask the first child for
   the cap that is necessary given the second child's witness; fail when both
   fail. *)
and refine_and node c1 c2 q =
  let n = node.dom in
  let rec loop () =
    let a12, na =
      hyp (c1.ub @ c2.ub) ~xs:(ident n) ~tau:n ~fresh:(n + 1) ~strict:false
    in
    match find_violation a12 ~na q ~n with
    | None ->
        (* with [min_prefer], when one child's bound alone meets the cap the
           interpolant is taken from that child only: the minimum lies below
           each child, so the interpolant still bounds this node, and its
           formula does not carry the other child's pieces (on the two-room
           system with a minimising controller the minimum's bound was read
           as products of three branches' partitions) *)
        let single =
          if not !(min_prefer ()) then None
          else
            List.find_map
              (fun (c : node) ->
                let a, na' = hyp c.ub ~xs:(ident n) ~tau:n ~fresh:(n + 1) ~strict:false in
                if c.ub <> [] && find_violation a ~na:na' q ~n = None then Some (a, na') else None)
              [ c2; c1 ]
        in
        (* otherwise, with [min_prefer], the interpolant is taken region by
           region from the child that met the earlier requests there: the
           formula is (R1 /\ hyp c1) \/ (R2 /\ not R1 /\ hyp c2) \/
           (not R1 /\ not R2 /\ hyp c1 c2), R_k the union of the state
           regions remembered for child k.  Sound: the minimum is at most each
           child's value, so on R_k the bound of child k lies above the node's
           value, and the last disjunct covers the rest of the domain with
           the bound of both; the three regions cover every state, so the
           formula's upper reading lies above the node's value everywhere, and
           it is taken only when it meets the cap (else the joint bound is).
           Why: the minimum's bound was read as products of the branches'
           pieces (one reading of 465 kB, 174 polynomials, at depth 4 of the
           minimising two-room controller) *)
        let regional () =
          if not !(min_prefer ()) then None
          else
            let prefs =
              Option.value ~default:[] (Hashtbl.find_opt (Domain.DLS.get min_pref_key) node.id)
            in
            let reg (c : node) = F.or_ (List.filter_map (fun (r, id) -> if id = c.id then Some r else None) prefs) in
            let r1 = reg c1 and r2 = reg c2 in
            if r1 = F.False && r2 = F.False then None
            else
              let h1, f1 = hyp c1.ub ~xs:(ident n) ~tau:n ~fresh:na ~strict:false in
              let h2, f2 = hyp c2.ub ~xs:(ident n) ~tau:n ~fresh:f1 ~strict:false in
              let combined =
                F.or_
                  [
                    F.and_ [ r1; h1 ];
                    F.and_ [ r2; F.not_ r1; h2 ];
                    F.and_ [ F.not_ r1; F.not_ r2; a12 ];
                  ]
              in
              if find_violation combined ~na:f2 q ~n = None then Some (combined, f2) else None
        in
        (match single with
        | Some (a, na') -> strengthen node (itp a ~na:na' q ~n)
        | None -> (
            match regional () with
            | Some (a, na') -> strengthen node (itp a ~na:na' q ~n)
            | None -> strengthen node (itp a12 ~na q ~n)));
        Success
    | Some m -> (
        count_wit node;
        (* with [min_prefer], the child that met an earlier request whose
           state region holds this violation's state is asked first (the
           roles of c1 and c2 below are exchanged; the minimum is symmetric,
           so the step is the same one with its children named the other way
           round); see [min_pref_key] *)
        let xm = sub_model m n in
        let original_c1 = c1 in
        let c1, c2 =
          if not !(min_prefer ()) then (c1, c2)
          else
            match
              List.find_opt
                (fun (r, _) -> try F.eval_at xm r with e when not (Common.Timer.is_async e) -> false)
                (Option.value ~default:[] (Hashtbl.find_opt (Domain.DLS.get min_pref_key) node.id))
            with
            | Some (_, id) when id = original_c1.id -> (c2, c1)
            | _ -> (c1, c2)
        in
        (* the state region of a request: its conjuncts free of the value
           variable and above *)
        let remember q (c : node) =
          if !(min_prefer ()) then
            let conj = match q with F.And fs -> fs | f -> [ f ] in
            let r =
              F.and_
                (List.filter
                   (fun f -> List.for_all (fun p -> List.for_all (fun w -> w < n) (P.vars p)) (F.polys f))
                   conj)
            in
            let tbl = Domain.DLS.get min_pref_key in
            let old = Option.value ~default:[] (Hashtbl.find_opt tbl node.id) in
            Hashtbl.replace tbl node.id ((r, c.id) :: List.filteri (fun i _ -> i < 63) old)
        in
        (* phi_may over x, tau = n, tau1 = n + 1, c1's auxiliaries from n + 2 *)
        let h1, f1 =
          hyp c1.ub ~xs:(ident n) ~tau:(n + 1) ~fresh:(n + 2) ~strict:false
        in
        let phi_may = F.and_ [ q; h1; le zero (v n); lt (v n) (v (n + 1)) ] in
        let k1 = List.length c1.ub in
        let model =
          Array.concat
            [ sub_model m n; [| m.(na); m.(n) |]; Array.sub m (n + 1) k1 ]
        in
        ignore f1;
        let q2 = mbp ~nkeep:(n + 1) phi_may model in
        match child node c2 q2 with
        | Success ->
            remember q2 c2;
            loop ()
        | Failure w2 -> (
            match find_violation w2 ~na:(n + 1) q2 ~n with
            | None -> raise (Unknown "a child witness does not violate its cap")
            | Some m2 -> (
                let w2s = rename (fun w -> if w = n then n + 1 else w) w2 in
                let phi_must =
                  F.and_
                    [
                      q;
                      w2s;
                      le zero (v n);
                      lt (v n) (v (n + 1));
                      le (v (n + 1)) one;
                    ]
                in
                let q1 =
                  mbp ~nkeep:(n + 1) phi_must
                    (Array.concat [ sub_model m2 n; [| m2.(n + 1); m2.(n) |] ])
                in
                match child node c1 q1 with
                | Success ->
                    remember q1 c1;
                    loop ()
                | Failure w1 -> (
                    let w1s = rename (fun w -> if w = n then n + 1 else w) w1 in
                    let w2s = rename (fun w -> if w = n then n + 2 else w) w2 in
                    let phi_and =
                      F.and_
                        [
                          w1s;
                          w2s;
                          le zero (v n);
                          le (v n) (v (n + 1));
                          le (v (n + 1)) one;
                          le (v n) (v (n + 2));
                          le (v (n + 2)) one;
                        ]
                    in
                    match find_violation phi_and ~na:(n + 3) q ~n with
                    | None ->
                        raise
                          (Unknown "the joined witness does not violate the cap")
                    | Some m1 ->
                        Failure
                          (mbp ~nkeep:(n + 1) phi_and (sub_model m1 (n + 3))))))
        )
  in
  loop ()

(* A predicate application P(t(x)): the callee's bounds are over its own
   domain y (m variables) and tau = m; requests are single-cell projections
   of y = t(x) /\ Q(x, tau) onto (y, tau) at the cap's point of a
   violation. *)
and refine_call node ts callee q =
  let n = node.dom and m = callee.dom in
  let rec loop () =
    let a, na = hyp callee.ub ~xs:ts ~tau:n ~fresh:(n + 1) ~strict:false in
    match find_violation a ~na q ~n with
    | None ->
        strengthen node (itp a ~na q ~n);
        Success
    | Some md -> (
        count_wit node;
        let xm = sub_model md n in
        (* the values t_j(x) at the model, as roots of y - t_j(x) over it *)
        let yvals =
          Array.map
            (fun t ->
              match Ran.lift xm (P.sub (v n) t) with
              | [ r ] -> r
              | _ ->
                  raise (Unknown "cannot evaluate a call argument at the model"))
            ts
        in
        (* variables: y = 0 .. m-1, tau = m, x = m+1 .. m+n *)
        let shift = subst_poly (fun w -> v (w + m + 1)) in
        let phi =
          F.and_
            (rename (fun w -> if w = n then m else w + m + 1) q
            :: Array.to_list
                 (Array.mapi (fun j t -> cmp (v j) F.Eq (shift t)) ts))
        in
        let model = Array.concat [ yvals; [| md.(na) |]; xm ] in
        let psi = call_request ~nkeep:(m + 1) phi model in
        let psi = if !(zero_generalise ()) then generalize_zero callee psi ~m else psi in
        if trace_calls then
          prerr_endline
            (Printf.sprintf
               "[stochastic-horn call] node %d -> callee %d at depth-run %d: request %s\n    from cap %s"
               node.id callee.id 0 (F.to_string psi)
               (let t = F.to_string q in
                if String.length t > 1500 then String.sub t 0 1500 ^ "..." else t));
        (* with [zero_induct], the 0-obligation is first offered to
           [induct_zero] as it stands (a cube whose relative induction
           already holds needs no blocking: the lemma it adds blocks it), and
           again after the callee has blocked it *)
        let pred = match node.kind with Call (j, _, _) -> j | _ -> -1 in
        let induct () = !(zero_induct ()) && pred >= 0 && induct_zero ~pred ~point:yvals callee psi in
        let before = induct () in
        match child node callee psi with
        | Success ->
            if not before then ignore (induct ());
            loop ()
        | Failure w1 ->
            Failure
              (subst_formula
                 (fun w -> if w < m then ts.(w) else if w = m then v n else v w)
                 w1))
  in
  loop ()

(* A randomized quantifier Rnd z ~ pi. c, after App. A of the paper: the
   child's domain is (x, z), z = variable n, its tau n + 1.  With U the
   child's bound, L the reading of the child's witnesses so far (initially
   0), Ihi and Ilo their integrals and C the cap's reading: while Ihi is not
   below the cap, ask the child for the proportional budget D (L <= D <= U,
   integral min(Ihi, C)); a failure adds the child's witness to L, and fails
   here with the graph of Ilo once Ilo exceeds the cap somewhere (Ilo is a
   lower bound on the true value); a success lowers U.  On exit Ihi <= C,
   and the graph of Ihi -- whose upper reading is the one-step bound -- is
   the strongest interpolant, taken into the bound.  Terminates because
   every failure adds a witness above L from the child's finite family of
   possible witnesses, and every success makes Ihi <= C. *)
and refine_rnd node r c q =
  let n = node.dom in
  let nx = n + 1 in
  (* the child's bound as a partition and its integral, recomputed only
     when the child's bound changed.

     With [localise_draws], each formula chi of the child's bound is read as
     (R /\ chi) \/ (not R /\ tau = 1), R the child's region: chi's reading
     inside R and 1 outside.  Guarantees: the result U' is at least the
     child's bound U everywhere and equal to it inside R, so its integral
     Ihi' is at least Ihi -- still an upper bound on the expectation of the
     child's true value, hence a valid one-step bound to take into this
     node's bound -- and equal to it at every x where the cap can be below 1
     (R contains this node's region times the support, and outside this
     node's region the cap reads 1).  A cap below 1 outside the region would
     make the check against Ihi' fail there and end, after the attempt
     bound, in [Unknown], never in a wrong answer.  Why: the child's bound
     composed with a call's arguments has pieces all over the (state, draw)
     space, and reading it over the whole space made the cells, the merged
     pieces and the formulas of every later check grow with parts of the
     space no query asks about (branches of the conditionals that do not
     lead here, draws outside the support). *)
  let localise chi =
    match c.region with
    | F.True -> chi
    | region when !(localise_draws ()) ->
        F.or_
          [
            F.and_ [ region; chi ];
            F.and_ [ F.not_ region; cmp (v nx) F.Eq one ];
          ]
    | _ -> chi
  in
  (* With [compose_calls], a child that is a predicate application or another
     randomized quantifier is read by [onestep_reading]: the callee's bound
     composed with the call's arguments (read over the callee's own, smaller
     domain), integrated through any draws in between.  Sound: the
     callee's bound lies above the callee's value, so the composition lies
     above the child's value and its integral is an upper bound on this
     node's value; and it lies below the child's own bound (the trace
     condition keeps a node's bound above the one-step bound of its
     children), so this node's bound stays above its one-step bound through
     the application.  Why: on the two-room system with a min controller,
     depth 3 spent 423 s in 82 readings of the application nodes' bounds over
     (state, two draws), 355 s of them decomposing that four-variable space,
     where the callee's bound lives over the two state variables; with the
     application composed, the next cost was the outer draw reading the inner
     draw's bound over (state, draw): 157 readings, 370 s.  The cache key is a
     hash of the versions read (a collision would reuse an older reading,
     still an upper bound). *)
  let version () =
    match c.kind with
    | (Call _ | Rnd _) when !(compose_calls ()) ->
        Hashtbl.hash (List.map snd (onestep_signature c))
    | _ -> c.ver
  in
  let child_upper () =
    let ver_now = version () in
    match node.rnd_upper with
    | Some (ver, u1, ihi) when ver = ver_now -> (u1, ihi)
    | _ ->
        let own () =
          List.fold_left
            (fun acc chi ->
              pw_min ~nvars:nx acc
                (upper_reading ~nd:nx (localise chi)))
            [ (F.True, rconst Q.one) ]
            c.ub
        in
        let u1 =
          match c.kind with
          | (Call _ | Rnd _) when !(compose_calls ()) -> (
              match onestep_reading c with
              | f -> f
              | exception Unknown _ -> own ())
          | _ -> own ()
        in
        (* this node's own integral the same way, in the callee's
           coordinates, when the chain below has that shape: the integral of
           the composed child over (state, draw) was the next cost (one
           integration of A_min_p90 at depth 3 grew to the 6 GB cap in 20 s) *)
        let composed = match c.kind with (Call _ | Rnd _) -> !(compose_calls ()) | _ -> false in
        let u1, ihi =
          match
            if !(compose_calls ()) then (try shift_reading node with Unknown _ -> None)
            else None
          with
          | Some f -> (u1, f)
          | None -> (
              match integrate ~side:`Upper ~n r u1 with
              | f -> (u1, f)
              | exception Unknown _ when composed ->
                  (* the composed reading can carry a piece the drawn variable
                     enters non-polynomially (a callee's piece composed with
                     the call's arguments) where the node's own bound does
                     not; both are upper bounds, so the node's own is read
                     and integrated instead.  Why: a gap problem decided
                     invalid in 1.7 s otherwise stopped at once on "an
                     integrand not polynomial in the drawn variable" *)
                  let u1 = own () in
                  (u1, integrate ~side:`Upper ~n r u1))
        in
        node.rnd_upper <- Some (ver_now, u1, ihi);
        (u1, ihi)
  in
  (* The upper reading the budgets are built from.  With [compose_calls] the
     reading in hand is the composed one: it decides whether this node is
     already below its cap, and it is the tighter bound.  A budget, though,
     may be built over any upper bound U of the child (L <= D <= U with
     integral at most the cap is the whole contract, and the child's own
     bound lies above the composition by the trace condition), so the budgets
     are built over the child's own bound, read in the node's coordinates as
     without [compose_calls].  Why: the composition carries the callee's
     pieces moved by the call's arguments, cells whose boundaries mention the
     drawn variable, and a budget built over it hands the child a request
     with those cells: on the two-room heating system with the
     heat-the-colder-room controller asked just below its value, one
     water-level integral over (state, level, draw) of a six-piece composed
     bound took 109 s and the child's violation check of the resulting
     budget (1.9 MB, 5 variables) 90 s, at depth 3, where the same depth with
     budgets over the own bound took 1.3 s and refuted the query (1 profiled
     run each).  Where the own bound cannot be integrated, the composed
     reading is used as before. *)
  let budget_upper u1 ihi =
    match c.kind with
    | (Call _ | Rnd _) when !(compose_calls ()) -> (
        match node.rnd_budget_upper with
        | Some (ver, b1, bhi) when ver = c.ver ->
            count "budget_own";
            (b1, bhi)
        | _ -> (
            let own () =
              List.fold_left
                (fun acc chi -> pw_min ~nvars:nx acc (upper_reading ~nd:nx (localise chi)))
                [ (F.True, rconst Q.one) ]
                c.ub
            in
            match
              timed "budget_own_reading" (fun () ->
                  let b1 = own () in
                  (b1, integrate ~side:`Upper ~n r b1))
            with
            | b1, bhi ->
                count "budget_own";
                node.rnd_budget_upper <- Some (c.ver, b1, bhi);
                (b1, bhi)
            | exception Unknown _ ->
                count "budget_own_declined";
                (u1, ihi)))
    | _ -> (u1, ihi)
  in
  let cap = cap_lower_reading q ~n in
  note_cap_reading q ~n cap;
  (* [pw_leq_cheap a b]: [pw_leq ~nvars:n a b] answered with cheaper
     questions first, and declining (false) a question too large to ask.
     For a pair of pieces (phi, r), (psi, s) with r <> s, the product
     phi /\ psi /\ r > s is empty when either factor alone with the
     comparison is (phi /\ r > s, psi /\ r > s: supersets); the smaller
     factor is asked first.  A product of more than [below_cap_nodes] nodes is
     not asked: the answer is then false, which makes [below_cap] ask its
     original question -- so [true] is answered only when it holds, and a
     false answer only costs the original question.  Why: on the
     two-room system with a minimum controller one product of the cap's
     recorded piece "outside every product" (the complement of a union of
     142 products) with a piece of the integral was an 11 MB formula over
     3 variables that did not finish in 348 s (1 run). *)
  let below_cap_nodes = 20_000 in
  let below_cap_readings_on =
    Sys.getenv_opt "STOCHASTIC_HORN_BELOW_CAP_READINGS" <> None
    || Sys.getenv_opt "STOCHASTIC_HORN_BELOW_CAP_CHECK" <> None
  in
  let rec nodes = function
    | F.True | F.False | F.Atom _ -> 1
    | F.And l | F.Or l -> List.fold_left (fun a g -> a + nodes g) 1 l
    | F.Not g -> 1 + nodes g
  in
  let pw_leq_cheap (a : pw) (b : pw) =
    List.for_all
      (fun (phi, r) ->
        let nphi = nodes phi in
        List.for_all
          (fun (psi, s) ->
            rat_equal r s
            ||
            let gt = rat_cmp r F.Gt s in
            let npsi = nodes psi in
            let small, large = if nphi <= npsi then (phi, psi) else (psi, phi) in
            (min nphi npsi <= below_cap_nodes
            && not (satisfiable ~site:"dominated_relaxed" ~nvars:n (F.and_ [ small; gt ])))
            || nphi + npsi <= below_cap_nodes
               && ((not (satisfiable ~site:"dominated_relaxed" ~nvars:n (F.and_ [ large; gt ])))
                  || not (satisfiable ~site:"dominated" ~nvars:n (F.and_ [ phi; psi; gt ]))))
          b)
      a
  in
  (* [below_cap f]: whether no point has a value of the graph of [f] above
     a value of the cap -- [find_violation (graph f) q = None].  With
     STOCHASTIC_HORN_BELOW_CAP_READINGS set (an experiment, off), first asked
     on the readings, which are in hand: f <= cap at every point (piece by
     piece over the domain, [pw_leq]) implies it, because a violation is a
     point x with tau = f(x) in [0, 1], tau' in the cap's set at x and
     tau' < tau, while every tau' in the cap's set is at least its lower
     reading cap(x) >= f(x).  When the readings do not settle it (a product
     where f exceeds the cap, or an undecided one) the question is asked as
     before, so its answer and everything after it are unchanged.  Why: a
     cap written as a disjunction of 100 products was asked part by part over
     (state, tau, tau'), 99 parts unsatisfiable, three of them 19-53 s each
     (5 variables, a degree-4 atom), where the readings' pieces are over the
     3 state variables. *)
  let below_cap f =
    let t_r = Sys.time () in
    (* the recorded reading as recorded (small pieces, one per product)
       rather than merged by value: the comparison asks one emptiness
       question per pair of pieces, and a merged class written as the
       complement of a union of 142 products made one such question 1 MB
       (415-440 s, 1 run) *)
    let cap_pieces =
      match if known_cap_on then known_cap_reading q ~n else None with
      | Some raw -> raw
      | None -> cap
    in
    let by_readings =
      timed "below_cap_readings" (fun () -> pw_leq_cheap f cap_pieces)
    in
    let t_r = Sys.time () -. t_r in
    if Sys.getenv_opt "STOCHASTIC_HORN_BELOW_CAP_CHECK" <> None then (
      (* a diagnostic: both answers, compared *)
      let t0 = Sys.time () in
      let by_query = find_violation (graph ~tau:n f) ~na:(n + 1) q ~n = None in
      prerr_endline
        (Printf.sprintf "[below-cap] readings %b (%.2fs) query %b (%.2fs); pieces %d x %d%s"
           by_readings t_r by_query (Sys.time () -. t0) (List.length f) (List.length cap_pieces)
           (if by_readings && not by_query then " DISAGREE" else ""));
      by_query)
    else
      by_readings || find_violation (graph ~tau:n f) ~na:(n + 1) q ~n = None
  in
  let below_cap f =
    (* off by default: on the minimum controller's runs the readings'
       comparison agreed with the query every time it was asked (1,947
       calls, 0 disagreements) but one of its 3-variable comparison
       questions (6 kB, a high-degree comparison of an integral with a
       budget value) did not finish in 450 s, where the query it replaces
       took 19-53 s *)
    if below_cap_readings_on then below_cap f
    else find_violation (graph ~tau:n f) ~na:(n + 1) q ~n = None
  in
  (* Alternative budgets tried once each, before the proportional one, when
     the MuCyc fields ask for them ([budget_strict], [budget_cap]).  Any cap
     given to the child is sound: its success lowers the child's bound by a
     checked refinement, its failure returns a witness (a lower bound); only
     the progress of this loop depends on the choice, and after the
     alternatives the proportional budget, which is sufficient, is used.
     - strict: 0 wherever the known lower bound L is 0 (on the draw's support),
       U elsewhere -- an obligation "the child is 0 there" that, when it holds,
       is blocked as a 0-valued lemma (the zero set found from inside);
     - cap-proportional: D = (C / Ihi) U, the proportional budget with the
       lower bounds ignored (L := 0), whose values do not carry the rational
       ratio (C - Ilo) / (Ihi - Ilo). *)
  let alternatives =
    (* global-ok: local to one call *)
    ref
      ((if !(budget_anchor ()) then [ `Anchor ] else [])
      @ (if !(budget_strict ()) && not (strict_is_late ()) then [ `Strict ] else [])
      @ (if !(budget_uniform ()) then [ `Uniform ] else [])
      @ if !(budget_cap ()) then [ `Cap ] else [])
  in
  (* global-ok: local to one call *)
  let strict_offered = ref false in
  let rec loop iter u1 ihi wl l1 ilo =
    if iter > 10_000 then raise (Unknown "too many budget attempts");
    if below_cap ihi then (
      (* the graph of Ihi is the strongest interpolant itself; the other
         leaves are asked of it as of any other node *)
      let a = graph ~tau:n ihi in
      strengthen node
        (match !(itp_leaves ()) with
        | Strongest :: _ -> a
        | _ -> itp a ~na:(n + 1) q ~n);
      Success)
    else
      let () = timed "rnd_attempt" ignore in
      let zero_pw = [ (F.True, rconst Q.zero) ] in
      let bu1, bihi = budget_upper u1 ihi in
      let anchored = (* global-ok: local to one attempt *) ref false in
      let strict_now = (* global-ok: local to one attempt *) ref false in
      let rec pick () =
        match !alternatives with
        | `Anchor :: rest -> (
            alternatives := rest;
            (* the query-anchored budget: every outcome that applies the
               query's predicate is held at the query's cap there, clipped
               into [L, U]; the other outcomes share the rest by the
               proportional split.  As a budget: L <= L' <= D <= U' <= U and
               the integral of D is min(integral of U', C), so it meets the
               proportional budget's contract wherever the integral of L' is
               below the cap, and is not tried elsewhere.  Why: on a cycle
               through the query's point the proportional budget hands the
               query's predicate a different cap at every depth (a ratio of
               that depth's lower bounds), so no two frames agree; holding it
               at the query's cap gives every frame the same lemmas once they
               hold, as IC3 keeps the property in every frame. *)
            (* An operation this attempt cannot carry out exactly (an
               integral across an algebraic boundary, a piece outside the
               closure assumption) declines the attempt, not the search: the
               ordinary budget, which may not meet the same operation, is
               used instead.  Without this, a file the proportional budget
               decides was answered [unknown] by an integral of the anchored
               lower budget alone. *)
            let attempt () =
              match anchor_reading ~z:n c with
              | None -> None
              | Some (a_lo, a_hi) ->
                  let nx1 = n + 1 in
                  let l1' = pw_max ~nvars:nx1 l1 (pw_min ~nvars:nx1 bu1 a_lo) in
                  let bu1' = pw_min ~nvars:nx1 bu1 (pw_max ~nvars:nx1 l1 a_hi) in
                  count "budget_anchor_tried";
                  let ilo' = integrate ~side:`Lower ~n r l1' in
                  if not (below_cap ilo') then None
                  else
                    let bihi' = integrate ~side:`Upper ~n r bu1' in
                    Some (split ~n r ~l1:l1' ~u1:bu1' ~ilo:ilo' ~ihi:bihi' ~c:cap)
            in
            match attempt () with
            | Some d ->
                timed "budget_anchor" ignore;
                count "budget_anchor_used";
                anchored := true;
                d
            | None -> pick ()
            | exception Unknown _ ->
                count "budget_anchor_declined";
                pick ())
        | `Strict :: rest ->
            alternatives := rest;
            strict_now := true;
            timed "budget_strict" ignore;
            let supp =
              F.and_ [ le (qc r.lo) (v n); le (v n) (qc r.hi); F.atom r.density F.Gt ]
            in
            let lz =
              F.or_
                (List.filter_map
                   (fun (pl, (l : rat)) -> if P.is_zero l.num then Some pl else None)
                   l1)
            in
            let zero_here = F.and_ [ supp; lz ] in
            graph ~tau:(n + 1)
              (List.concat_map
                 (fun (pu, u) ->
                   List.filter
                     (fun (f, _) -> satisfiable ~site:"split_piece" ~nvars:(n + 1) f)
                     [ (F.and_ [ pu; zero_here ], rconst Q.zero); (F.and_ [ pu; F.not_ zero_here ], u) ])
                 bu1)
        | `Uniform :: rest ->
            (* D = C on the support: constant along the draw, integral C; the
               shape a piecewise-constant (box) bound needs *)
            alternatives := rest;
            timed "budget_uniform" ignore;
            let supp =
              F.and_ [ le (qc r.lo) (v n); le (v n) (qc r.hi); F.atom r.density F.Gt ]
            in
            graph ~tau:(n + 1)
              ((F.not_ supp, rconst Q.one)
              :: List.map (fun (phi, c) -> (F.and_ [ phi; supp ], c)) cap)
        | `Cap :: rest ->
            alternatives := rest;
            timed "budget_cap" ignore;
            split ~n r ~l1:zero_pw ~u1:bu1 ~ilo:zero_pw ~ihi:bihi ~c:cap
        | [] -> (
            match
              if !(split_level_on ()) then split_level ~n r ~l1 ~u1:bu1 ~ihi:bihi ~c:cap
              else None
            with
            | Some d -> d
            | None -> split ~n r ~l1 ~u1:bu1 ~ilo ~ihi:bihi ~c:cap)
      in
      let d1 = pick () in
      let outcome =
        if not !strict_now then Some (child node c d1)
        else (
          let active = strict_active () in
          incr active;
          match
            Common.Timer.protect ~finally:(fun () -> decr active) (fun () -> child node c d1)
          with
          | o -> Some o
          | exception Zero_frame_bounded -> None)
      in
      match outcome with
      | None ->
          (* the strict attempt met a 0-obligation bounded by its frame
             ([close_zero]); what it learnt before is checked and kept, and
             the next budget is asked *)
          let u1, ihi = child_upper () in
          loop (iter + 1) u1 ihi wl l1 ilo
      | Some (Failure w1) ->
          if !anchored then count "budget_anchor_failed";
          (* with [budget_strict_late], the strict budget is offered once,
             after the first budget this call gave the child has failed *)
          if !(budget_strict ()) && strict_is_late () && not !strict_offered
          then (
            strict_offered := true;
            alternatives := `Strict :: !alternatives);
          count_wit node;
          let wl = F.or_ [ wl; w1 ] in
          let l1 = read ~upper:true ~nd:nx ~nv:(nx + 1) wl in
          let ilo = integrate ~side:`Lower ~n r l1 in
          node.rnd_wit <- Some (wl, l1, ilo);
          if not (below_cap ilo) then Failure (graph ~tau:n ilo)
          else loop (iter + 1) u1 ihi wl l1 ilo
      | Some Success ->
          if !anchored then count "budget_anchor_blocked";
          let u1, ihi = child_upper () in
          loop (iter + 1) u1 ihi wl l1 ilo
  in
  if !(tighten_fresh ()) then ignore (tighten c);
  if !(tighten_struct_calls ()) then ignore (refresh c);
  let u1, ihi = child_upper () in
  let zero_pw = [ (F.True, rconst Q.zero) ] in
  (* the witnesses of earlier calls are lower bounds still: start from them,
     and fail at once when their integral already exceeds this cap *)
  match node.rnd_wit with
  | Some (wl, l1, ilo) ->
      if not (below_cap ilo) then Failure (graph ~tau:n ilo)
      else loop 0 u1 ihi wl l1 ilo
  | None -> loop 0 u1 ihi (cmp (v nx) F.Eq zero) zero_pw zero_pw

(* ---------- frames ---------- *)

(* [leq_frame u usub ~m]: whether (bound u) <= (bound usub) pointwise, both
   over m variables plus tau, by covering the strict hypograph of [u] with
   single-cell projections of each formula of [usub]: for every chi of
   [usub], every point (x, tau) strictly below [u] must have some tau' >= tau
   with chi(x, tau'). *)
let leq_frame u usub ~m =
  timed "leq_frame" @@ fun () ->
  List.for_all
    (fun chi ->
      let d = ref [] in
      let rec loop () =
        let h, nh = hyp u ~xs:(ident m) ~tau:m ~fresh:(m + 1) ~strict:true in
        match sat_at "frame" ~nvars:nh (F.and_ [ h; F.not_ (F.or_ !d) ]) with
        | exception S.Unknown r -> raise (Unknown r)
        | S.Unsat -> true
        | S.Sat md -> (
            let pins = List.init (m + 1) (fun j -> S.pin j md.(j)) in
            let chi' = rename (fun w -> if w = m then m + 1 else w) chi in
            let phi =
              F.and_ ([ chi'; le (v m) (v (m + 1)); le (v (m + 1)) one ] @ pins)
            in
            match sat_at "frame_pin" ~nvars:(m + 2) phi with
            | exception S.Unknown r -> raise (Unknown r)
            | S.Unsat -> false
            | S.Sat m2 ->
                let phi' =
                  F.and_
                    [
                      chi';
                      le zero (v m);
                      le (v m) (v (m + 1));
                      le (v (m + 1)) one;
                    ]
                in
                let model =
                  Array.concat [ sub_model md (m + 1); [| m2.(m + 1) |] ]
                in
                d := mbp ~nkeep:(m + 1) phi' model :: !d;
                loop ())
      in
      loop ())
    usub

(* A trace of the outer search on stderr, when the environment variable
   STOCHASTIC_HORN_TRACE is set (a diagnostic, off by default). *)
let tracing = Sys.getenv_opt "STOCHASTIC_HORN_TRACE" <> None
let trace f = if tracing then prerr_endline ("[stochastic-horn] " ^ f ())

(* With STOCHASTIC_HORN_TRACE_FRAMES set, every frame's bound is printed read
   as a partition after each depth (a diagnostic, off by default: the reading
   asks satisfiability questions of its own, so a run with it set is not the
   same run as one without) *)
let trace_frames = Sys.getenv_opt "STOCHASTIC_HORN_TRACE_FRAMES" <> None

(* STOCHASTIC_HORN_TRACE_POINTS: rationals separated by commas; with it, a
   frame of a one-argument predicate is printed as its values there *)
let trace_points =
  match Sys.getenv_opt "STOCHASTIC_HORN_TRACE_POINTS" with
  | None -> []
  | Some s ->
      List.map (fun t -> Q.of_string (String.trim t)) (String.split_on_char ',' s)

(* ---------- unfolding and the outer search ---------- *)

(* [build ?region dom roots b]: the trace of body [b] over [dom] variables,
   its root's region being [region] (default true) and every inner node's
   region the conjunction of [region] with the conditions and draw supports
   enclosing it (see [node]). *)
let rec build ?(region = F.True) dom (roots : node array) = function
  | BTop -> mk ~region dom Top
  | BBot -> mk ~region dom Bot
  | BOr (a, b) ->
      mk ~region dom (Or (build ~region dom roots a, build ~region dom roots b))
  | BAnd (a, b) ->
      mk ~region dom (And (build ~region dom roots a, build ~region dom roots b))
  | BIte (c, a, b) ->
      mk ~region dom
        (Ite
           ( c,
             build ~region:(F.and_ [ region; c ]) dom roots a,
             build ~region:(F.and_ [ region; F.not_ c ]) dom roots b ))
  | BExists a -> mk ~region dom (Exists (build ~region (dom + 1) roots a))
  | BRnd (r, a) ->
      let inside = F.and_ [ region; le (qc r.lo) (v dom); le (v dom) (qc r.hi) ] in
      mk ~region dom (Rnd (r, build ~region:inside (dom + 1) roots a))
  | BCall (j, ts) -> mk ~region dom (Call (j, ts, roots.(j)))

(* one more unfolding: every call of the new step points at the previous
   step's root of its predicate, shared by reference *)
let unfold (sys : system) (roots : node array) =
  Array.mapi (fun i b -> build sys.arity.(i) roots b) sys.bodies

type answer = Proved of F.t list array | Refuted of F.t | Gave_up of string

(* ---------- what answered a search (for the certificate report) ---------- *)

(* The evidence behind the last proof or refutation of this domain's
   searches, kept so that [solve_qfl ~certificate:true] can report the
   pieces of the inductive bound that decided a query:
   - [Frames nodes]: a refinement search closed its trace -- two adjacent
     frames compared one below the other -- and [nodes] is the older frame of
     the pair, one node per predicate, whose bounds are the answer's
     inductive bound;
   - [Partitions f]: the lower iteration's candidate passed Park induction,
     [f] the bound per predicate held as partitions;
   - [Witness w]: a refutation; [w] is a formula over the initial
     predicate's arguments and the value variable whose upper reading lies
     below the least model.
   Recording it asks no question and changes no state a search reads. *)
type evidence =
  | Frames of node array
  | Partitions of pw array
  | Witness of F.t

type answered_by = {
  route : string;  (** frame_closure, lower_candidate or witness *)
  search : string;  (** the search's number and name in the run report *)
  depth : int;  (** the unfolding depth (or lower step) of the answer *)
  frame : int option;
      (** for [Frames]: the older frame's position in the trace, 0 being
          the newest unfolding *)
  evidence : evidence;
}

let last_answer_key : answered_by option ref Domain.DLS.key =
  Domain.DLS.new_key (fun () -> ref None)

let last_answer () = Domain.DLS.get last_answer_key

(* records what answered, naming the search the run report names (the
   current run and search of [stats_run_key] and [stats_search_key]) *)
let record_answer ~route ~depth ?frame evidence =
  let r = !(Domain.DLS.get stats_run_key)
  and i = !(Domain.DLS.get stats_search_key) in
  let search =
    match Hashtbl.find_opt (Domain.DLS.get stats_names_key) (r, i) with
    | Some name -> Printf.sprintf "%d:%s" i name
    | None -> string_of_int i
  in
  last_answer () := Some { route; search; depth; frame; evidence }

(* ---------- the zero set (a precomputation, off by default) ---------- *)

(* [zero_forall ~var phi]: forall x_var. phi, over the variables below [var],
   as not (exists x_var. not phi), the existential eliminated exactly
   ([exists_linear], else the covering of single-cell projections). *)
let zero_forall ~var phi =
  let neg = F.not_ phi in
  let ex =
    match exists_linear ~var neg with
    | Some f -> f
    | None -> cover ~nvars:(var + 1) ~nkeep:var neg
  in
  F.not_ ex

(* [zero_of zs dom b]: a formula over the [dom] variables of body [b] that
   implies b's value is 0 whenever every predicate j is 0 on the set [zs.(j)]:
   top is never 0, bottom always, a maximum is 0 where both are, a minimum
   where either is, a conditional by its branch, a supremum where the body is
   0 for every value of the bound variable, an expectation where it is 0 for
   every draw in the closed support with positive density (sufficient: an
   expectation of a function that is 0 on the support is 0), and a call where
   its arguments lie in the callee's set. *)
let rec zero_of (zs : F.t array) dom = function
  | BTop -> F.False
  | BBot -> F.True
  | BOr (a, b) -> F.and_ [ zero_of zs dom a; zero_of zs dom b ]
  | BAnd (a, b) -> F.or_ [ zero_of zs dom a; zero_of zs dom b ]
  | BIte (c, a, b) ->
      F.or_
        [ F.and_ [ c; zero_of zs dom a ]; F.and_ [ F.not_ c; zero_of zs dom b ] ]
  | BExists a -> zero_forall ~var:dom (zero_of zs (dom + 1) a)
  | BRnd (r, a) ->
      let supp =
        F.and_ [ le (qc r.lo) (v dom); le (v dom) (qc r.hi); F.atom r.density F.Gt ]
      in
      zero_forall ~var:dom (F.or_ [ F.not_ supp; zero_of zs (dom + 1) a ])
  | BCall (j, ts) -> subst_formula (fun w -> ts.(w)) zs.(j)

(* [zero_sets sys ~max_iter]: sets Z_j over each predicate's arguments with
   Z_j implies zero_of Z (body_j), as the greatest-fixpoint iteration
   Z^0 = true, Z^{k+1} = Z^k /\ zero_of Z^k (body) stopped when Z^k implies
   zero_of Z^k (body) for every predicate (decided exactly, an undecided check
   counting as not yet), or [None] after [max_iter] rounds.  Guarantee: the
   function g_j = 0 on Z_j and 1 elsewhere satisfies one-step(g) <= g, so the
   least model is at most g (Knaster-Tarski: the least fixpoint lies below
   every pre-fixpoint), i.e. every predicate is 0 on its set.  This is the
   analogue of the probability-0 precomputation of probabilistic model
   checkers (the states that cannot reach failure), here by quantifier
   elimination over the draws.  Each round's sets are rewritten as the
   covering of their own cells when that is smaller. *)
let zero_sets (sys : system) ~max_iter =
  timed "zero_sets" @@ fun () ->
  let n = Array.length sys.bodies in
  let rec loop k zs =
    let zs' =
      Array.mapi
        (fun i b ->
          let m = sys.arity.(i) in
          let z = F.and_ [ zs.(i); zero_of zs m b ] in
          let c =
            if m = 0 then z
            else try cover ~nvars:m ~nkeep:m z with Unknown _ -> z
          in
          if String.length (F.to_string c) < String.length (F.to_string z) then c else z)
        sys.bodies
    in
    let stable =
      List.for_all
        (fun i ->
          let d = F.and_ [ zs.(i); F.not_ zs'.(i) ] in
          (* a predicate without arguments has a closed formula, evaluated *)
          not
            (if sys.arity.(i) = 0 then F.eval_at [||] d
             else satisfiable ~site:"zero_fix" ~nvars:sys.arity.(i) d))
        (List.init n Fun.id)
    in
    if tracing then
      prerr_endline
        (Printf.sprintf "[stochastic-horn] zero set round %d: %s%s" k
           (String.concat "; "
              (Array.to_list
                 (Array.mapi
                    (fun i z ->
                      Printf.sprintf "%s %d chars" sys.names.(i)
                        (String.length (F.to_string z)))
                    zs')))
           (if stable then " (fixpoint)" else ""));
    if stable then Some zs
    else if k >= max_iter then None
    else loop (k + 1) zs'
  in
  loop 1 (Array.make n F.True)

(* the bound formula "0 on Z, at most 1 elsewhere" over m arguments and tau,
   downward closed *)
let zero_bound ~m z =
  let chi =
    F.and_ [ le zero (v m); le (v m) one; F.or_ [ F.not_ z; le (v m) zero ] ]
  in
  mark_down_closed chi ~n:m;
  chi

(* ---------- the zero set by polyhedra (a precomputation, off by default) ---------- *)

(* Whether the zero-set precomputation below runs (the MuCyc field
   [stochastic_horn_zero_set]). *)
let zero_set_on_key = Domain.DLS.new_key (fun () -> ref false)
let zero_set_on () = Domain.DLS.get zero_set_on_key

exception Poly_give_up of string


(* A union of polyhedra: a list of cubes, each a list of atoms p rel 0 with p
   linear and rel one of <, <=, =, >=, > (a disequality is split). *)
let max_cubes_zero = 4000

let cube_atoms_of (f : F.t) : (P.t * F.rel) list list =
  (* disjunctive normal form with negations pushed to the atoms *)
  let neg = function
    | F.Lt -> F.Ge | F.Le -> F.Gt | F.Eq -> F.Ne | F.Ne -> F.Eq | F.Ge -> F.Lt | F.Gt -> F.Le
  in
  let rec dnf pos (f : F.t) =
    match f with
    | F.True -> if pos then [ [] ] else []
    | F.False -> if pos then [] else [ [] ]
    | F.Not g -> dnf (not pos) g
    | F.Atom (p, rel) -> (
        if lin_form p = None then raise (Poly_give_up "a nonlinear atom");
        match if pos then rel else neg rel with
        | F.Ne -> [ [ (p, F.Lt) ]; [ (p, F.Gt) ] ]
        | r -> [ [ (p, r) ] ])
    | F.And fs | F.Or fs ->
        let conj = match f with F.And _ -> pos | _ -> not pos in
        let parts = List.map (dnf pos) fs in
        if not conj then List.concat parts
        else
          List.fold_left
            (fun acc d ->
              let prod = List.concat_map (fun c1 -> List.map (fun c2 -> c1 @ c2) d) acc in
              if List.length prod > max_cubes_zero then raise (Poly_give_up "too many cubes");
              prod)
            [ [] ] parts
  in
  dnf true f

let cube_formula c = F.and_ (List.map (fun (p, r) -> F.atom p r) c)
let union_formula u = F.or_ (List.map cube_formula u)

(* product of two unions (intersection), empty cubes dropped *)
let union_and ~nvars a b =
  let prod = List.concat_map (fun c1 -> List.map (fun c2 -> c1 @ c2) b) a in
  if List.length prod > max_cubes_zero then raise (Poly_give_up "too many cubes");
  List.filter (fun c -> satisfiable ~site:"zero_cube" ~nvars (cube_formula c)) prod

(* [forall_box ~var ~lo ~hi c]: the cube of x with c(x, z) for every z in
   [lo, hi] (z = variable [var]), atom by atom: an inequality whose z
   coefficient b is nonzero holds for every z iff it holds at the endpoint
   that maximises (for <, <=) or minimises (for >, >=) its left side; an
   equality with b <> 0 holds for every z only when lo = hi.  Exact for one
   cube; for a union, the union of the cubes' results is a subset of the
   exact answer (a box covered only by several cubes together is lost), which
   is the safe direction here. *)
let forall_box ~var ~lo ~hi (c : (P.t * F.rel) list) =
  let ok = ref true in
  let c' =
    List.map
      (fun (p, rel) ->
        match lin_form p with
        | None -> raise (Poly_give_up "a nonlinear atom")
        | Some (_, coeffs) -> (
            let b = Option.value (List.assoc_opt var coeffs) ~default:Q.zero in
            if Q.equal b Q.zero then (p, rel)
            else
              let at z = subst_poly (fun w -> if w = var then qc z else v w) p in
              let pos = Q.sign b > 0 in
              match rel with
              | F.Lt | F.Le -> (at (if pos then hi else lo), rel)
              | F.Gt | F.Ge -> (at (if pos then lo else hi), rel)
              | F.Eq ->
                  if not (Q.equal lo hi) then ok := false;
                  (at lo, rel)
              | F.Ne -> raise (Poly_give_up "a disequality in a cube")))
      c
  in
  if !ok then Some c' else None

(* [zero_poly zs dom b]: as [zero_of], on unions of polyhedra: a union of
   cubes over the [dom] variables on which body [b] is 0 whenever each
   predicate j is 0 on the union zs.(j); a subset of [zero_of]'s set (the
   universal quantifiers are taken cube by cube, see [forall_box]).
   Raises [Poly_give_up] on a nonlinear atom, a call with nonlinear
   arguments or too many cubes. *)
let rec zero_poly (zs : (P.t * F.rel) list list array) dom = function
  | BTop -> []
  | BBot -> [ [] ]
  | BOr (a, b) -> union_and ~nvars:dom (zero_poly zs dom a) (zero_poly zs dom b)
  | BAnd (a, b) -> zero_poly zs dom a @ zero_poly zs dom b
  | BIte (c, a, b) ->
      union_and ~nvars:dom (cube_atoms_of c) (zero_poly zs dom a)
      @ union_and ~nvars:dom (cube_atoms_of (F.not_ c)) (zero_poly zs dom b)
  | BExists a ->
      (* for every real value of the bound variable: only the cubes that do
         not mention it *)
      List.filter
        (fun c ->
          List.for_all
            (fun (p, _) ->
              match lin_form p with
              | Some (_, coeffs) -> not (List.mem_assoc dom coeffs)
              | None -> false)
            c)
        (zero_poly zs (dom + 1) a)
  | BRnd (r, a) ->
      List.filter_map (forall_box ~var:dom ~lo:r.lo ~hi:r.hi) (zero_poly zs (dom + 1) a)
      |> List.filter (fun c -> satisfiable ~site:"zero_cube" ~nvars:dom (cube_formula c))
  | BCall (j, ts) ->
      if Array.exists (fun t -> lin_form t = None) ts then
        raise (Poly_give_up "a call with nonlinear arguments");
      List.map
        (List.map (fun (p, rel) -> (subst_poly (fun w -> ts.(w)) p, rel)))
        zs.(j)

(* [enlarge ~nvars u]: the same union with each cube made maximal inside it,
   atom by atom: an atom is dropped when the cube without it still lies in the
   union (an exact check), and a cube included in another is dropped.  The set
   is unchanged (every new cube lies in the union and contains the old one).
   Why: the conditionals cut the sets into cubes along their guards, and the
   cube-by-cube universal step of [forall_box] loses every box that only
   several cubes cover together; on the two-room system the iteration shrank
   to the empty set that way, while the set's maximal cubes (one per warm
   room) contain every box that lies in the set. *)
let enlarge ~nvars (u : (P.t * F.rel) list list) =
  let whole = union_formula u in
  let inside c = not (satisfiable ~site:"zero_enlarge" ~nvars (F.and_ [ cube_formula c; F.not_ whole ])) in
  let grow c =
    List.fold_left
      (fun kept a ->
        let without = List.filter (fun b -> b != a) kept in
        if inside without then without else kept)
      c c
  in
  (* coalescing, after the simplest case of isl's: the atoms of each cube
     that hold on the other form a candidate H containing both; when H lies in
     the union it replaces them (a split along a conditional's guard, A /\ c
     and A /\ not c, becomes A) *)
  let valid_on c (p, rel) =
    not (satisfiable ~site:"zero_enlarge" ~nvars
           (F.and_ [ cube_formula c; F.not_ (F.atom p rel) ]))
  in
  let rec coalesce cubes =
    let rec pairs = function
      | [] -> None
      | c1 :: rest -> (
          match
            List.find_map
              (fun c2 ->
                let h =
                  List.filter (valid_on c2) c1 @ List.filter (valid_on c1) c2
                in
                if inside h then Some (c2, h) else None)
              rest
          with
          | Some (c2, h) -> Some (c1, c2, h)
          | None -> pairs rest)
    in
    match pairs cubes with
    | None -> cubes
    | Some (c1, c2, h) ->
        coalesce (h :: List.filter (fun c -> c != c1 && c != c2) cubes)
  in
  let cubes = coalesce (List.map grow u) in
  let sub c1 c2 =
    not (satisfiable ~site:"zero_enlarge" ~nvars
           (F.and_ [ cube_formula c1; F.not_ (cube_formula c2) ]))
  in
  let rec dedup acc = function
    | [] -> List.rev acc
    | c :: rest ->
        if List.exists (fun d -> sub c d) acc || List.exists (fun d -> sub c d) rest then dedup acc rest
        else dedup (c :: acc) rest
  in
  if nvars = 0 then cubes else dedup [] cubes

(* [zero_sets_poly sys ~max_iter]: the greatest-fixpoint iteration
   Z^0 = everything, Z^{k+1} = zero_poly Z^k (body), on unions of polyhedra,
   stopped at the first k with Z^k included in Z^{k+1} (decided exactly), or
   [None] after [max_iter] rounds or when a body is not affine with box draws.
   Guarantee at a stop: Z^k is included in zero_poly Z^k (body), which is
   included in zero_of Z^k (body), so 0 on Z^k and 1 elsewhere is a
   pre-fixpoint of the one-step operator and the least model is 0 on Z^k.
   For an affine system with draws from boxes this is the maximal robust
   controlled invariant (viability kernel) computation, the union over a
   minimum's branches being the controller's choice; a cube's preimage under
   an affine call of the Minkowski difference with the box is each facet
   moved inward by the box's support ([forall_box]). *)
let zero_sets_poly (sys : system) ~max_iter =
  timed "zero_sets_poly" @@ fun () ->
  let n = Array.length sys.bodies in
  let included i (a : (P.t * F.rel) list list) b =
    let m = sys.arity.(i) in
    let d = F.and_ [ union_formula a; F.not_ (union_formula b) ] in
    not (if m = 0 then F.eval_at [||] d else satisfiable ~site:"zero_fix" ~nvars:m d)
  in
  let rec loop k zs growing =
    let zs' =
      Array.mapi (fun i b -> enlarge ~nvars:sys.arity.(i) (zero_poly zs sys.arity.(i) b)) sys.bodies
    in
    let stable = List.for_all (fun i -> included i zs.(i) zs'.(i)) (List.init n Fun.id) in
    if tracing then
      prerr_endline
        (Printf.sprintf "[stochastic-horn] polyhedral zero set round %d: %s%s" k
           (String.concat "; "
              (Array.to_list
                 (Array.mapi
                    (fun i z -> Printf.sprintf "%s %d cubes" sys.names.(i) (List.length z))
                    zs')))
           (if stable then " (fixpoint)" else ""));
    if tracing && Sys.getenv_opt "STOCHASTIC_HORN_TRACE_READ" <> None then
      Array.iteri
        (fun i z ->
          prerr_endline
            (Printf.sprintf "  %s: %s" sys.names.(i) (F.to_string (union_formula z))))
        zs';
    let size zs = Array.fold_left (fun a z -> a + List.length z) 0 zs in
    let growing = if size zs' > size zs then growing + 1 else 0 in
    if stable then Some (Array.map union_formula zs)
    else if k >= max_iter then None
    else if growing >= 3 then (
      (* a set described by more cubes three rounds running is not
         settling: on a counting recursion (three_var_adversarial_allocation,
         one more cube per round) the rounds took the whole 300 s budget
         before the search began, and that file's refutation was lost *)
      trace (fun () -> "polyhedral zero set abandoned: the cube count grows");
      None)
    else loop (k + 1) zs' growing
  in
  try loop 1 (Array.make n [ [] ]) 0
  with Poly_give_up r ->
    trace (fun () -> "polyhedral zero set skipped: " ^ r);
    None

(* A diagnostic, off by default: with STOCHASTIC_HORN_SEED naming a file of
   lines "NAME<TAB>REGION<TAB>VALUE" (SMT-LIB formula and term over x0 ..
   x(m-1), the predicate's arguments; regions disjoint and covering, values in
   [0, 1]), the first step does not search: it checks whether the given
   function f is an inductive bound by the procedure's own refinement, and
   answers [Gave_up] whatever it finds (never a proof).  It writes f as the
   bound of a previous-frame root, unfolds once, and refines the new root
   against the cap whose lower reading is f; a success with the previous
   frame's bound left as written means that the one-step bound of f is at most
   f.  Then it refines the initial predicate's new root against the query's
   cap.  Each step is reported on stderr with its CPU time, the bound
   versions it changed and its verdict ([seed_step_verdict]), and a last
   SUMMARY line accepts the seed only when every step was accepted.  Why: to
   tell a search that cannot find the pieces of a known inductive bound from
   one that cannot afford to check it. *)
let seed_pieces (sys : system) file =

    List.filter_map
      (fun line ->
        match String.split_on_char '\t' line with
        | [ name; region; value ] -> (
            let rd s =
              match CadSmtLib.read (Core.Sexp.of_string s) with
              | Ok f -> f
              | Error why -> failwith ("seed: " ^ why)
            in
            let i =
              match
                List.find_opt
                  (fun j -> String.equal sys.names.(j) name)
                  (List.init (Array.length sys.names) Fun.id)
              with
              | Some j -> j
              | None -> failwith ("seed: unknown predicate " ^ name)
            in
            match CadSmtLib.term (CadSmtLib.subst [] (Core.Sexp.of_string value)) with
            | p -> Some (i, rd region, p)
            | exception CadSmtLib.Bad why -> failwith ("seed: bad value " ^ why))
        | _ -> None)
      (In_channel.with_open_text file In_channel.input_lines)

(* the seed of predicate [i] as a bound formula (downward closed) and as a cap,
   both over the predicate's arguments and tau *)
let seed_formulas (sys : system) pieces i =
  let tau m = v m in
  let m = sys.arity.(i) in
  let mine = List.filter (fun (j, _, _) -> j = i) pieces in
  let chi =
    F.and_
      [
        le zero (tau m);
        le (tau m) one;
        F.or_ (List.map (fun (_, r, p) -> F.and_ [ r; le (tau m) p ]) mine);
      ]
  in
  mark_down_closed chi ~n:m;
  (chi, F.or_ (List.map (fun (_, r, p) -> F.and_ [ r; le p (tau m) ]) mine))

(* The verdict printed for one step of [seed_check]: the step is a proof step
   only when the refinement succeeded AND left every previous-frame bound as
   the seed wrote it ([changed] empty).  A success that changed a previous
   frame proved the step with bounds the seed does not contain, so it says
   nothing about the seed, and a report reading "success, previous-frame
   bounds changed: P" is easy to take for a proof of the seed.  Hence the
   verdict is printed in words on every step. *)
let seed_step_verdict ~success ~result ~changed =
  if success && List.is_empty changed then "ACCEPTED-AS-PROOF"
  else if success then
    "NOT A PROOF: previous frame changed (" ^ String.concat "," changed ^ ")"
  else "NOT A PROOF: " ^ result

let seed_check (sys : system) ~init ~cap file =
  let pieces = seed_pieces sys file in
  let preds = List.sort_uniq Int.compare (List.map (fun (i, _, _) -> i) pieces) in
  let base = Array.map (fun a -> mk a Bot) sys.arity in
  let prev = unfold sys base in
  let chis = Hashtbl.create 4 and caps = Hashtbl.create 4 in
  List.iter
    (fun i ->
      let chi, q = seed_formulas sys pieces i in
      Hashtbl.replace chis i chi;
      Hashtbl.replace caps i q;
      prev.(i).ub <- [ chi ];
      prev.(i).ver <- prev.(i).ver + 1)
    preds;
  let vers () = Array.map (fun (nd : node) -> nd.ver) prev in
  let roots = unfold sys prev in
  let steps = ref 0 and accepted = ref 0 in
  let report what f =
    let t0 = Sys.time () and v0 = vers () in
    let r = try (match f () with Success -> "success" | Failure _ -> "failure") with Unknown r -> "unknown: " ^ r in
    let changed =
      List.filter_map
        (fun i -> if (vers ()).(i) <> v0.(i) then Some sys.names.(i) else None)
        (List.init (Array.length prev) Fun.id)
    in
    let verdict = seed_step_verdict ~success:(String.equal r "success") ~result:r ~changed in
    incr steps;
    if String.equal verdict "ACCEPTED-AS-PROOF" then incr accepted;
    prerr_endline
      (Printf.sprintf "[stochastic-horn seed] %s: %s, %.2f s CPU, previous-frame bounds changed: %s -- %s"
         what r (Sys.time () -. t0) (String.concat "," changed) verdict)
  in
  List.iter
    (fun i ->
      report ("one step of the seed of " ^ sys.names.(i) ^ " below the seed")
        (fun () -> refine roots.(i) (Hashtbl.find caps i)))
    preds;
  (* the initial predicate against the query, its callees' bounds being the
     seed (and whatever the step above added) *)
  report "the query over the seeded frame" (fun () -> refine (unfold sys prev).(init) cap);
  (* the seed is a proof only when every step was accepted *)
  prerr_endline
    (if !accepted = !steps then
       Printf.sprintf "[stochastic-horn seed] SUMMARY: ACCEPTED-AS-PROOF (all %d steps succeeded with the previous frame unchanged)" !steps
     else
       Printf.sprintf "[stochastic-horn seed] SUMMARY: NOT A PROOF (%d of %d steps not accepted)" (!steps - !accepted) !steps);
  Some (Gave_up "seed check (a diagnostic) done")

(* ---------- strategy restriction for minima (an experiment, off by default) ---------- *)

(* [body_value gz dom b]: the value of body [b] (over [dom] variables) when
   each predicate j is read as the partition gz.(j), as a partition; a chain
   of box draws ending in a call is integrated in the callee's coordinates as
   in [shift_reading].  [Unknown] for a supremum or a shape it cannot read. *)
let rec body_value (gz : pw array) dom (b : body) : pw =
  match b with
  | BTop -> [ (F.True, rconst Q.one) ]
  | BBot -> [ (F.True, rconst Q.zero) ]
  | BOr (a, c) -> pw_max ~nvars:dom (body_value gz dom a) (body_value gz dom c)
  | BAnd (a, c) -> pw_min ~nvars:dom (body_value gz dom a) (body_value gz dom c)
  | BIte (c, a, e) ->
      pw_group
        (List.filter
           (fun (phi, _) -> satisfiable ~site:"strategy" ~nvars:dom phi)
           (List.map (fun (phi, r) -> (F.and_ [ c; phi ], r)) (body_value gz dom a)
           @ List.map (fun (phi, r) -> (F.and_ [ F.not_ c; phi ], r)) (body_value gz dom e)))
  | BExists _ -> raise (Unknown "a supremum in a strategy's comparison")
  | BCall (j, ts) -> compose gz.(j) ts
  | BRnd _ -> (
      (* the chain of draws down to a call, in the callee's coordinates *)
      let rec chain d b acc =
        match b with
        | BRnd (r, a) when P.is_const r.density -> chain (d + 1) a ((d, r) :: acc)
        | BCall (j, ts) -> Some (List.rev acc, j, ts)
        | _ -> None
      in
      match chain dom b [] with
      | None -> raise (Unknown "a draw not followed by a call")
      | Some (draws, j, ts) ->
          let m = Array.length ts in
          let place (k, _) =
            match
              List.filter_map
                (fun i ->
                  match lin_form ts.(i) with
                  | Some (_, cs) -> (
                      match List.assoc_opt k cs with
                      | Some c when not (Q.equal c Q.zero) -> Some (i, c)
                      | _ -> None)
                  | None -> None)
                (List.init m Fun.id)
            with
            | [ p ] -> p
            | _ -> raise (Unknown "a draw in several arguments")
          in
          let places = List.map place draws in
          let base =
            Array.mapi
              (fun i t ->
                List.fold_left2
                  (fun t (k, _) (i', c) -> if i' = i then P.sub t (P.scale c (v k)) else t)
                  t draws places)
              ts
          in
          let h =
            List.fold_left2
              (fun h (_, r) (i, c) ->
                match
                  if !(box_integrate ()) then
                    timed "box_integrate" (fun () -> box_shift_integrate ~m h i c r)
                  else None
                with
                | Some g -> g
                | None ->
                let shift =
                  Array.init m (fun w -> if w = i then P.add (v w) (P.scale c (v m)) else v w)
                in
                integrate ~n:m r (compose h shift))
              gz.(j) (List.rev draws) (List.rev places)
          in
          compose h base)

(* [body_gt gz dom b f]: formulas over [dom] variables whose union is the
   set where the value of body [b] with each predicate j read as gz.(j)
   ([body_value]) exceeds the partition [f] of the same domain; every
   formula returned was found satisfiable or undecided ([satisfiable]
   answers true on an undecided query), so [[]] means b <= f everywhere.
   [Unknown] exactly where [body_value] raises it: every leaf -- a constant,
   a call, a chain of draws ending in a call -- is read by [body_value], and
   every leaf is read (no branch is skipped because another one's set is
   empty).
   Exact, by the pointwise identities, with g(e) = {x : e(x) > f(x)}:
     g(v) = union over pieces (phi, r) of v and (psi, s) of f of
            phi /\ psi /\ r > s   (for a partition v; the comparison is valid
            there, each denominator being nonzero on its own piece),
     g(ite(c, a, e)) = (c /\ g(a)) \/ (not c /\ g(e)),
     g(max(a, b)) = g(a) \/ g(b),   g(min(a, b)) = g(a) /\ g(b),
   the last as the pairwise conjunctions of the two unions' formulas.
   Why: deciding F(f) <= f this way never forms the minimum's partition.
   The minimum's partition compares the commands' values with each other
   (degree-2 atoms between two values), and its pieces, grouped by value,
   are disjunctions that the next minimum conjoins with every piece of the
   third command: on the two-room minimising controller 1072 of the 1241
   products were empty and their tests took 145 s of the check's 185 s (1
   run, every query dumped), the 70 largest (16-64 kB) 79 s even when each
   product was tested once.  Here every value is compared only with f's
   constants, and a conjunction holds one piece per command. *)
let rec body_gt (gz : pw array) dom (b : body) (f : pw) : F.t list =
  let nonempty phi = satisfiable ~site:"gt" ~nvars:dom phi in
  match b with
  | BOr (a, c) ->
      let ga = body_gt gz dom a f in
      ga @ body_gt gz dom c f
  | BAnd (a, c) ->
      let ga = body_gt gz dom a f in
      let gc = body_gt gz dom c f in
      List.concat_map
        (fun x -> List.filter_map (fun y -> let chi = F.and_ [ x; y ] in if nonempty chi then Some chi else None) gc)
        ga
  | BIte (c, a, e) ->
      let ga = body_gt gz dom a f in
      let ge = body_gt gz dom e f in
      List.filter nonempty (List.map (fun x -> F.and_ [ c; x ]) ga)
      @ List.filter nonempty (List.map (fun x -> F.and_ [ F.not_ c; x ]) ge)
  | BExists _ -> raise (Unknown "a supremum in a strategy's comparison")
  | BTop | BBot | BCall _ | BRnd _ ->
      List.concat_map
        (fun (phi, r) ->
          List.filter_map
            (fun (psi, s) ->
              if rat_equal r s then None
              else
                let chi = F.and_ [ phi; psi; rat_cmp r F.Gt s ] in
                if nonempty chi then Some chi else None)
            f)
        (body_value gz dom b)

(* [restrict_minima gz sys]: the system with every minimum min(a, b) replaced
   by a conditional choosing, at each point, a branch whose value under gz is
   the smaller (a on ties).  Sound for upper bounds: a minimum is at most each
   of its branches, so the least model of the restricted system lies above
   the original's, and a bound proved for it holds for the original; its
   inductive bound u is inductive for the original too, since the original's
   one-step operator lies below the restricted one's.  With gz the function 0
   on the zero sets and 1 elsewhere, a branch that keeps a point of its zero
   set there has value 0, so the restriction keeps the zero sets (the choice
   on them is a branch of value 0) and the zero-set bound stays valid for it.
   The point of the choice is the controller of the paper's two-room example:
   the search over a minimum of three draws asks, at every depth, which branch
   meets each cap, while a fixed choice is as cheap as the fixed controller. *)
(* the template of a selection over [dom] variables: the polynomials of the
   body's conditions and of the zero sets (as called there), and the
   differences of the variables two by two *)
let rec body_polys dom (b : body) =
  match b with
  | BTop | BBot | BCall _ -> []
  | BOr (a, c) | BAnd (a, c) -> body_polys dom a @ body_polys dom c
  | BIte (c, a, e) -> F.polys c @ body_polys dom a @ body_polys dom e
  | BExists _ | BRnd _ -> []

let rec restrict_body ?(template = []) ?zinfo ?(path = F.True) gz dom (b : body) : body =
  match b with
  | BTop | BBot | BCall _ -> b
  | BOr (a, c) -> BOr (restrict_body ~template ?zinfo ~path gz dom a, restrict_body ~template ?zinfo ~path gz dom c)
  | BIte (c, a, e) ->
      BIte
        ( c,
          restrict_body ~template ?zinfo ~path:(F.and_ [ path; c ]) gz dom a,
          restrict_body ~template ?zinfo ~path:(F.and_ [ path; F.not_ c ]) gz dom e )
  | BExists a -> BExists (restrict_body gz (dom + 1) a)
  | BRnd (r, a) -> BRnd (r, restrict_body gz (dom + 1) a)
  | BAnd (a, c) ->
      let va = body_value gz dom a and vc = body_value gz dom c in
      let wins m =
        match
          ( List.find_opt (fun (phi, _) -> F.eval_at m phi) va,
            List.find_opt (fun (psi, _) -> F.eval_at m psi) vc )
        with
        | Some (_, r), Some (_, s) -> F.eval_at m (rat_cmp r F.Le s)
        | _ -> true
      in
      (* With a template (dom <= 3, linear), the choice is made per cell of the
         template's decomposition, at the cell's sample point: the region is
         then a union of cells of a few linear polynomials (rewritten as
         maximal cubes below).  Choosing per piece of a's value instead gave a
         70 kB region on the two-room min controller, whose readings stalled
         the restricted search. *)
      let template_choice =
        let polys =
          List.sort_uniq P.compare
            (List.filter (fun p -> not (P.is_const p)) template)
        in
        if dom = 0 || dom > 3 || polys = []
           || List.exists (fun p -> lin_form p = None) polys
        then None
        else
          let cad = Cad.Decomp.make dom polys in
          (* each cell is decided at a point where the choice matters: outside
             the zero set (inside it [zero_split] decides) and where some
             branch's value is below 1; a cell with no such point takes a *)
          let outside =
            match zinfo with Some (_, zf, zdom) when zdom = dom -> F.not_ zf | _ -> F.True
          in
          let below1 f = F.or_ (List.map (fun (phi, r) -> F.and_ [ phi; rat_cmp r F.Lt (rconst Q.one) ]) f) in
          (* and on the path to this minimum (the conditions it sits under):
             a sample outside the state box chose the wrong branch for a whole
             cell of the two-room system *)
          let differ =
            F.or_
              (List.concat_map
                 (fun (phi, r) ->
                   List.map (fun (psi, s) -> F.and_ [ phi; psi; rat_cmp r F.Ne s ]) vc)
                 va)
          in
          (* a point where the two values differ: at a point where both are 1
             (every branch leaves the zero set for sure in one step) a tie
             chose the first branch for the whole room-1-colder cell *)
          let relevant = F.and_ [ path; outside; differ ] in
          ignore below1;
          Some
            (F.or_
               (List.filter_map
                  (fun (c : Cad.Decomp.cell) ->
                    let f = c.Cad.Decomp.formula in
                    match sat_at "strategy" ~nvars:dom (F.and_ [ f; relevant ]) with
                    | S.Sat m ->
                        let w = wins m in
                        if tracing then (
                          let show f =
                            match List.find_opt (fun (phi, _) -> F.eval_at m phi) f with
                            | Some (_, r) -> P.to_string r.num ^ " / " ^ P.to_string r.den
                            | None -> "none"
                          in
                          prerr_endline
                            (Printf.sprintf "[stochastic-horn strategy]   first %s; second %s; %d and %d pieces"
                               (show va) (show vc) (List.length va) (List.length vc)));
                        if tracing then
                          prerr_endline
                            (Printf.sprintf "[stochastic-horn strategy] cell %s: sample (%s) -> %s"
                               (F.to_string f)
                               (String.concat ", " (Array.to_list (Array.map Ran.to_string m)))
                               (if w then "first" else "second"));
                        if w then Some f else None
                    | S.Unsat -> Some f
                    | exception S.Unknown _ -> Some f)
                  (Cad.Decomp.leaves cad)))
      in
      (* the choice per piece of a's value, decided at one point of the piece
         (a model): a where a's value there is at most c's.  Any region is a
         sound selection; deciding it per pair of pieces cost one solver call
         per product of pieces and did not finish in 8 minutes on the two-room
         min controller *)
      (* inside the zero set, a where a alone keeps the point in it (the
         polyhedral zero_poly of branch a, a few cubes); outside, the template's
         cells.  On the zero set the chosen branch then keeps the zero set, and
         the template (without the zero set's polynomials) stays small. *)
      let zero_split =
        match (zinfo, template_choice) with
        | Some (zcubes, zf, zdom), Some tc when zdom = dom -> (
            match zero_poly zcubes dom a with
            | za -> Some (F.or_ [ F.and_ [ zf; union_formula za ]; F.and_ [ F.not_ zf; tc ] ])
            | exception Poly_give_up _ -> None)
        | _ -> None
      in
      let choose_a =
        match (zero_split, template_choice) with
        | Some f, _ -> f
        | None, Some f -> f
        | None, None ->
        F.or_
          (List.filter_map
             (fun (phi, r) ->
               match sat_at "strategy" ~nvars:dom phi with
               | S.Unsat -> None
               | exception S.Unknown _ -> None
               | S.Sat m -> (
                   match List.find_opt (fun (psi, _) -> F.eval_at m psi) vc with
                   | None -> Some phi
                   | Some (_, s) ->
                       if F.eval_at m (rat_cmp r F.Le s) then Some phi else None))
             va)
      in
      (* the region as maximal cubes when its atoms are linear: the union of
         the integration's cells carried every cell boundary into the
         restricted system's caps (a 72 kB reading over two variables did not
         finish in 860 s at depth 2 of A_min_p90) *)
      let choose_a =
        match zero_split with
        | Some _ -> choose_a
        | None -> (
            try union_formula (enlarge ~nvars:dom (cube_atoms_of choose_a))
            with Poly_give_up _ -> choose_a)
      in
      if tracing then
        prerr_endline
          (Printf.sprintf "[stochastic-horn strategy] region over %d variables: %d chars" dom
             (String.length (F.to_string choose_a)));
      BIte (choose_a, restrict_body ~template ?zinfo ~path gz dom a, restrict_body ~template ?zinfo ~path gz dom c)

(* whether upper-bound queries are first searched on the system with every
   minimum restricted to a branch (the MuCyc field [stochastic_horn_strategy]) *)
let strategy_on_key = Domain.DLS.new_key (fun () -> ref false)
let strategy_on () = Domain.DLS.get strategy_on_key

let rec has_min = function
  | BAnd _ -> true
  | BTop | BBot | BCall _ -> false
  | BOr (a, c) | BIte (_, a, c) -> has_min a || has_min c
  | BExists a | BRnd (_, a) -> has_min a

(* [zero_lemmas_in_frames sys frames] (with [stochastic_horn_zero_generalise]):
   for every predicate and every frame from the oldest real one to the newest
   ([frames] is newest first, the base last), each cube on which the frame's
   bound already reads 0 is generalised IC3-style -- each literal dropped in
   turn and kept dropped when the frame's root blocks the obligation "0 on the
   larger cube" (a refinement against the frame below, i.e. relative
   inductiveness at value 0) -- and the generalised cube is then pushed to every
   newer frame, as an obligation each newer root blocks or fails.  Sound: every
   change is a checked strengthening by [refine]; a failure is discarded.  Why:
   on the two-room system the frames carried the 0.9 piece on the initial
   region but never "0 on the safe set" as one region (checked against a known
   box-shaped inductive bound), so the frames did not close. *)
let zero_lemmas_in_frames (sys : system) (frames : node array list) =
  timed "zero_lemmas" @@ fun () ->
  let real = match List.rev frames with _base :: rest -> rest | [] -> [] in
  Array.iteri
    (fun i m ->
      let rec over = function
        | [] -> ()
        | (fr : node array) :: newer ->
            let nd = fr.(i) in
            let cubes =
              match bound_pw nd with
              | f -> (
                  let zero_region =
                    F.or_
                      (List.filter_map
                         (fun (phi, r) -> if P.is_zero r.num then Some phi else None)
                         f)
                  in
                  (* the region's disjuncts, each as its list of conjuncts (any
                     formulas: the reading's cells need not be linear) *)
                  let rec disj = function F.Or fs -> List.concat_map disj fs | f -> [ f ] in
                  let rec conj = function F.And fs -> List.concat_map conj fs | f -> [ f ] in
                  match zero_region with
                  | F.False -> []
                  | z -> List.map conj (disj z))
              | exception Unknown _ -> []
            in
            let ob cube = F.and_ (cube @ [ cmp (v m) F.Eq zero ]) in
            let blocks (n : node) cube =
              match refine n (ob cube) with
              | Success -> true
              | Failure _ -> false
              | exception Unknown _ -> false
            in
            List.iter
              (fun cube ->
                let grown =
                  List.fold_left
                    (fun kept a ->
                      let without = List.filter (fun b -> b != a) kept in
                      if without <> [] && blocks nd without then without else kept)
                    cube cube
                in
                trace (fun () ->
                    Printf.sprintf "zero lemma: %s, frame of node %d: cube of %d literals grown to %d: %s"
                      sys.names.(i) nd.id (List.length cube) (List.length grown)
                      (F.to_string (F.and_ grown)));
                if List.length grown < List.length cube then (
                  timed "zero_lemma_grown" ignore;
                  List.iter (fun (nfr : node array) -> ignore (blocks nfr.(i) grown)) newer))
              (List.filteri (fun k _ -> k < 4) cubes);
            over newer
      in
      if m > 0 then over real)
    sys.arity

(* whether the search proposes the query's own shape as an inductive bound
   ([query_lemma_check]); the MuCyc field [stochastic_horn_query_lemma] *)
let query_lemma_key = Domain.DLS.new_key (fun () -> ref false)
let query_lemma () = Domain.DLS.get query_lemma_key

(* with [query_lemma]: whether the candidate's zero part comes only from the
   zero lemmas the search itself learnt by relative induction (those the
   newest frame of the predicate carries, then all learnt so far), never
   from the polyhedral greatest fixpoint ([zero_sets_poly]); the MuCyc
   field [stochastic_horn_query_lemma_learnt] *)
let query_lemma_learnt_key = Domain.DLS.new_key (fun () -> ref false)
let query_lemma_learnt () = Domain.DLS.get query_lemma_learnt_key

(* [inner_boxes ~nvars ~grid z]: a union of axis-aligned boxes contained in
   [z], or [None].  [z] is a disjunction of conjunctions of linear atoms;
   for each conjunction K, the box starts from K's own one-variable bounds,
   and each atom in several variables whose variable k lacks a bound in the
   direction the atom constrains, while every other variable of the atom has
   both bounds, gives k the bound that holds the atom at the box's worst
   corner, rounded inward to the grid 1/[grid]; repeated while bounds are
   added.  A box is kept only when it is exactly contained in K (an
   unsatisfiable box /\ not K) and bounded.  Contained in [z] by
   construction; the union is empty ([None]) when no box is kept.  Why: the
   polyhedral zero set of the two-room controller has slanted facets
   (preimages under the dynamics), so every integral of a bound built on it
   needs a decomposition; a union of boxes inside it is still a set where the
   least model is 0, and its integrals have the closed form of
   [box_shift_integrate]. *)
let inner_boxes ~nvars ~grid (z : F.t) : F.t option =
  let g = Q.of_int grid in
  let up q = let x = Q.mul q g in Q.div (Q.of_bigint (Z.cdiv (Q.num x) (Q.den x))) g in
  let down q = let x = Q.mul q g in Q.div (Q.of_bigint (Z.fdiv (Q.num x) (Q.den x))) g in
  let cubes = match z with F.Or l -> l | f -> [ f ] in
  let box_of cube =
    let atoms = match cube with F.And l -> l | f -> [ f ] in
    let lo = Array.make nvars None and hi = Array.make nvars None in
    let tighten_lo k b = match lo.(k) with Some b' when Q.geq b' b -> () | _ -> lo.(k) <- Some b in
    let tighten_hi k b = match hi.(k) with Some b' when Q.leq b' b -> () | _ -> hi.(k) <- Some b in
    (* each atom as (c0, coefficients) with the atom meaning c0 + sum >= 0,
       or None *)
    let ge_form = function
      | F.Atom (p, rel) -> (
          match (lin_form p, rel) with
          | Some (c0, cs), (F.Ge | F.Gt) -> Some (c0, cs)
          | Some (c0, cs), (F.Le | F.Lt) -> Some (Q.neg c0, List.map (fun (w, a) -> (w, Q.neg a)) cs)
          | _ -> None)
      | _ -> None
    in
    let forms = List.map ge_form atoms in
    if List.exists Option.is_none forms then None
    else
      let forms = List.map Option.get forms in
      List.iter
        (function
          | c0, [ (k, a) ] when k < nvars ->
              let b = Q.div (Q.neg c0) a in
              if Q.gt a Q.zero then tighten_lo k b else tighten_hi k b
          | _ -> ())
        forms;
      let progress = ref true in
      while !progress do
        progress := false;
        List.iter
          (fun (c0, cs) ->
            if List.length cs >= 2 then
              List.iter
                (fun (k, a) ->
                  let need_lo = Q.gt a Q.zero in
                  let missing = Option.is_none (if need_lo then lo.(k) else hi.(k)) in
                  let others = List.filter (fun (w, _) -> w <> k) cs in
                  let worst =
                    List.fold_left
                      (fun acc (w, b) ->
                        match acc with
                        | None -> None
                        | Some s ->
                            let corner = if Q.gt b Q.zero then lo.(w) else hi.(w) in
                            Option.map (fun x -> Q.add s (Q.mul b x)) corner)
                      (Some c0) others
                  in
                  match worst with
                  | Some s when missing ->
                      let bound = Q.div (Q.neg s) a in
                      progress := true;
                      if need_lo then lo.(k) <- Some (up bound) else hi.(k) <- Some (down bound)
                  | _ -> ())
                cs)
          forms
      done;
      if Array.exists Option.is_none lo || Array.exists Option.is_none hi then None
      else
        let box =
          F.and_
            (List.concat
               (List.init nvars (fun k ->
                    [ F.atom (P.sub (v k) (qc (Option.get lo.(k)))) F.Ge;
                      F.atom (P.sub (v k) (qc (Option.get hi.(k)))) F.Le ])))
        in
        if satisfiable ~site:"inner_box" ~nvars box
           && not (satisfiable ~site:"inner_box" ~nvars (F.and_ [ box; F.not_ cube ]))
        then Some box
        else None
  in
  match List.filter_map box_of cubes with [] -> None | bs -> Some (F.or_ bs)

(* [rect_minus_box (l0, h0, l1, h1) (a0, b0, a1, b1)]: the closed rectangle
   [a0, b0] x [a1, b1] minus the open box (l0, h0) x (l1, h1), as at most
   four closed rectangles of positive area whose interiors are pairwise
   disjoint: the parts left and right of the box (full height), and below
   and above it within the box's columns.  Their union is the difference up
   to segments of the box's edges (an edge on the rectangle's own edge is
   dropped with its zero-width piece) -- a set of measure zero, so
   integrals agree, and a region written this way is a subset of the
   difference.
   Assumes a0 < b0, a1 < b1, l0 < h0, l1 < h1. *)
let rect_minus_box (l0, h0, l1, h1) (a0, b0, a1, b1) =
  if Q.leq b0 l0 || Q.leq h0 a0 || Q.leq b1 l1 || Q.leq h1 a1 then [ (a0, b0, a1, b1) ]
  else
    let m0 = Q.max a0 l0 and m1 = Q.min b0 h0 in
    List.filter
      (fun (x0, y0, x1, y1) -> Q.lt x0 y0 && Q.lt x1 y1)
      [ (a0, l0, a1, b1); (h0, b0, a1, b1); (m0, m1, a1, l1); (m0, m1, h1, b1) ]

(* [learnt_zero_closure sys j cubes]: regions inside the union of the
   learnt zero-lemma [cubes] (each a box) of predicate [j] that are closed
   under one step, as unions of axis-aligned rectangles, best first; [] when
   none is found.  "Closed" means the one-step value of [j]'s body is 0 on
   the region S with every call of [j] read as 0 on S and every other
   predicate as 1 ([zero_counterexample] finds a point where it can be
   positive, on a root unfolded over roots with no lemma), confirmed by the
   exact [zero_check].  The learnt boxes are first covered by closed grid
   cells of width 1/32.  Two removal schemes follow, both IC3's dropping of
   the parts of the lemmas that do not pass to the next frame (Bradley,
   VMCAI 2011; Houdini's maximal inductive subset):
   - one box: S is the cells minus one open box R, and R grows to the
     bounding box of R and of all of S's counterexamples, each end found by
     bisection to within 1/256; when it closes, [[S]] is the answer;
   - otherwise cells: each counterexample point removes the cells holding
     it, until the rest is closed; the answer is that staircase.
   (Taking the bounding box of the removed cells out of the initial cells
   and closing again does not help: on the two-room controller the 1/32 box
   overshoots the closed region's corner, and each retry removes more cells
   above the box and a larger box, 13, 77, 161, 346 removals.)
   Contract: every region S answered passed [zero_check] with "0 on S"
   assumed of every call of [j] and every other call read as 1, so where
   the body maps functions bounded by 1 to functions bounded by 1 (values
   that are probabilities), 0 on S and 1 elsewhere is a prefixpoint and the
   least model of [j] is 0 on S.  Soundness does not rest on this: the
   caller admits a region only through its own exact check of the whole
   candidate; the grids and the order of removals only choose which region.
   Declines ([]) for predicates of arity other than 2, when no cube is a box
   (non-box cubes are skipped), for more than 40000 cells, more than 4096
   rounds (256 for the one box), or a failed check with no counterexample
   point. *)
let learnt_zero_closure (sys : system) j (cubes : F.t list) : F.t list =
  let m = sys.arity.(j) in
  if m <> 2 then []
  else
    let w = Q.of_ints 1 32 in
    let box_of cube =
      let atoms = match cube with F.And l -> l | f -> [ f ] in
      let lo = Array.make m None and hi = Array.make m None in
      let upd arr better k b st =
        match arr.(k) with
        | Some (b', st') when Q.equal b b' -> arr.(k) <- Some (b, st || st')
        | Some (b', _) when better b' b -> ()
        | _ -> arr.(k) <- Some (b, st)
      in
      let ok =
        List.for_all
          (function
            | F.True -> true
            | F.Atom (p, rel) -> (
                match (lin_form p, rel) with
                | Some (c0, [ (k, a) ]), (F.Ge | F.Gt | F.Le | F.Lt) when k < m && not (Q.equal a Q.zero) ->
                    let b = Q.div (Q.neg c0) a in
                    let strict = (match rel with F.Gt | F.Lt -> true | _ -> false) in
                    let ge = (match rel with F.Ge | F.Gt -> true | _ -> false) in
                    if Bool.equal (Q.gt a Q.zero) ge then upd lo (fun b' b -> Q.geq b' b) k b strict
                    else upd hi (fun b' b -> Q.leq b' b) k b strict;
                    true
                | _ -> false)
            | _ -> false)
          atoms
      in
      if ok && Array.for_all Option.is_some lo && Array.for_all Option.is_some hi then
        Some (Array.map Option.get lo, Array.map Option.get hi)
      else None
    in
    let boxes = List.filter_map box_of cubes in
    if boxes = [] then []
    else
      let fl q = Z.fdiv (Q.num (Q.div q w)) (Q.den (Q.div q w)) in
      let cl q = Z.cdiv (Q.num (Q.div q w)) (Q.den (Q.div q w)) in
      let g0 = Array.init m (fun k -> List.fold_left (fun acc (lo, _) -> Z.min acc (fl (fst lo.(k)))) (fl (fst (fst (List.hd boxes)).(k))) boxes) in
      let g1 = Array.init m (fun k -> List.fold_left (fun acc (_, hi) -> Z.max acc (cl (fst hi.(k)))) (cl (fst (snd (List.hd boxes)).(k))) boxes) in
      let n = Array.init m (fun k -> Z.to_int (Z.sub g1.(k) g0.(k))) in
      if n.(0) * n.(1) > 40000 || n.(0) <= 0 || n.(1) <= 0 then []
      else
        let edge k i = Q.mul w (Q.of_bigint (Z.add g0.(k) (Z.of_int i))) in
        let inside i0 i1 (lo, hi) =
          let fits k i =
            let a = edge k i and b = edge k (i + 1) in
            let lb, ls = lo.(k) and ub, us = hi.(k) in
            (if ls then Q.gt a lb else Q.geq a lb) && if us then Q.lt b ub else Q.leq b ub
          in
          fits 0 i0 && fits 1 i1
        in
        let alive = Array.init n.(0) (fun i0 -> Array.init n.(1) (fun i1 -> List.exists (inside i0 i1) boxes)) in
        let rects () =
          (* the columns' runs of live cells, equal runs of neighbouring
             columns merged into one rectangle *)
          let runs i0 =
            let acc = ref [] and start = ref (-1) in
            for i1 = 0 to n.(1) do
              let a = i1 < n.(1) && alive.(i0).(i1) in
              if a && !start < 0 then start := i1
              else if (not a) && !start >= 0 then (acc := (!start, i1) :: !acc; start := -1)
            done;
            List.rev !acc
          in
          let rects = ref [] and open_ = ref [] in
          for i0 = 0 to n.(0) do
            let rs = if i0 < n.(0) then runs i0 else [] in
            let still, closed = List.partition (fun (r, _) -> List.mem r rs) !open_ in
            List.iter (fun (r, c0) -> rects := (c0, i0, r) :: !rects) closed;
            open_ := still @ List.filter_map (fun r -> if List.mem_assoc r still then None else Some (r, i0)) rs
          done;
          List.rev !rects
        in
        let region () =
          F.or_
            (List.map
               (fun (c0, c1, (r0, r1)) ->
                 F.and_
                   [ le (qc (edge 0 c0)) (v 0); le (v 0) (qc (edge 0 c1));
                     le (qc (edge 1 r0)) (v 1); le (v 1) (qc (edge 1 r1)) ])
               (rects ()))
        in
        let init = Array.map Array.copy alive in
        let nd = (unfold sys (Array.map (fun a -> mk a Top) sys.arity)).(j) in
        (* one removed box, grown by counterexamples: the region S is the
           initial cells (as rectangles) minus one open box R.  While S has
           a counterexample (a point where the one-step value can be
           positive with 0 assumed on S), R grows to the bounding box of R
           and of the set of all counterexamples of S, each end of that
           bounding box found by bisection on a threshold (is there a
           counterexample with x_k >= c?  monotone in c), as IC3's
           generalisation of a counterexample moves one literal's bound
           (and as [split_zero] does), to within 1/256 and rounded outward
           to the 1/256 grid; stops when [zero_check] confirms closure.
           Every integral of the candidate then has a few axis-aligned
           pieces (a rectangle minus a box is at most four rectangles),
           where the cell-by-cell removal leaves a staircase.  The fine
           width bounds how far R overshoots the points that must go: the
           closed region of the two-room controller is B minus a corner box
           whose edge must lie within about 1/100 of 17.91, which a 1/32
           grid misses *)
        let one_box () =
          let wf = Q.of_ints 1 256 in
          let init_rects =
            let r = Array.map Array.copy alive in
            Array.iteri (fun i0 a -> Array.iteri (fun i1 _ -> alive.(i0).(i1) <- init.(i0).(i1)) a) alive;
            let rs = rects () in
            Array.iteri (fun i0 a -> Array.iteri (fun i1 _ -> alive.(i0).(i1) <- r.(i0).(i1)) a) alive;
            List.map (fun (c0, c1, (r0, r1)) -> (edge 0 c0, edge 0 c1, edge 1 r0, edge 1 r1)) rs
          in
          let to_f rs =
            F.or_
              (List.map
                 (fun (x0, y0, x1, y1) -> F.and_ [ le (qc x0) (v 0); le (v 0) (qc y0); le (qc x1) (v 1); le (v 1) (qc y1) ])
                 rs)
          in
          let cell x =
            let t = Q.div x wf in
            (Q.mul wf (Q.of_bigint (Z.pred (Z.cdiv (Q.num t) (Q.den t)))),
             Q.mul wf (Q.of_bigint (Z.succ (Z.fdiv (Q.num t) (Q.den t)))))
          in
          let rec go k r =
            let rs = match r with None -> init_rects | Some b -> List.concat_map (rect_minus_box b) init_rects in
            let s = to_f rs in
            if k > 256 || rs = [] then (
              trace (fun () -> if rs = [] then "query-lemma one box: nothing left" else "query-lemma one box: round bound");
              None)
            else
              match timed "ql_closure_cex" (fun () -> zero_counterexample nd ~pred:j ~region:s) with
              | None ->
                  if zero_check nd ~pred:j ~region:s ~self:true then Some (k, r, s)
                  else (
                    trace (fun () -> "query-lemma one box: no counterexample point, check failed");
                    None)
              | Some xs ->
                  trace (fun () ->
                      Printf.sprintf "query-lemma one box: round %d, counterexample (%s, %s)" k (Q.to_string xs.(0))
                        (Q.to_string xs.(1)));
                  (* the far end of the counterexamples along coordinate k
                     in one direction: a threshold t with no counterexample
                     beyond it (x_k >= t, or x_k <= t), from the point's own
                     coordinate (a counterexample) towards the cells' far
                     edge, 12 halvings *)
                  let beyond k up t =
                    let half = if up then le (qc t) (v k) else le (v k) (qc t) in
                    Option.is_some
                      (timed "ql_closure_cex" (fun () ->
                           zero_counterexample ~restrict:half nd ~pred:j ~region:s))
                  in
                  let far k up =
                    let edge_far = if up then edge k n.(k) else edge k 0 in
                    if beyond k up edge_far then edge_far
                    else
                      let rec bis good bad i =
                        if i = 0 then bad
                        else
                          let mid = Q.div (Q.add good bad) (Q.of_int 2) in
                          if beyond k up mid then bis mid bad (i - 1) else bis good mid (i - 1)
                      in
                      bis xs.(k) edge_far 12
                  in
                  let hi0 = snd (cell (far 0 true)) and lo0 = fst (cell (far 0 false)) in
                  let hi1 = snd (cell (far 1 true)) and lo1 = fst (cell (far 1 false)) in
                  let b =
                    match r with
                    | None -> (lo0, hi0, lo1, hi1)
                    | Some (l0, h0, l1, h1) -> (Q.min l0 lo0, Q.max h0 hi0, Q.min l1 lo1, Q.max h1 hi1)
                  in
                  go (k + 1) (Some b)
          in
          go 0 None
        in
        let rec loop k =
          let s = region () in
          if k > 4096 || (match s with F.False | F.Or [] -> true | _ -> false) then None
          else
            match timed "ql_closure_cex" (fun () -> zero_counterexample nd ~pred:j ~region:s) with
            | None -> if zero_check nd ~pred:j ~region:s ~self:true then Some (k, s) else None
            | Some xs ->
                let removed = ref 0 in
                for i0 = 0 to n.(0) - 1 do
                  for i1 = 0 to n.(1) - 1 do
                    if alive.(i0).(i1)
                       && Q.leq (edge 0 i0) xs.(0) && Q.leq xs.(0) (edge 0 (i0 + 1))
                       && Q.leq (edge 1 i1) xs.(1) && Q.leq xs.(1) (edge 1 (i1 + 1))
                    then (alive.(i0).(i1) <- false; incr removed)
                  done
                done;
                if !removed = 0 then None else loop (k + 1)
        in
        let report what k s =
          prerr_endline
            (Printf.sprintf "[stochastic-horn query-lemma] learnt zero closure of %s (%s): %d boxes, %dx%d cells, %d rounds: %s"
               sys.names.(j) what (List.length boxes) n.(0) n.(1) k (F.to_string s))
        in
        let boxed1 =
          match one_box () with
          | Some (k, r, s) ->
              trace (fun () ->
                  match r with
                  | None -> "query-lemma one box: nothing removed"
                  | Some (l0, h0, l1, h1) ->
                      Printf.sprintf "query-lemma one box: removed (%s, %s) x (%s, %s)" (Q.to_string l0)
                        (Q.to_string h0) (Q.to_string l1) (Q.to_string h1));
              report "one box grown by counterexamples" k s;
              Some s
          | None ->
              trace (fun () -> "query-lemma one box: not closed");
              None
        in
        match boxed1 with
        | Some s -> [ s ]
        | None ->
        match loop 0 with
        | Some (k, s) ->
            report "all cells" k s;
            [ s ]
        | None ->
            prerr_endline
              (Printf.sprintf "[stochastic-horn query-lemma] learnt zero closure of %s: none (%d boxes)" sys.names.(j)
                 (List.length boxes));
            []

(* [query_lemma_check sys ~init ~cap tried]: when the initial predicate's
   body is sup y. ite(c(y), P_j(y), 0) (the suprema binding exactly P_j's
   arguments, in order) and the cap is a constant q, the candidate
     f = 0 on Z,  q on c /\ not Z,  1 elsewhere
   for P_j, with Z first (once) P_j's polyhedral zero set at the greatest
   fixpoint ([zero_sets_poly]), afterwards the union of the zero lemmas
   learnt for P_j, is checked: the one-step operator applied to f exactly
   (P_j read as f, every other predicate as 1) must lie below f at every
   point, decided as the emptiness of the set where it exceeds f
   ([body_gt], which reads the leaves by [body_value]); where it declines, the
   procedure's refinement of a root over a previous frame holding f, with no
   previous-frame bound changed.  [Some (Proved _)] when it holds, [None]
   otherwise (also when Z was tried before, recorded in [tried]).

   Soundness.  The other predicates read as 1 lie above their least models,
   so F(f) <= f makes f a prefixpoint of P_j's operator with the others
   read above their least models, and by Park induction the least model of
   P_j is at most f.  The query sup y. ite(c(y), P_j(y), 0) is then at most
   sup over c of f, which is q (f is 0 or q on c), or 0.  A refinement that
   strengthened the previous frame is not accepted: that frame's requests
   below f are answered from bottoms, which bound the first iterate and not
   the least model.  Neither step uses that Z is a zero
   set or that c is the query's region: those only choose the candidate. *)
let query_lemma_check ?(carried = fun _ -> []) (sys : system) ~init ~cap (tried : (string, unit) Hashtbl.t) =
  let rec strip k = function BExists b -> strip (k + 1) b | b -> (k, b) in
  match strip 0 sys.bodies.(init) with
  | k, BIte (c, BCall (j, ts), BBot)
    when k = sys.arity.(j) && sys.arity.(init) = 0
         && Array.for_all Fun.id (Array.mapi (fun i t -> P.equal t (v i)) ts) -> (
      let q =
        match read ~upper:false ~nd:0 ~nv:1 cap with
        | [ (_, r) ] when P.is_const r.num && P.is_const r.den ->
            Some (Q.div (P.eval (fun _ -> Q.zero) r.num) (P.eval (fun _ -> Q.zero) r.den))
        | _ -> None
        | exception Unknown _ -> None
      in
      let learnt_candidates () =
        (* every zero lemma learnt so far for the queried predicate (no
           precomputed zero set); [with_boxes] and [carried] are unused *)
        let all =
          List.filter_map
            (fun (i, _, r) -> if i = j then Some r else None)
            !(Domain.DLS.get zero_lemmas_key)
        in
        let with_boxes = function
          | [] -> []
          | rs ->
              let z = F.or_ rs in
              (match if !(box_integrate ()) then inner_boxes ~nvars:sys.arity.(j) ~grid:100 z else None with
              | Some zb -> [ [ zb ] ]
              | None -> [])
              @ [ rs ]
        in
        ignore with_boxes;
        ignore carried;
        (* the learnt lemmas generalised to their closed part, once per
           distinct set of lemmas *)
        let key = "\000closure:" ^ String.concat "|" (List.map F.to_string all) in
        if all = [] || Hashtbl.mem tried key then []
        else (
          Hashtbl.replace tried key ();
          List.map (fun z -> [ z ]) (learnt_zero_closure sys j all))
      in
      let candidates =
        if !(query_lemma_learnt ()) then learnt_candidates ()
        else
         (* the greatest fixpoint of the polyhedral zero sets, which for an
            affine system with box draws is the maximal robust controlled
            invariant, tried once (its inner boxes when integrals are taken in
            closed form, else itself); only when there is none, the zero lemmas
            learnt so far, once per set.  Why only once: on a query that does not
            hold every candidate fails, and on the two-room files one failed
            check of the inner boxes took 113-184 s and a retry with the slanted
            set itself took the rest of a 300 s budget the search alone needed
            14-28 s of (1 run each) *)
      let zs =
        let fix =
          if Hashtbl.mem tried "\000fix" then None
          else (
            Hashtbl.replace tried "\000fix" ();
            match zero_sets_poly sys ~max_iter:30 with
            | Some zs -> (
                match zs.(j) with
                | F.False -> None
                | z ->
                    Hashtbl.replace tried "\000fixfound" ();
                    Some [ z ])
            | None -> None
            | exception Unknown _ -> None)
        in
        match fix with
        | Some z -> (
            (* the inner boxes first (axis-aligned integrals), then Z *)
            match if !(box_integrate ()) then inner_boxes ~nvars:sys.arity.(j) ~grid:100 (F.or_ z) else None with
            | Some zb -> [ zb ]
            | None -> z)
        | None when Hashtbl.mem tried "\000fixfound" -> []
        | None ->
            List.filter_map
              (fun (i, _, r) -> if i = j then Some r else None)
              !(Domain.DLS.get zero_lemmas_key)
      in
      [ zs ]
      in
      let check_one q zs =
          let z = F.or_ zs in
          let key = F.to_string z in
          if Hashtbl.mem tried key then None
          else (
            Hashtbl.replace tried key ();
            let pieces =
              [
                (j, z, P.zero);
                (j, F.and_ [ c; F.not_ z ], qc q);
                (j, F.and_ [ F.not_ c; F.not_ z ], P.one);
              ]
            in
            let base = Array.map (fun a -> mk a Bot) sys.arity in
            let prev = unfold sys base in
            let chi, capj = seed_formulas sys pieces j in
            prev.(j).ub <- [ chi ];
            prev.(j).ver <- prev.(j).ver + 1;
            let vers () = Array.map (fun (nd : node) -> nd.ver) prev in
            let v0 = vers () in
            let t0 = Sys.time () in
            (* "success", "failure", "unknown: ..." or "success, previous frame changed" *)
            let run f =
              let r = try (match f () with Success -> "success" | Failure _ -> "failure") with Unknown r -> "unknown: " ^ r in
              if vers () <> v0 then (
                (* what the refinement added to the previous frame: the
                   regions where f itself was not shown from one step *)
                Array.iteri
                  (fun i (nd : node) ->
                    if nd.ver <> v0.(i) then
                      List.iter
                        (fun chi' ->
                          if not (chi' == chi) then
                            let s' = F.to_string chi' in
                            prerr_endline
                              (Printf.sprintf "[stochastic-horn query-lemma] added to %s's previous frame (%d chars): %s"
                                 sys.names.(i) (String.length s')
                                 (if String.length s' <= 6000 then s' else String.sub s' 0 6000 ^ "...")))
                        nd.ub)
                  prev;
                r ^ ", previous frame changed")
              else r
            in
            (* the one-step operator applied to f exactly (every other
               predicate read as 1) and compared with f pointwise
               ([body_gt]); the refinement (whose requests below f
               at the previous frame are answered from bottoms, so a
               success that strengthened that frame is no proof) only when
               the exact computation declines *)
            let f_pw =
              [ (z, rconst Q.zero); (F.and_ [ c; F.not_ z ], rconst q); (F.and_ [ F.not_ c; F.not_ z ], rconst Q.one) ]
            in
            let r1 =
              match
                let gz = Array.mapi (fun i _ -> if i = j then f_pw else [ (F.True, rconst Q.one) ]) sys.arity in
                let m = sys.arity.(j) in
                (* F(f) <= f decided as the emptiness of {F(f) > f}
                   ([body_gt]), the same question [pw_leq] asks of the
                   partition [body_value] would build *)
                let gt = timed "ql_body_gt" (fun () -> body_gt gz m sys.bodies.(j) f_pw) in
                trace (fun () -> Printf.sprintf "query-lemma one step: %d pieces above f" (List.length gt));
                gt = []
              with
              | true -> "success (exact)"
              | false -> "failure (exact)"
              | exception Unknown why ->
                  "exact declined (" ^ why ^ "); refinement: " ^ run (fun () -> refine (unfold sys prev).(j) capj)
            in
            let step1 =
              String.equal r1 "success (exact)"
              || String.length r1 >= 7 && String.equal (String.sub r1 (String.length r1 - 7) 7) "success"
            in
            (* the query: sup over y of ite(c, P(y), 0) <= q holds when P <= f,
               since f <= q on c (f is 0 or q there) and q >= 0 *)
            let r2 = if step1 && Q.geq q Q.zero then "success (f <= q on the query region)" else "not shown" in
            let step2 = step1 && Q.geq q Q.zero in
            prerr_endline
              (Printf.sprintf
                 "[stochastic-horn query-lemma] %s: zero set of %d regions (%d chars), one step: %s; query: %s; %.2f s CPU%s"
                 sys.names.(j) (List.length zs) (String.length key) r1 r2
                 (Sys.time () -. t0)
                 (if String.length key <= 2000 then "; Z = " ^ key else ""));
            if step2 then (
              let u = Array.make (Array.length sys.arity) [] in
              u.(j) <- [ chi ];
              Some (Proved u))
            else None)
      in
      match q with
      | None -> None
      | Some q ->
          (* every candidate not tried before, in order, until one holds *)
          List.fold_left
            (fun acc zs -> match acc with Some _ -> acc | None -> if zs = [] then None else check_one q zs)
            None candidates)
  | _ -> None

(* [searcher sys ~init ~cap ~max_depth]: the search for whether the least
   model's value of predicate [init] lies below the lower reading of [cap]
   (a formula over [init]'s arguments and the value variable, its arity)
   everywhere, as a stepper: each call of the returned function unfolds one
   more depth and refines, returning [None] to go on or [Some answer].
   [Proved u]: [u] is an inductive upper bound (one bound per predicate)
   below the cap.  [Refuted w]: [w]'s upper reading is below the least model
   and violates the cap at some point.  [Gave_up]: the depth bound was
   reached, or a query could not be decided exactly (a true bound need not
   have an inductive bound the search finds).

   [gen], when given, is asked after every depth whose refinement succeeded
   and whose frames did not close; its answer is the search's: [Proved u]
   must be an inductive upper bound below [cap] (every predicate's
   least-model value lies below the upper reading of its formulas, and
   [init]'s below the cap) -- an inductive bound is inductive relative to
   every frame, so it closes the frame sequence; [Refuted w] must be a
   witness in this function's sense.  The sub-searches this function starts
   itself (the zero lemmas' seeds, the restricted system) ask no [gen]: it
   was made for the top query's system and cap. *)
let rec searcher ?(sub = false) ?given ?gen (sys : system) ~init ~cap ~max_depth =
  let base = Array.map (fun a -> mk a Bot) sys.arity in
  let frame_cache = (* global-ok: local to one call *) Hashtbl.create 64 in
  let state = (* global-ok: local to one call *) ref (1, [ base ]) in
  (* the zero sets, computed at the first unfolding when enabled; a set that
     is not a fixpoint within the round bound gives no lemma *)
  let zero_lemma =
    lazy
      (match Sys.getenv_opt "STOCHASTIC_HORN_ZERO" with
      | None -> None
      | Some k -> (
          let max_iter = Option.value (int_of_string_opt k) ~default:8 in
          try
            Option.map
              (Array.mapi (fun i z ->
                   match z with
                   | F.False -> []
                   | _ -> [ zero_bound ~m:sys.arity.(i) z ]))
              (zero_sets sys ~max_iter)
          with Unknown r ->
            trace (fun () -> "zero set declined: " ^ r);
            None))
  in
  (* Lemmas proved by a sub-search, when STOCHASTIC_HORN_LEMMA names a file in
     the format of STOCHASTIC_HORN_SEED (an experiment, off by default): for
     each predicate of the file, the query "the predicate is at most the given
     function" is searched like the main query; when it is proved, its
     inductive bound u (one bound per predicate, each above the least model,
     and one-step(u) <= u) is added to the bound of every new root of the main
     search.  Sound because u is an upper bound of the least model and is
     closed under the one-step operator: with F a valid frame,
     one-step(F /\ u) <= one-step(F) /\ one-step(u) <= F' /\ u, so the trace
     condition and the frame comparison keep their meaning.  Typically the
     given function is 0 on a set from which failure is impossible, the
     probability-0 states of probabilistic model checking.  A lemma that is
     refuted or not decided within the depth bound gives nothing. *)
  let proved_lemma =
    lazy
      (let pieces =
         if sub then None
         else
           match Sys.getenv_opt "STOCHASTIC_HORN_LEMMA" with
           | Some file -> Some (seed_pieces sys file)
           | None when !(zero_set_on ()) -> (
               (* the zero sets by polyhedra: 0 on Z_i, 1 elsewhere *)
               match zero_sets_poly sys ~max_iter:30 with
               | None -> None
               | Some zs ->
                   let ps =
                     List.concat
                       (List.mapi
                          (fun i z ->
                            match z with
                            | F.False -> []
                            | _ -> [ (i, z, P.zero); (i, F.not_ z, P.one) ])
                          (Array.to_list zs))
                   in
                   match ps with [] -> None | _ -> Some ps)
           | None -> None
       in
       match pieces with
       | Some pieces when Sys.getenv_opt "STOCHASTIC_HORN_ZERO_DIRECT" <> None
                          && Sys.getenv_opt "STOCHASTIC_HORN_LEMMA" = None ->
          (* the computed set's bound taken as it is: sound by construction
             (the iteration stopped at a pre-fixpoint, see [zero_sets_poly]),
             the search's own proof of it skipped -- an experiment *)
          let acc = Array.make (Array.length sys.arity) [] in
          List.iter
            (fun (i, z, p) ->
              if P.is_zero p then acc.(i) <- zero_bound ~m:sys.arity.(i) z :: acc.(i))
            pieces;
          prerr_endline "[stochastic-horn lemma] zero set taken by construction";
          Some acc
       | Some pieces ->
          let acc = Array.make (Array.length sys.arity) [] in
          List.iter
            (fun i ->
              let _, q = seed_formulas sys pieces i in
              let st = searcher ~sub:true sys ~init:i ~cap:q ~max_depth in
              let t0 = Sys.time () in
              let rec go () = match st () with None -> go () | Some a -> a in
              (* a lemma's own proof is not the answer: what answered it is
                 not left for the certificate report *)
              let saved = !(last_answer ()) in
              let a = go () in
              last_answer () := saved;
              match a with
              | Proved u ->
                  prerr_endline
                    (Printf.sprintf
                       "[stochastic-horn lemma] %s proved in %.2f s CPU (%d formulas)"
                       sys.names.(i) (Sys.time () -. t0)
                       (Array.fold_left (fun n l -> n + List.length l) 0 u));
                  Array.iteri (fun j l -> acc.(j) <- l @ acc.(j)) u
              | Refuted _ ->
                  prerr_endline ("[stochastic-horn lemma] " ^ sys.names.(i) ^ " refuted")
              | Gave_up r ->
                  prerr_endline ("[stochastic-horn lemma] " ^ sys.names.(i) ^ " gave up: " ^ r))
            (List.sort_uniq Int.compare (List.map (fun (i, _, _) -> i) pieces));
          Some acc
       | None -> None)
  in
  (* [stochastic_horn_strategy] (off by default): with minima in the system and
     its zero sets computed, the query is first searched on the system with
     every minimum restricted to a branch ([restrict_minima]), the zero-set
     bound given to it; a proof there is a proof here.  A refutation there
     says nothing here (the choice may be poor), and the search goes on. *)
  let strategy_answer =
    lazy
      (if sub || not !(strategy_on ())
          || not (Array.exists has_min sys.bodies)
       then None
       else
         match zero_sets_poly sys ~max_iter:30 with
         | None -> None
         | Some zs -> (
             let gz =
               Array.map (fun z -> [ (z, rconst Q.zero); (F.not_ z, rconst Q.one) ]) zs
             in
             match
               Array.mapi
                 (fun i b ->
                   let m = sys.arity.(i) in
                   (* the template: the guards inside the minima's branches
                      (below the minimum, so not the conditions it sits under)
                      and x_i - x_j *)
                   let rec min_guards = function
                     | BAnd (a, c) -> body_polys m a @ body_polys m c
                     | BOr (a, c) | BIte (_, a, c) -> min_guards a @ min_guards c
                     | BExists a | BRnd (_, a) -> min_guards a
                     | BTop | BBot | BCall _ -> []
                   in
                   let template =
                     min_guards b
                     @ List.concat
                         (List.init m (fun u ->
                              List.init m (fun w -> if u < w then [ P.sub (v u) (v w) ] else [])
                              |> List.concat))
                   in
                   let zinfo =
                     match Array.map cube_atoms_of zs with
                     | zc -> Some (zc, zs.(i), m)
                     | exception Poly_give_up _ -> None
                   in
                   restrict_body ~template ?zinfo gz m b)
                 sys.bodies
             with
             | exception Unknown r ->
                 prerr_endline ("[stochastic-horn strategy] not built: " ^ r);
                 None
             | bodies ->
                 let sys' = { sys with bodies } in
                 let given =
                   Array.mapi
                     (fun i z -> match z with F.False -> [] | _ -> [ zero_bound ~m:sys.arity.(i) z ])
                     zs
                 in
                 let st = searcher ~sub:true ~given sys' ~init ~cap ~max_depth in
                 let t0 = Sys.time () in
                 let rec go () = match st () with None -> go () | Some a -> a in
                 (* a proof of the restricted system is the answer, and what
                    proved it stays recorded for the certificate report (its
                    bound is inductive here too: restricting a minimum to a
                    branch only raises the operator); anything else is not
                    the answer, and the earlier record is restored *)
                 let saved = !(last_answer ()) in
                 let a = go () in
                 (match a with Proved _ -> () | _ -> last_answer () := saved);
                 prerr_endline
                   (Printf.sprintf "[stochastic-horn strategy] restricted system: %s in %.2f s CPU"
                      (match a with Proved _ -> "proved" | Refuted _ -> "refuted" | Gave_up r -> "gave up: " ^ r)
                      (Sys.time () -. t0));
                 match a with Proved u -> Some (Proved u) | _ -> None))
  in
  let query_lemma_tried = Hashtbl.create 4 in
  let query_lemma_answer = (* global-ok: local to one search *) ref None in
  let step () =
    let depth, frames = !state in
    match Sys.getenv_opt "STOCHASTIC_HORN_SEED" with
    | Some file when depth = 1 -> seed_check sys ~init ~cap file
    | _ when depth = 1 && Option.is_some (Lazy.force strategy_answer) ->
        Lazy.force strategy_answer
    | _ when (not sub) && !(query_lemma ())
             && (prof_open_depth (-depth);
                 query_lemma_answer :=
                   query_lemma_check
                     ~carried:(fun j ->
                       Option.value ~default:[]
                         (Hashtbl.find_opt (Domain.DLS.get zero_regions_key) (List.hd frames).(j).id))
                     sys ~init ~cap query_lemma_tried;
                 prof_close_depth ();
                 Option.is_some !query_lemma_answer) ->
        !query_lemma_answer
    | _ ->
    if depth > max_depth then Some (Gave_up "depth bound reached")
    else
      let () = count_max "depth" depth in
      let roots = unfold sys (List.hd frames) in
      push_zero roots;
      (* a diagnostic, off by default: STOCHASTIC_HORN_SEED_FRAMES=<file> (the
         format of STOCHASTIC_HORN_SEED) adds the given function to the bound
         of every new root of its predicates without checking it, so a proof
         found this way is only as good as the given function being an upper
         bound of the least model -- to test whether a known piece (say, 0 on
         a set already proved safe) lets the search find the rest *)
      List.iter
        (fun l ->
          match Lazy.force l with
          | None -> ()
          | Some ls ->
              Array.iteri
                (fun i l ->
                  match l with
                  | [] -> ()
                  | _ ->
                      roots.(i).ub <- l @ roots.(i).ub;
                      roots.(i).ver <- roots.(i).ver + 1)
                ls)
        ((match given with Some g -> [ lazy (Some g) ] | None -> [])
        @ if sub then [] else [ zero_lemma; proved_lemma ]);
      (match Sys.getenv_opt "STOCHASTIC_HORN_SEED_FRAMES" with
      | None -> ()
      | Some file ->
          let pieces = seed_pieces sys file in
          List.iter
            (fun i ->
              let chi, _ = seed_formulas sys pieces i in
              roots.(i).ub <- chi :: roots.(i).ub;
              roots.(i).ver <- roots.(i).ver + 1)
            (List.sort_uniq Int.compare (List.map (fun (i, _, _) -> i) pieces)));
      let t0 = Sys.time () in
      let before = prof_snapshot () in
      prof_open_depth depth;
      let res =
        (* the query, for the query-anchored budget; restored afterwards so
           that a sub-search run inside another's refinement leaves the outer
           query in place *)
        let saved = !(query_anchor ()) in
        if !(budget_anchor ()) then
          query_anchor () :=
            Some (init, read ~upper:false ~nd:sys.arity.(init) ~nv:(sys.arity.(init) + 1) cap);
        Common.Timer.protect
          ~finally:(fun () -> query_anchor () := saved)
          (fun () -> refine roots.(init) cap)
      in
      prof_close_depth ();
      if profiling then
        prerr_endline
          (Printf.sprintf "[stochastic-horn profile] depth %d refine: %s" depth
             (String.concat ", " (prof_delta before)));
      trace (fun () ->
          Printf.sprintf "depth %d: refine %.2f s CPU, frame sizes [%s]" depth
            (Sys.time () -. t0)
            (String.concat "; "
               (List.map
                  (fun (fr : node array) ->
                    String.concat ","
                      (Array.to_list
                         (Array.map
                            (fun (nd : node) ->
                              string_of_int (List.length nd.ub))
                            fr)))
                  frames)));
      trace (fun () ->
          String.concat "\n"
            (Array.to_list
               (Array.map
                  (fun (nd : node) ->
                    "  root: "
                    ^ String.concat " /\\ " (List.map F.to_string nd.ub))
                  roots)));
      (* with STOCHASTIC_HORN_TRACE_READ also set, every root's bound read
         as a partition (value, then the piece's formula): a diagnostic that
         reads bounds the search itself may never read *)
      (* a diagnostic: STOCHASTIC_HORN_TRACE_CMP=<seed file> reports, for every
         frame root of a seeded predicate, which pieces (region, value) of the
         given function its bound already implies (bound <= value on the
         region, decided exactly from the bound's reading) *)
      (match Sys.getenv_opt "STOCHASTIC_HORN_TRACE_CMP" with
      | None -> ()
      | Some file ->
          let pieces = seed_pieces sys file in
          List.iteri
            (fun k (fr : node array) ->
              List.iteri
                (fun j (i, region, value) ->
                  let c = { num = value; den = P.one } in
                  let verdict =
                    match bound_pw fr.(i) with
                    | f ->
                        if
                          List.for_all
                            (fun (phi, r) ->
                              not
                                (satisfiable ~site:"cmp" ~nvars:sys.arity.(i)
                                   (F.and_ [ region; phi; rat_cmp r F.Gt c ])))
                            f
                        then "implied"
                        else "NOT implied"
                    | exception Unknown r -> "unreadable: " ^ r
                  in
                  prerr_endline
                    (Printf.sprintf "[stochastic-horn cmp] depth %d frame %d %s piece %d (value %s): %s"
                       depth (depth - k) sys.names.(i) j (P.to_string value) verdict))
                pieces)
            (roots :: frames));
      if tracing && Sys.getenv_opt "STOCHASTIC_HORN_TRACE_READ" <> None then
        List.iteri
          (fun k (fr : node array) ->
        Array.iteri
          (fun i (nd : node) ->
            match bound_pw nd with
            | f ->
                trace (fun () ->
                    Printf.sprintf "  reading of frame %d root %d (%d pieces):\n%s" (depth - k) i
                      (List.length f)
                      (String.concat "\n"
                         (List.map
                            (fun (phi, r) ->
                              Printf.sprintf "    [%s / %s] on %s"
                                (P.to_string r.num) (P.to_string r.den)
                                (F.to_string phi))
                            f)))
            | exception Unknown r -> trace (fun () -> "  reading refused: " ^ r))
          fr)
          (roots :: frames);
      if trace_frames then
        List.iteri
          (fun k (fr : node array) ->
            Array.iteri
              (fun i (nd : node) ->
                let s =
                  match bound_pw nd with
                  | pw when trace_points <> [] && nd.dom = 1 ->
                      (* the bound's value at each listed point *)
                      String.concat " "
                        (List.map
                           (fun q ->
                             let env _ = q in
                             match
                               List.find_opt (fun (phi, _) -> F.eval_q env phi) pw
                             with
                             | Some (_, r) ->
                                 let d = P.eval env r.den in
                                 if Q.equal d Q.zero then Q.to_string q ^ ":?"
                                 else
                                   Q.to_string q ^ ":"
                                   ^ Q.to_string (Q.div (P.eval env r.num) d)
                             | None -> Q.to_string q ^ ":-")
                           trace_points)
                  | pw ->
                      String.concat "\n      "
                        (List.map
                           (fun (phi, r) ->
                             Printf.sprintf "[%s] -> (%s)/(%s)" (F.to_string phi)
                               (P.to_string r.num) (P.to_string r.den))
                           pw)
                  | exception Unknown r -> "unreadable: " ^ r
                in
                prerr_endline
                  (Printf.sprintf "[stochastic-horn frame] depth %d frame %d pred %d (node %d):\n      %s"
                     depth k i nd.id s))
              fr)
          (roots :: frames);
      match res with
      | Failure w ->
          record_answer ~route:"witness" ~depth (Witness w);
          Some (Refuted w)
      | Success -> (
          let frames = roots :: frames in
          if !(zero_generalise ()) && not sub then zero_lemmas_in_frames sys frames;
          (* with [closure_uncalled], a predicate that no body calls (the
             query's own) is left out of the comparison and answered from the
             newer frame: with u its newer bound and the others' older
             bounds, one-step(u) <= u still holds -- the others by the
             comparison, the uncalled one because its newer bound lies above
             its one-step bound from the older frame (the trace condition)
             and no one-step bound reads it.  Why: such a predicate's bound
             rises from 0 at the first frames (its callee is still 0 there),
             so the full comparison closes one depth later than the frames of
             the predicates it calls; on the two-room system that depth was
             the costliest of the run. *)
          let called = Array.make (Array.length sys.arity) false in
          let rec mark = function
            | BTop | BBot -> ()
            | BOr (a, c) | BAnd (a, c) | BIte (_, a, c) -> mark a; mark c
            | BExists a | BRnd (_, a) -> mark a
            | BCall (j, _) -> called.(j) <- true
          in
          Array.iter mark sys.bodies;
          let skip i = !(closure_uncalled ()) && not called.(i) in
          (* [k]: the position of [upper] in the trace, 0 being the newest
             unfolding *)
          let rec adjacent k = function
            | upper :: (lower :: _ as rest) ->
                let ok =
                  Array.for_all
                    (fun i ->
                      let (a : node) = upper.(i) and (b : node) = lower.(i) in
                      skip i ||
                      (* bounds only decrease, but a cached [false] can turn
                         [true]; the answer is reused only while neither
                         bound has changed *)
                      let key = (a.id, a.ver, b.id, b.ver) in
                      match Hashtbl.find_opt frame_cache key with
                      | Some r -> r
                      | None ->
                          let r = leq_frame a.ub b.ub ~m:a.dom in
                          Hashtbl.replace frame_cache key r;
                          r)
                    (Array.init (Array.length upper) Fun.id)
                in
                if ok then (
                  let u = Array.mapi (fun i (b : node) -> if skip i then upper.(i) else b) lower in
                  record_answer ~route:"frame_closure" ~depth ~frame:(k + 1) (Frames u);
                  Some (Array.map (fun (b : node) -> b.ub) u))
                else adjacent (k + 1) rest
            | _ -> None
          in
          let before = prof_snapshot () in
          prof_open_depth depth;
          let adj = adjacent 0 frames in
          prof_close_depth ();
          if profiling then
            prerr_endline
              (Printf.sprintf "[stochastic-horn profile] depth %d frames: %s"
                 depth
                 (String.concat ", " (prof_delta before)));
          match adj with
          | Some u -> Some (Proved u)
          | None -> (
              match Option.bind gen (fun g -> g ()) with
              | Some a ->
                  trace (fun () ->
                      Printf.sprintf "depth %d: closed by a template lemma" depth);
                  Some a
              | None ->
                  state := (depth + 1, frames);
                  None))
  in
  fun () ->
    let depth = fst !state in
    let res =
      try step () with
      | Unknown r -> Some (Gave_up r)
      | Cad.Ran.Degenerate | Cad.Ran.Nullified ->
          Some (Gave_up "a lifting step could not decide")
    in
    (match res with
    | Some (Gave_up r) -> count ("stop_" ^ stop_class r)
    | Some (Proved _ | Refuted _) ->
        count "answered";
        count_max "answer_depth" depth
    | None -> ());
    res

(* ---------- the lower iteration (refutations only) ---------- *)

(* [sup_out ~dom f]: the partition x |-> sup_z f(x, z) of the domain
   0 .. dom-1, for [f] a partition of (x, z), z = variable [dom].  The graph
   of [f] is written over (x, tau, z) -- tau = variable [dom], z above it --
   and z is eliminated exactly ([exists_linear], else the covering of
   single-cell projections onto (x, tau)); the upper reading of
   exists z. tau = f(x, z) is sup ({0} u {f(x, z) : z}) = sup_z f(x, z),
   since every value of [f] lies in [0, 1].  [Unknown] where a reading
   refuses (an algebraic piece). *)
let sup_out ~dom (f : pw) : pw =
  timed "lower_sup" @@ fun () ->
  let g =
    rename
      (fun w -> if w = dom then dom + 1 else if w = dom + 1 then dom else w)
      (graph ~tau:(dom + 1) f)
  in
  match exists_linear ~var:(dom + 1) g with
  | Some ex -> read ~upper:true ~nd:dom ~nv:(dom + 1) ex
  | None ->
      timed "elim_none_lower_sup" ignore;
      (* a covering of the same set would be exact too, but on a two-step
         gap problem one over (x, tau, z) of 1.5 kB did not finish in 90 s,
         and a step that stops costs only this search *)
      raise (Unknown "a supremum the linear elimination declines")

(* [lower_step sys prev]: one step of the value iteration from below, on
   functions held as partitions: given, per predicate, a partition [prev.(j)]
   of its argument space whose values lie at or below predicate j's value in
   the least model, the partition of each predicate's body evaluated with
   predicate j read as [prev.(j)].  Every operation is computed exactly on
   the partitions -- 1 and 0 at the leaves, the pointwise maximum and minimum
   ([pw_max], [pw_min]), the case split of a conditional, the composition with
   a call's arguments ([compose]), the expectation over a draw ([integrate])
   and the supremum over a bound variable ([sup_out]) -- and each is monotone
   in the functions it combines, so the result lies at or below the body's
   value in the least model, which is the predicate's value there (the least
   model is a fixed point).  Starting from 0 everywhere (below anything),
   the d-th step is the d-th Kleene iterate F^d(0) of the clauses, the value
   of the depth-d unfolding.  Raises [Unknown] where an exact operation
   refuses (an integrand not polynomial in the drawn variable, an algebraic
   piece).  [side] is the direction a bracketed integration bound errs in
   ([stochastic_horn_bracket]): [`Lower], the default, keeps the result at or
   below the exact step (what the iteration from below needs), [`Upper] at or
   above it (what a Park induction check needs). *)
(* STOCHASTIC_HORN_LOWER_PIECEWISE: the lower step integrates piecewise as
   before (a same-binary control for the choice in [lower_step]) *)
let lower_piecewise =
  (* global-ok: read once from the environment (a same-binary control) *)
  Sys.getenv_opt "STOCHASTIC_HORN_LOWER_PIECEWISE" <> None

let lower_step ?(side = `Lower) (sys : system) (prev : pw array) : pw array =
  let rec go dom = function
    | BTop -> [ (F.True, rconst Q.one) ]
    | BBot -> [ (F.True, rconst Q.zero) ]
    | BOr (a, b) -> pw_max ~nvars:dom (go dom a) (go dom b)
    | BAnd (a, b) -> pw_min ~nvars:dom (go dom a) (go dom b)
    | BIte (c, a, b) ->
        let pa = go dom a and pb = go dom b in
        pw_group
          (List.filter
             (fun (phi, _) -> satisfiable ~site:"lower_ite" ~nvars:dom phi)
             (List.map (fun (phi, r) -> (F.and_ [ c; phi ], r)) pa
             @ List.map (fun (phi, r) -> (F.and_ [ F.not_ c; phi ], r)) pb))
    | BCall (j, ts) ->
        List.filter
          (fun (phi, _) -> satisfiable ~site:"lower_call" ~nvars:dom phi)
          (compose prev.(j) ts)
    | BRnd (r, a) ->
        (* [integrate_whole], not the piecewise [integrate]: the same function,
           but the piecewise sum's pieces (one part's cell with the other
           parts' complements) are what the supremum's linear elimination
           ([sup_out]) and the conditional's emptiness tests then put in
           disjunctive normal form, and past 256 cubes the elimination
           declines and this step stops the iteration: with the piecewise
           sum a refutation the iteration finds at depth 5 in under 2 s
           (state_dependent_up_chance_boost_below_twenty_one_sixty_firsts)
           was not reached in 120 s (1 run a side) *)
        if dom + 1 >= restructure_min_vars ~which:"INT" () then
          (* the firing count: where the piecewise integration would apply *)
          timed "lower_whole_fired" ignore;
        if lower_piecewise then integrate ~side ~n:dom r (go (dom + 1) a)
        else integrate_whole ~side ~n:dom r (go (dom + 1) a)
    | BExists a -> sup_out ~dom (go (dom + 1) a)
  in
  Array.mapi
    (fun i b ->
      (* with [compose_calls], the draws before a call are integrated in the
         callee's coordinates ([body_value], as [shift_reading]); the same
         function as [go], whose integrals over (state, draws) are the cost
         that kept the min controller's iterates from being computed *)
      let f =
        if !(compose_calls ()) then
          try body_value prev sys.arity.(i) b with Unknown _ -> go sys.arity.(i) b
        else go sys.arity.(i) b
      in
      (* re-read through its graph: the same function, its pieces regrouped
         by one decomposition, so that formulas do not grow with the depth *)
      match f with
      | [ _ ] -> f
      | _ ->
          let nd = sys.arity.(i) in
          read ~upper:true ~nd ~nv:(nd + 1) (graph ~tau:nd f))
    sys.bodies

(* [lower_searcher ?step_cost sys ~init ~cap ~max_depth]: a stepper like [searcher]
   that only refutes: step d computes the d-th iterate from below
   ([lower_step]) and answers [Refuted w], w the graph of [init]'s iterate,
   when that iterate violates the cap somewhere -- w's upper reading is the
   iterate, at or below the least model, so this is a refutation in the
   sense of [searcher] -- and [None] otherwise; [Gave_up] when an exact
   operation refuses or the depth bound is passed.  It never proves: the
   iterates of a true bound approach the least model from below without
   reaching an inductive bound.  Why it exists: the refinement procedure
   reaches a refutation at the depth where the iterate first exceeds the
   cap, but pays at every depth for refining the whole trace against caps
   (a gambler's ruin whose iterate first exceeds the cap after about 19
   unfoldings reached depth 7 in 300 s), while one step here is a fixed
   amount of work per predicate when the iterates keep few pieces.

   [step ~deadline]: one step, abandoned with [Lower_budget] once the
   processor time passes [deadline] (checked at every satisfiability query
   and every cell construction, through [Cad.Stats]'s hook); an abandoned
   step leaves the state as it was, so the same step can be tried again
   with a larger budget.  Why: a step's partitions can grow until one
   operation does not finish (a covering of 1.5 kB over three variables at
   the third step of a two-step gap problem), and without a bound that step
   held the whole run, the refinement searches included. *)
exception Lower_budget

(* With MuCyc's field [stochastic_horn_lower_candidates] on, every step of
   the lower iteration from the second on also tries to PROVE, by Park
   induction on a candidate built from the last two iterates:
   - the candidate f: per predicate, the common refinement of the last two
     iterates' partitions; where they agree (a stable piece) f is the
     iterate, elsewhere f is 1, except on an unstable piece of the initial
     predicate that meets the cap's region, where f is the larger of the
     iterate and the least value the cap's lower reading takes on the piece
     (on a band revisited forever the iterates converge to the bound from
     below, and the threshold itself is the candidate value there);
   - repair: the exact one-step image F(f) ([lower_step], the clauses'
     operator itself) is compared with f, and where F(f) > f the candidate is
     raised to 1; at most [candidate_rounds] times;
   - the answer: when F(f) <= f everywhere and f of the initial predicate is
     below the cap, f is an inductive upper bound (Park: F(f) <= f implies
     lfp F <= f) and the search answers [Proved] with f's down-closed graphs
     ([candidate] returns f itself beside them, for the certificate report).
   Every check is exact; a candidate that fails costs only this search's
   step budget.  Why: on the multivariate benchmarks the refinement searches
   do not find the value function's pieces, while the iterates have them
   (with the exact function written into the frames each of four files is
   proved at depth 2 in under 2 s). *)
let lower_candidates_key = Domain.DLS.new_key (fun () -> ref false)
let lower_candidates () = Domain.DLS.get lower_candidates_key
let candidate_rounds = 6

let candidate (sys : system) ~init ~cap ~(prev : pw array) ~(cur : pw array) =
  let n0 = sys.arity.(init) in
  let cap_pw = read ~upper:false ~nd:n0 ~nv:(n0 + 1) cap in
  let cap_region =
    F.or_
      (List.filter_map
         (fun (phi, r) ->
           if rat_equal r (rconst Q.one) then None else Some phi)
         cap_pw)
  in
  let one = rconst Q.one in
  let f =
    Array.mapi
      (fun i c ->
        let nd = sys.arity.(i) in
        pw_group
          (List.concat_map
             (fun (phi, a) ->
               List.filter_map
                 (fun (psi, b) ->
                   let both = F.and_ [ phi; psi ] in
                   if not (satisfiable ~site:"cand" ~nvars:nd both) then None
                   else if rat_equal a b then Some (both, a)
                   else if
                     i = init
                     && satisfiable ~site:"cand" ~nvars:nd
                          (F.and_ [ both; cap_region ])
                   then (
                     (* the least constant value of the cap's reading on
                        the piece *)
                     let p =
                       List.fold_left
                         (fun acc (chi, r) ->
                           if
                             P.is_const r.num && P.is_const r.den
                             && satisfiable ~site:"cand" ~nvars:nd
                                  (F.and_ [ both; chi ])
                           then (
                             let c = Q.div (P.lc_rat r.num) (P.lc_rat r.den) in
                             match acc with
                             | Some q when Q.leq q c -> acc
                             | _ -> Some c)
                           else acc)
                         None cap_pw
                     in
                     match p with
                     | Some p
                       when not
                              (satisfiable ~site:"cand" ~nvars:nd
                                 (F.and_ [ both; rat_cmp a F.Gt (rconst p) ])) ->
                         Some (both, rconst p)
                     | _ -> Some (both, one))
                   else Some (both, one))
                 prev.(i))
             c))
      cur
  in
  let rec repair k f =
    (* the one-step image at or ABOVE F(f) (exact unless an integration
       bound is bracketed, which then errs upwards): F(f) <= g <= f is what
       Park induction needs *)
    let g = lower_step ~side:`Upper sys f in
    let bad = ref false in
    let f' =
      Array.mapi
        (fun i fi ->
          let nd = sys.arity.(i) in
          pw_group
            (List.concat_map
               (fun (phi, a) ->
                 List.concat_map
                   (fun (psi, b) ->
                     let both = F.and_ [ phi; psi ] in
                     if not (satisfiable ~site:"cand" ~nvars:nd both) then []
                     else
                       let up = F.and_ [ both; rat_cmp b F.Gt a ] in
                       if satisfiable ~site:"cand" ~nvars:nd up then (
                         bad := true;
                         [ (up, one); (F.and_ [ both; rat_cmp b F.Le a ], a) ])
                       else [ (both, a) ])
                   g.(i))
               fi))
        f
    in
    if not !bad then Some f
    else if k >= candidate_rounds then None
    else repair (k + 1) f'
  in
  match repair 1 f with
  | None -> None
  | Some f ->
      if find_violation (graph ~tau:n0 f.(init)) ~na:(n0 + 1) cap ~n:n0 <> None
      then None
      else
        Some
          ( f,
            Array.mapi
             (fun i fi ->
               let m = sys.arity.(i) in
               let tau = v m in
               let chi =
                 F.and_
                   [
                     le zero tau;
                     le tau P.one;
                     F.or_
                       (List.map
                          (fun (phi, r) ->
                            F.and_ [ phi; rat_cmp { num = tau; den = P.one } F.Le r ])
                          fi);
                   ]
               in
               mark_down_closed chi ~n:m;
               [ chi ])
             f )

(* Whether an upper-bound query is first tried on the iterates of the one-step
   operator started at the zero-set bound (the MuCyc field
   [stochastic_horn_zero_step]: the number of steps, 0 = off). *)
let zero_step_key = Domain.DLS.new_key (fun () -> ref 0)
let zero_step () = Domain.DLS.get zero_step_key

(* [zero_step_candidate sys ~init ~cap ~steps]: an inductive upper bound read
   off the zero sets, or [None].
   Theory.  Let Z be the zero sets of [zero_sets_poly] (Z included in the set
   from which some branch of each minimum keeps every successor in Z, an
   inclusion that function checks exactly), and g_Z = 0 on Z, 1 elsewhere, so
   F(g_Z) <= g_Z for the monotone one-step operator F (on Z the keeping
   branch gives 0; elsewhere the value is at most 1).  Fix k and let F_k be
   the operator of the clauses with every minimum replaced by its k-th
   branch (the last one when it has fewer); a minimum is at most each branch,
   so F <= F_k pointwise.  Put f_0 = g_Z and f_{j+1} = min(f_j, G_k(f_j)) with
   G_k(f) >= F_k(f) the image computed by [lower_step ~side:`Upper].  Then
   F(f_{j+1}) <= F(f_j) <= f_j and F(f_{j+1}) <= F(f_j) <= F_k(f_j) <= G_k(f_j)
   (by induction from F(f_0) <= f_0), so every f_j is a pre-fixpoint of F and
   lfp F <= f_j (Park induction).  The answer is the first f_j whose initial
   predicate violates no point of the cap (an exact check).  No minimum is
   ever computed: the whole operator's image, the minimum of the branches'
   partitions, is what the searches pay for on a controller's choice, while
   one branch's image only integrates a 0/1 function over boxes.
   Why: with a controller's minimum (the two-room min controller) the value
   function is 0 on a robust controlled invariant, and one step away from it
   is the probability of missing the invariant under one fixed choice; the
   initial predicate's supremum needs one more step. *)
let zero_step_candidate (sys : system) ~init ~cap ~steps =
  match zero_sets_poly sys ~max_iter:30 with
  | None -> None
  | Some zs -> (
      let one = rconst Q.one in
      let n0 = sys.arity.(init) in
      let f0 =
        Array.map
          (fun z ->
            match z with
            | F.False -> [ (F.True, one) ]
            | _ -> [ (z, rconst Q.zero); (F.not_ z, one) ])
          zs
      in
      let rec leaves = function BAnd (a, c) -> leaves a @ leaves c | b -> [ b ] in
      let rec width = function
        | BAnd _ as b -> max (List.length (leaves b)) (List.fold_left (fun m l -> max m (width l)) 0 (leaves b))
        | BOr (a, c) | BIte (_, a, c) -> max (width a) (width c)
        | BExists a | BRnd (_, a) -> width a
        | BTop | BBot | BCall _ -> 0
      in
      let rec restrict k = function
        | BAnd _ as b ->
            let ls = leaves b in
            restrict k (List.nth ls (min k (List.length ls - 1)))
        | BOr (a, c) -> BOr (restrict k a, restrict k c)
        | BIte (g, a, c) -> BIte (g, restrict k a, restrict k c)
        | BExists a -> BExists (restrict k a)
        | BRnd (r, a) -> BRnd (r, restrict k a)
        | (BTop | BBot | BCall _) as b -> b
      in
      let nb = Array.fold_left (fun m b -> max m (width b)) 0 sys.bodies in
      let certificate f =
        Array.mapi
          (fun i fi ->
            let m = sys.arity.(i) in
            let tau = v m in
            let chi =
              F.and_
                [
                  le zero tau;
                  le tau P.one;
                  F.or_
                    (List.map
                       (fun (phi, r) ->
                         F.and_ [ phi; rat_cmp { num = tau; den = P.one } F.Le r ])
                       fi);
                ]
            in
            mark_down_closed chi ~n:m;
            [ chi ])
          f
      in
      let attempt k =
        let sys_k = { sys with bodies = Array.map (restrict k) sys.bodies } in
        let rec go j f =
          if j > steps then None
          else
            let g = lower_step ~side:`Upper sys_k f in
            let f' =
              Array.mapi (fun i fi -> pw_group (pw_min ~nvars:sys.arity.(i) fi g.(i))) f
            in
            let ok_cap =
              find_violation (graph ~tau:n0 f'.(init)) ~na:(n0 + 1) cap ~n:n0 = None
            in
            trace (fun () ->
                Printf.sprintf "zero step (branch %d) %d: pieces [%s], %s" k j
                  (String.concat ","
                     (Array.to_list (Array.map (fun p -> string_of_int (List.length p)) f')))
                  (if ok_cap then "below the cap" else "violates the cap"));
            if ok_cap then Some (j, f', certificate f') else go (j + 1) f'
        in
        try go 1 f0 with
        | Unknown r ->
            trace (fun () -> "zero step declined: " ^ r);
            None
        | Poly_give_up r ->
            trace (fun () -> "zero step declined: " ^ r);
            None
      in
      let rec over k =
        if k >= max nb 1 then None
        else match attempt k with Some a -> Some a | None -> over (k + 1)
      in
      over 0)

let lower_searcher ?(step_cost = ref 0.) (sys : system) ~init ~cap ~max_depth =
  let n = sys.arity.(init) in
  let state =
    (* global-ok: local to one call *)
    ref (1, Array.map (fun _ -> [ (F.True, rconst Q.zero) ]) sys.arity)
  in
  let step ~deadline =
    let depth, prev = !state in
    if depth > max_depth then Some (Gave_up "depth bound reached")
    else
      let () = count_max "depth" depth in
      let t0 = Sys.time () in
      prof_open_depth depth;
      Cad.Stats.set_check (fun () ->
          if Sys.time () > deadline then raise Lower_budget);
      let cur, violated, w =
        Fun.protect
          ~finally:(fun () ->
            Cad.Stats.set_check (fun () -> ());
            prof_close_depth ())
          (fun () ->
            match
              let cur = timed "lower_step" (fun () -> lower_step sys prev) in
              let w = graph ~tau:n cur.(init) in
              (cur, find_violation w ~na:(n + 1) cap ~n <> None, w)
            with
            | r ->
                step_cost := Float.max !step_cost (Sys.time () -. t0);
                r
            | exception Lower_budget ->
                (* the step itself (not a candidate) ran out of its budget:
                   it costs at least that budget *)
                step_cost := Float.max !step_cost (deadline -. t0);
                raise Lower_budget)
      in
      let proved =
        if violated || depth < 2 || not !(lower_candidates ()) then None
        else (
          Cad.Stats.set_check (fun () ->
              if Sys.time () > deadline then raise Lower_budget);
          Fun.protect
            ~finally:(fun () -> Cad.Stats.set_check (fun () -> ()))
            (fun () ->
              timed "lower_candidate" (fun () ->
                  try candidate sys ~init ~cap ~prev ~cur with
                  | Unknown r ->
                      trace (fun () -> "candidate declined: " ^ r);
                      None)))
      in
      trace (fun () ->
          Printf.sprintf "lower depth %d candidate: %s" depth
            (if Option.is_some proved then "inductive, below the cap"
             else "none"));
      trace (fun () ->
          Printf.sprintf "lower depth %d: %.2f s CPU, pieces [%s]%s" depth
            (Sys.time () -. t0)
            (String.concat ","
               (Array.to_list
                  (Array.map (fun f -> string_of_int (List.length f)) cur)))
            (if violated then ", violates the cap" else ""));
      if violated then (
        record_answer ~route:"witness" ~depth (Witness w);
        Some (Refuted w))
      else if Option.is_some proved then (
        let f, u = Option.get proved in
        record_answer ~route:"lower_candidate" ~depth (Partitions f);
        Some (Proved u))
      else (
        state := (depth + 1, cur);
        None)
  in
  fun ~deadline ->
    let depth = fst !state in
    let res =
      try step ~deadline with
      | Unknown r -> Some (Gave_up r)
      | Cad.Ran.Degenerate | Cad.Ran.Nullified ->
          Some (Gave_up "a lifting step could not decide")
    in
    (match res with
    | Some (Gave_up r) -> count ("stop_" ^ stop_class r)
    | Some (Proved _ | Refuted _) ->
        count "answered";
        count_max "answer_depth" depth
    | None -> ());
    res

(* the report's name of a search: its interpolant leaves, in order *)
let leaf_name = function
  | Strongest -> "strongest"
  | Weakest -> "weakest"
  | Yices -> "yices"
  | Strongest_dropped -> "strongest_dropped"
  | Cvc5 -> "cvc5"
  | Farkas -> "farkas"
  | Mathsat -> "mathsat"

let stats_name i leaves =
  let r = !(Domain.DLS.get stats_run_key) in
  Hashtbl.replace (Domain.DLS.get stats_names_key) (r, i)
    (String.concat "+" (List.map leaf_name leaves))

(* Whether the searches of a run are joined by [lower_searcher] (set from
   the MuCyc field [stochastic_horn_lower]). *)
let lower_iteration_key = Domain.DLS.new_key (fun () -> ref true)
let lower_iteration () = Domain.DLS.get lower_iteration_key

(* The lower iteration's share of the processor time of a run: it takes a
   step only while its own time is at most [lower_share] times the time the
   refinement searches have taken, so they keep at least 1 / (1 +
   [lower_share]) of the run's time, whatever the iteration costs per step
   (a step whose partitions grow is not bounded otherwise), and a step that
   is cheap -- a few pieces per predicate -- runs many depths ahead of them.
   Set from the MuCyc field [stochastic_horn_lower_share] (default 0.25). *)
let lower_share_key = Domain.DLS.new_key (fun () -> ref 0.25)
let lower_share () = !(Domain.DLS.get lower_share_key)

(* A step of the lower iteration is tried only when its budget fits in that
   share plus [lower_grace] seconds (so the first, usually cheap, steps run
   at once); its budget starts at [lower_grace] and doubles each time a step
   is abandoned for exceeding it.  So the iteration's processor time stays
   below [lower_share] times the refinement searches' plus [lower_grace]
   (up to the next check point of an abandoned step), and a step that needs
   t seconds is completed once the share has grown to about 2t. *)
let lower_grace = 1.0

(* With [lower_candidates] the iteration can prove, and a proof from the
   iterates of a finite-horizon or band-revisiting system comes after a few
   steps that each cost seconds (an exact one-step image per candidate), while
   one refinement depth can take minutes in a single covering; so the
   iteration's free allowance is larger. *)
let candidates_grace = 30.0

let candidates_grace_env =
  (* global-ok: read once; STOCHASTIC_HORN_CAND_GRACE=<seconds> overrides
     [candidates_grace] (a diagnostic) *)
  Option.bind (Sys.getenv_opt "STOCHASTIC_HORN_CAND_GRACE") float_of_string_opt

(* With MuCyc's field [stochastic_horn_candidates_allowance_scaled] on, the
   free allowance with [lower_candidates] is scaled with the measured cost of
   the iteration's own step instead of being [candidates_grace] at once:
   [lower_grace] plus [candidate_rounds] + 1 times the largest CPU time a step
   (the iterate and its violation check, without the candidate) has taken,
   or the budget a step was abandoned at, up to [candidates_grace].  Why: a
   candidate is the iterate plus at most [candidate_rounds] exact one-step
   images, so where steps cost seconds a proof needs an allowance of that
   order, while where they cost milliseconds and the candidate's repair is
   what costs (its images over the common refinement of two partitions grow
   far beyond the step's), the fixed 30 s went to a candidate that never
   closed -- 26.5 s in five abandoned attempts on a two-step gap file, whose
   answer from the weakest search came 27 s later -- and every proof from the
   iterates measured so far came at depth 2 in under 0.4 s.  A scheduling
   change only: the iteration's answers and the searches' are each sound. *)
let candidates_scaled_key = Domain.DLS.new_key (fun () -> ref false)
let candidates_scaled () = Domain.DLS.get candidates_scaled_key

let grace ~step_cost () =
  if !(lower_candidates ()) then
    let full = Option.value candidates_grace_env ~default:candidates_grace in
    if !(candidates_scaled ()) then
      Float.min full
        (lower_grace +. (float_of_int (candidate_rounds + 1) *. step_cost))
    else full
  else lower_grace

(* With MuCyc's field [stochastic_horn_portfolio_depth_turns] on, a turn of
   a sliced portfolio also ends where its search completes an unfolding depth
   (it then yields as at a [tick] whose slice has run out), so a turn is the
   shorter of a slice and a depth.  Why: with slices alone the first search
   holds the processor for a whole slice even when its depths take
   milliseconds, so a file the second search decides at its second depth
   waited for the first search's slice (0.07 s against 0.29 s, 1.3 s against
   2.5 s); with depth-long turns the searches alternate depth by depth while
   depths are cheap, as without slices, and the slice still bounds a long
   depth.  A scheduling change only.  It costs where the first search
   answers inside its first slice (it then yields to the others after each
   of its depths), which is where most sub-second answers come from once
   the reachable-point evaluation and the template lemmas are on. *)
let depth_turns_key = Domain.DLS.new_key (fun () -> ref false)
let depth_turns () = Domain.DLS.get depth_turns_key

(* [race ?slice ~searches sys ~init ~cap ~max_depth]: the searches of
   [searcher], one per leaf chain of [searches], and, with
   [lower_iteration], the lower iteration of [lower_searcher], stepped
   between the searches' turns while its processor time is within
   [lower_share] of the CPU time their turns have used (with the budgets
   described at [lower_grace]).  The first proof or refutation is the
   answer; each is sound on its own, so the schedule decides only which
   search answers first.  The run gives up when every search of [searches]
   has (with the first one's reason): without [lower_candidates] the lower
   iteration never proves, so it does not keep a run going that no other
   search can still decide, and its own giving up only removes it; with
   them it can prove, and runs on alone ([lower_alone]) once every search
   has given up.
   Assumes: [searches] is nonempty; no other race runs in this domain while
   this one does (it owns the domain's [itp_leaves], run-report search
   number, slice, CAD pause hook and CAD check hook for its duration).
   Preserves: the domain's slice and CAD pause hook (restored on every
   exit); the CAD check hook is the no-op outside a lower step.
   [gen], when given, is passed to every search of [searches] ([searcher]'s
   [gen]); the lower iteration does not ask it.
   An exception a search raises (a timeout included) ends the race.
   The schedule of the searches of [searches]:
   - [slice = None]: they alternate one whole unfolding depth per turn, in
     the order given, with no clock, so their alternation is deterministic up
     to the external solvers' own answers.  A depth that never finishes in
     one search starves the others.
   - [slice = Some t]: each search runs as an effect fiber and gives way at
     its next [tick] once its turn has used [t] seconds of process CPU time;
     a turn may span several depths or part of one.  The next turn goes to
     the live search that has used the least CPU time so far (the first in
     the given order among equals), so a turn that overran its slice -- a
     stretch of a search with no [tick] in it -- is paid back by the others'
     turns, and each live search gets an equal share of the CPU up to one
     overrun.  No search is starved, at the cost of determinism: which search
     answers first depends on the timing, so a file several searches decide
     may be decided by a different one from run to run.  A search still
     paused when another answers is dropped (its fiber is never resumed).
   The lower iteration is never a fiber: it steps between turns, when no
   turn's slice is open, so a [tick] inside it (at its satisfiability
   queries and the CAD pause points) never yields, and its deadline is
   checked through the CAD check hook, which the searches' turns leave as
   the no-op.  With either schedule its share is computed from the CPU time
   measured around the searches' turns, never from the wall clock. *)
let race ?gen ?slice ~searches (sys : system) ~init ~cap ~max_depth =
  (* global-ok: local to one call; the lower iteration's largest step cost *)
  let step_cost = ref 0. in
  let lower =
    (* global-ok: local to one call *)
    ref
      (if !(lower_iteration ()) then (
         let i = List.length searches + 1 in
         Hashtbl.replace
           (Domain.DLS.get stats_names_key)
           (!(Domain.DLS.get stats_run_key), i)
           "lower";
         Some (i, lower_searcher ~step_cost sys ~init ~cap ~max_depth))
       else None)
  in
  (* global-ok: local to one call *)
  let main_cpu = ref 0. and lower_cpu = ref 0. and budget = ref lower_grace in
  let rec run_lower () =
    match !lower with
    | Some (i, step)
      when !lower_cpu +. !budget
           <= (lower_share () *. !main_cpu) +. grace ~step_cost:!step_cost ()
      -> (
        Domain.DLS.get stats_search_key := i;
        let t0 = Sys.time () in
        let r =
          match step ~deadline:(t0 +. !budget) with
          | r -> Some r
          | exception Lower_budget -> None
        in
        lower_cpu := !lower_cpu +. (Sys.time () -. t0);
        match r with
        | None ->
            count "lower_over_budget";
            budget := 2. *. !budget;
            run_lower ()
        | Some None -> run_lower ()
        | Some (Some (Gave_up _)) ->
            lower := None;
            None
        | Some (Some a) -> Some a)
    | _ -> None
  in
  (* when every refinement search has given up and the iteration can prove
     ([lower_candidates]), it goes on alone, its step budget doubling as
     before *)
  let rec lower_alone () =
    match !lower with
    | Some (i, step) when !(lower_candidates ()) -> (
        Domain.DLS.get stats_search_key := i;
        let t0 = Sys.time () in
        match step ~deadline:(t0 +. !budget) with
        | None -> lower_alone ()
        | Some (Gave_up _) -> None
        | Some a -> Some a
        | exception Lower_budget ->
            count "lower_over_budget";
            budget := 2. *. !budget;
            lower_alone ())
    | _ -> None
  in
  match slice with
  | None ->
      let mains =
        List.mapi
          (fun i leaves ->
            stats_name (i + 1) leaves;
            (i + 1, leaves, searcher ?gen sys ~init ~cap ~max_depth))
          searches
      in
      let rec loop live gave_up =
        match live with
        | [] -> (
            match lower_alone () with
            | Some a -> a
            | None -> (
                match gave_up with r :: _ -> Gave_up r | [] -> Gave_up "no search"))
        | ((i, leaves, step) as s) :: rest -> (
            itp_leaves () := leaves;
            Domain.DLS.get stats_search_key := i;
            let t0 = Sys.time () in
            let r = step () in
            main_cpu := !main_cpu +. (Sys.time () -. t0);
            match r with
            | Some (Proved _ | Refuted _) as a -> Option.get a
            | Some (Gave_up r) -> loop rest (gave_up @ [ r ])
            | None -> (
                match run_lower () with
                | Some a -> a
                | None -> loop (rest @ [ s ]) gave_up))
      in
      loop mains []
  | Some slice ->
      let open Effect.Deep in
      (* a search between turns: not yet started, paused at a [tick], or
         finished with its answer *)
      let module M = struct
        type st =
          | Fresh of (unit -> answer option)
          | Paused of (unit, st) continuation
          | Done of answer
      end in
      let open M in
      let handler =
        {
          retc = (fun a -> Done a);
          exnc = raise;
          effc =
            (fun (type b) (e : b Effect.t) ->
              match e with
              | Yield -> Some (fun (k : (b, st) continuation) -> Paused k)
              | _ -> None);
        }
      in
      (* the whole search, every depth, in one fiber; with [depth_turns] a
         turn also ends where a depth ends *)
      let depth_turns = !(depth_turns ()) in
      let run_all step () =
        let rec go () =
          match step () with
          | Some a -> a
          | None ->
              if depth_turns then Effect.perform Yield;
              go ()
        in
        go ()
      in
      (* a live search: its number, its leaves, its state, and the CPU time
         its turns have used so far *)
      let mk i leaves =
        stats_name (i + 1) leaves;
        (i + 1, leaves, Fresh (searcher ?gen sys ~init ~cap ~max_depth), 0.)
      in
      (* the live search that has used the least CPU time so far, the first
         in the given order among equals, and the others in order *)
      let pick live =
        let best =
          List.fold_left
            (fun acc ((_, _, _, u) as x) ->
              match acc with
              | Some (_, _, _, u') when u' <= u -> acc
              | _ -> Some x)
            None live
        in
        match best with
        | None -> None
        | Some ((i, _, _, _) as x) ->
            Some (x, List.filter (fun (j, _, _, _) -> j <> i) live)
      in
      let slice_ref = Domain.DLS.get slice_key in
      let hook = Cad.Stats.pause_hook () in
      let saved_slice = !slice_ref and saved_hook = !hook in
      let rec loop live gave_up =
        match pick live with
        | None -> (
            match lower_alone () with
            | Some a -> a
            | None -> (
                match gave_up with r :: _ -> Gave_up r | [] -> Gave_up "no search"))
        | Some ((i, leaves, st, used), rest) -> (
            itp_leaves () := leaves;
            Domain.DLS.get stats_search_key := i;
            let turn_start = Sys.time () in
            slice_ref := Some (turn_start, slice);
            let st' =
              match st with
              | Fresh step -> match_with (run_all step) () handler
              | Paused k -> continue k ()
              | Done _ -> st
            in
            (* between turns no search runs, so no tick may yield -- the
               lower iteration's included *)
            slice_ref := None;
            let cpu = Sys.time () -. turn_start in
            main_cpu := !main_cpu +. cpu;
            if slice_trace then
              prerr_endline
                (Printf.sprintf "[stochastic-horn slice] search=%d cpu=%.3f %s" i
                   cpu
                   (match st' with
                   | Done _ -> "done"
                   | Paused _ -> "paused"
                   | Fresh _ -> "fresh"));
            match st' with
            | Done (Gave_up r) -> loop rest (gave_up @ [ r ])
            | Done a -> a
            | Fresh _ | Paused _ -> (
                match run_lower () with
                | Some a -> a
                | None ->
                    (* [rest] keeps the given order, so the order breaks
                       ties *)
                    let live' =
                      List.sort
                        (fun (a, _, _, _) (b, _, _, _) -> Int.compare a b)
                        ((i, leaves, st', used +. cpu) :: rest)
                    in
                    loop live' gave_up))
      in
      Common.Timer.protect
        ~finally:(fun () ->
          slice_ref := saved_slice;
          hook := saved_hook)
        (fun () ->
          hook := tick;
          loop (List.mapi mk searches) [])

(* [solve_cap sys ~init ~cap ~max_depth]: the search of [searcher] (with
   the configured leaves, joined by the lower iteration as in [race]) against an
   arbitrary cap [cap] over predicate [init]'s arguments and the value
   variable (its arity), read by its lower boundary, run to its answer one
   unfolding depth per step: [Proved u] means the least model's value of
   [init] is below the cap's lower reading everywhere, [Refuted w] that [w]
   violates the cap at some point while lying below the least model. *)
let solve_cap ?gen (sys : system) ~init ~cap ~max_depth =
  race ?gen ~searches:[ !(itp_leaves ()) ] sys ~init ~cap ~max_depth

(* [point_cap sys ~init ~s0 ~p]: the cap asking whether predicate [init]'s
   value at [s0] is at most [p] *)
let point_cap (sys : system) ~init ~(s0 : Q.t array) ~(p : Q.t) =
  let n = sys.arity.(init) in
  F.and_ (le (qc p) (v n) :: List.init n (fun j -> cmp (v j) F.Eq (qc s0.(j))))

(* [solve sys ~init ~s0 ~p ~max_depth]: [solve_cap] at the point cap *)
let solve (sys : system) ~init ~s0 ~p ~max_depth =
  solve_cap sys ~init ~cap:(point_cap sys ~init ~s0 ~p) ~max_depth

(* ---------- the .qhes front end ---------- *)

module L = Ast.LogicOld

let refuse fmt = Common.Refusal.refuse fmt

let rational_of_ground t =
  if not (Core.Set.is_empty (L.Term.tvs_of t)) then None
  else
    match Ast.Evaluator.eval_term t with
    | Ast.Value.Real q -> Some q
    | Ast.Value.Int z -> Some (Q.of_bigint z)
    | _ -> None
    | exception exn when not (Common.Timer.is_async exn) -> None

let rec poly_of_term env t =
  match rational_of_ground t with
  | Some q -> P.const q
  | None -> (
      match t with
      | L.Term.Var (x, _, _) -> (
          match List.assoc_opt x env with
          | Some i -> P.var i
          | None -> refuse "free variable %s" (Ast.Ident.name_of_tvar x))
      | L.Term.FunApp ((L.T_real.RNeg | L.T_num.NNeg _), [ a ], _) ->
          P.neg (poly_of_term env a)
      | L.Term.FunApp ((L.T_real.RAdd | L.T_num.NAdd _), [ a; b ], _) ->
          P.add (poly_of_term env a) (poly_of_term env b)
      | L.Term.FunApp ((L.T_real.RSub | L.T_num.NSub _), [ a; b ], _) ->
          P.sub (poly_of_term env a) (poly_of_term env b)
      | L.Term.FunApp ((L.T_real.RMul | L.T_num.NMul _), [ a; b ], _) ->
          P.mul (poly_of_term env a) (poly_of_term env b)
      | L.Term.FunApp ((L.T_real.RDiv | L.T_num.NDiv _), [ a; b ], _) -> (
          match rational_of_ground b with
          | Some q when not (Q.equal q Q.zero) ->
              P.scale (Q.inv q) (poly_of_term env a)
          | _ ->
              refuse "division by a non-constant term in %s" (L.Term.str_of t))
      | _ -> refuse "a non-polynomial term %s" (L.Term.str_of t))

let rec formula_of env (phi : L.Formula.t) =
  match phi with
  | L.Formula.Atom (L.Atom.True _, _) -> F.True
  | L.Formula.Atom (L.Atom.False _, _) -> F.False
  | L.Formula.Atom (L.Atom.App (L.Predicate.Psym sym, [ a; b ], _), _) ->
      let rel =
        match sym with
        | L.T_bool.Eq -> F.Eq
        | L.T_bool.Neq -> F.Ne
        | L.T_real.RLeq | L.T_num.NLeq _ -> F.Le
        | L.T_real.RGeq | L.T_num.NGeq _ -> F.Ge
        | L.T_real.RLt | L.T_num.NLt _ -> F.Lt
        | L.T_real.RGt | L.T_num.NGt _ -> F.Gt
        | _ -> refuse "an unsupported atom %s" (L.Formula.str_of phi)
      in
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
  | _ -> refuse "an unsupported constraint %s" (L.Formula.str_of phi)

(* [weighted dom summands]: a convex combination sum_i w_i F_i (constant
   w_i >= 0, sum <= 1) as one draw u ~ U(0, 1), u the variable [dom], and
   threshold cases ite(u <= w_1, F_1, ite(u <= w_1 + w_2, F_2, ... bot)). *)
let weighted dom (summands : (Q.t * (int -> body)) list) =
  let total = List.fold_left (fun acc (w, _) -> Q.add acc w) Q.zero summands in
  if
    List.exists (fun (w, _) -> Q.sign w < 0) summands
    || Q.compare total Q.one > 0
  then refuse "a sum whose weights are not a sub-probability distribution";
  let u = v dom in
  let rec chain acc = function
    | [] -> BBot
    | (w, f) :: rest ->
        let acc = Q.add acc w in
        BIte (le u (qc acc), f (dom + 1), chain acc rest)
  in
  BRnd ({ lo = Q.zero; hi = Q.one; density = one }, chain Q.zero summands)

(* [value_scale preds]: the least B >= 1 such that dividing every value
   constant of the equations by B makes every sum a sub-probability
   combination: for a sum with value constants c_i and non-constant summands
   of weights w_j (sum w_j < 1), c / (1 - w) with c = sum c_i; a bare value
   constant c needs c.  Scaling is exact: max, min, ite, sup, expectation and
   a non-negative weighted sum are positively homogeneous, so the least model
   of the scaled system is the original one divided by B (the threshold is
   divided too).  [None] when some sum's non-constant weights already reach 1
   while it carries a positive constant (no B fits: an expected cost). *)
let value_scale (preds : QFL.Pred.t array) =
  let exception No_fit in
  let rec need t =
    match rational_of_ground t with
    | Some q -> if Q.sign q > 0 then q else Q.zero
    | None -> (
        match QFL.StochBinders.let_sup t with
        | Some (_, b) -> need b
        | None -> (
            match QFL.StochBinders.let_rnd t with
            | Some (_, _, _, _, b) -> need b
            | None -> (
                match QFL.Unif.let_unif t with
                | Some (_, b) -> need b
                | None -> structural t)))
  and structural t =
    match t with
    | L.Term.FunApp (L.T_bool.IfThenElse, [ _; a; b ], _) -> Q.max (need a) (need b)
    | L.Term.FunApp (L.FVar (Ast.Ident.Tvar ("max" | "min"), _, _), args, _) ->
        List.fold_left (fun acc a -> Q.max acc (need a)) Q.zero args
    | L.Term.FunApp
        ((L.T_real.RAdd | L.T_num.NAdd _ | L.T_real.RMul | L.T_num.NMul _), _, _)
      ->
        let parts = summands t in
        let c, w, inner =
          List.fold_left
            (fun (c, w, inner) (wt, sub) ->
              match sub with
              | None -> (Q.add c wt, w, inner)
              | Some b -> (c, Q.add w wt, Q.max inner (need b)))
            (Q.zero, Q.zero, Q.zero) parts
        in
        if Q.sign c = 0 then inner
        else if Q.compare w Q.one >= 0 then raise No_fit
        else Q.max inner (Q.div c (Q.sub Q.one w))
    | _ -> Q.zero
  and summands t =
    match t with
    | L.Term.FunApp ((L.T_real.RAdd | L.T_num.NAdd _), [ a; b ], _) ->
        summands a @ summands b
    | L.Term.FunApp ((L.T_real.RMul | L.T_num.NMul _), [ a; b ], _) -> (
        match (rational_of_ground a, rational_of_ground b) with
        | Some w, _ -> [ (w, Some b) ]
        | _, Some w -> [ (w, Some a) ]
        | _ -> [ (Q.one, Some t) ])
    | _ -> (
        match rational_of_ground t with
        | Some w -> [ (w, None) ]
        | None -> [ (Q.one, Some t) ])
  in
  match
    Array.fold_left (fun acc (pr : QFL.Pred.t) -> Q.max acc (need pr.body)) Q.one preds
  with
  | b -> Some b
  | exception No_fit -> None

(* The query, read: a cap over predicate [init]'s arguments and the value
   variable (scaled like the equations), and what is asked of the least model
   [mu] there: [Ub] mu <= bound ([strict]: <), [Lb] mu >= bound ([strict]:
   >).  [trivial] is an answer that follows from mu lying in [0, 1] alone. *)
type qkind = Ub | Lb

type query = {
  init : int;
  cap : F.t;
  kind : qkind;
  strict : bool;
  region : bool;
  trivial : QFL.Problem.solution option;
  point : (Q.t array * Q.t) option;  (* the point and the scaled threshold *)
}

(* [of_qfl ~off_domain qfl]: the system, whether some equation has an argument
   domain, and the query.  An argument domain D of an equation (its
   [requires] constraints) is read as ite(D, body, off_domain): with
   [off_domain = BTop] the least model is pointwise above the problem's
   (values off D are at most 1), so a bound it proves holds; with [BBot] it is
   pointwise below (values are at least 0), so a counterexample it finds holds.
   Annotations (template hints) are not read; they constrain nothing. *)
let of_qfl ?(off_domain = BTop) (qfl : QFL.Problem.t) =
  let preds = Array.of_list qfl.preds in
  let names = Array.map (fun (pr : QFL.Pred.t) -> pr.name) preds in
  let index x =
    let rec go i =
      if i >= Array.length names then None
      else if Ast.Ident.tvar_equal names.(i) x then Some i
      else go (i + 1)
    in
    go 0
  in
  let scale =
    match value_scale preds with
    | Some b -> Q.inv b
    | None -> refuse "a sum whose weights are not a sub-probability distribution"
  in
  (* [body env dom t]: the term [t] in the environment [env] (variable to
     index) over a domain of [dom] variables; value constants are scaled *)
  let rec body env dom t =
    match rational_of_ground t with
    | Some q ->
        let q = Q.mul scale q in
        if Q.equal q Q.one then BTop
        else if Q.equal q Q.zero then BBot
        else if Q.sign q > 0 && Q.compare q Q.one < 0 then
          weighted dom [ (q, fun _ -> BTop) ]
        else refuse "a constant %s outside [0, 1]" (Q.to_string q)
    | None -> (
        match QFL.StochBinders.let_sup t with
        | Some (z, b) -> BExists (body ((z, dom) :: env) (dom + 1) b)
        | None -> (
            match QFL.StochBinders.let_rnd t with
            | Some (z, lo, hi, density, b) -> (
                match (rational_of_ground lo, rational_of_ground hi) with
                | Some lo, Some hi when Q.compare lo hi < 0 ->
                    let env' = (z, dom) :: env in
                    BRnd
                      ( { lo; hi; density = poly_of_term env' density },
                        body env' (dom + 1) b )
                | _ -> refuse "a draw whose support is not a rational interval")
            | None -> (
                match QFL.Unif.let_unif t with
                | Some (r, b) ->
                    BRnd
                      ( { lo = Q.zero; hi = Q.one; density = one },
                        body ((r, dom) :: env) (dom + 1) b )
                | None -> structural env dom t)))
  and structural env dom t =
    match t with
    | L.Term.FunApp (L.T_bool.IfThenElse, [ c; a; b ], _) ->
        BIte
          ( formula_of env (L.Formula.of_bool_term c),
            body env dom a,
            body env dom b )
    | L.Term.FunApp (L.FVar (Ast.Ident.Tvar "max", _, _), a :: rest, _) ->
        List.fold_left
          (fun acc b -> BOr (acc, body env dom b))
          (body env dom a) rest
    | L.Term.FunApp (L.FVar (Ast.Ident.Tvar "min", _, _), a :: rest, _) ->
        List.fold_left
          (fun acc b -> BAnd (acc, body env dom b))
          (body env dom a) rest
    | L.Term.FunApp (L.FVar (f, _, _), args, _) when Option.is_some (index f) ->
        BCall
          ( Option.get (index f),
            Array.of_list (List.map (poly_of_term env) args) )
    | L.Term.Var (x, _, _)
      when Option.is_some (index x) && not (List.mem_assoc x env) ->
        BCall (Option.get (index x), [||])
    | L.Term.FunApp
        ((L.T_real.RAdd | L.T_num.NAdd _ | L.T_real.RMul | L.T_num.NMul _), _, _)
      ->
        weighted dom (summands env t)
    | _ ->
        refuse "a term outside the stochastic Horn fragment: %s"
          (L.Term.str_of t)
  and summands env t =
    match t with
    | L.Term.FunApp ((L.T_real.RAdd | L.T_num.NAdd _), [ a; b ], _) ->
        summands env a @ summands env b
    | L.Term.FunApp ((L.T_real.RMul | L.T_num.NMul _), [ a; b ], _) -> (
        match (rational_of_ground a, rational_of_ground b) with
        | Some w, _ -> [ (w, fun d -> body env d b) ]
        | _, Some w -> [ (w, fun d -> body env d a) ]
        | _ ->
            refuse "a product of two non-constant terms: %s" (L.Term.str_of t))
    | _ -> (
        match rational_of_ground t with
        | Some w -> [ (Q.mul scale w, fun _ -> BTop) ]
        | None -> [ (Q.one, fun d -> body env d t) ])
  in
  let has_domain = (* global-ok: local to one call *) ref false in
  let bodies =
    Array.map
      (fun (pr : QFL.Pred.t) ->
        (match pr.kind with
        | L.Predicate.Mu -> ()
        | _ ->
            refuse "%s is not a least fixpoint" (Ast.Ident.name_of_tvar pr.name));
        let env = List.mapi (fun i (x, _) -> (x, i)) pr.args in
        let b = body env (List.length pr.args) pr.body in
        match pr.arg_constrs with
        | [] -> b
        | cs ->
            has_domain := true;
            BIte (formula_of env (L.Formula.and_of cs), b, off_domain))
      preds
  in
  let sys =
    {
      names = Array.map Ast.Ident.name_of_tvar names;
      arity = Array.map (fun (pr : QFL.Pred.t) -> List.length pr.args) preds;
      bodies;
    }
  in
  let query =
    match qfl.query with
    | QFL.Problem.Check ({ params; left; kind; name; args; bound; strict; _ } as q)
      ->
        if QFL.Problem.has_eparams q then
          refuse
            "existential parameters (parameter synthesis) are not read by this \
             procedure";
        let init =
          match index name with
          | Some i -> i
          | None -> refuse "the query names no equation"
        in
        let n = sys.arity.(init) in
        if List.length args <> n then refuse "query arity mismatch";
        let kind = match kind with QFL.Problem.UB -> Ub | QFL.Problem.LB -> Lb in
        if params = [] && left = None then
          let s0 =
            Array.of_list
              (List.map
                 (fun a ->
                   match rational_of_ground a with
                   | Some q -> q
                   | None -> refuse "a query argument that is not a constant")
                 args)
          in
          let p =
            match rational_of_ground bound with
            | Some p -> Q.mul scale p
            | None -> refuse "a query bound that is not a constant"
          in
          (* mu lies in [0, 1] after scaling, which settles a bound outside
             it or at an end that decides it *)
          let trivial =
            let open QFL.Problem in
            match kind with
            | Ub ->
                if Q.sign p < 0 || (strict && Q.sign p = 0) then Some Invalid
                else if Q.compare p Q.one > 0 || ((not strict) && Q.equal p Q.one)
                then Some Valid
                else None
            | Lb ->
                if Q.compare p Q.one > 0 || (strict && Q.equal p Q.one) then
                  Some Invalid
                else if Q.sign p < 0 || ((not strict) && Q.sign p = 0) then
                  Some Valid
                else None
          in
          let cap =
            F.and_
              (le (qc p) (v n)
              :: List.init n (fun j -> cmp (v j) F.Eq (qc s0.(j))))
          in
          { init; cap; kind; strict; region = false; trivial; point = Some (s0, p) }
        else begin
          (* a region: forall params. left => mu(args) <= bound, with the
             arguments distinct parameters covering every parameter, so the
             cap is left(y) /\ tau >= bound(y) over the arguments y *)
          if kind = Lb then
            refuse "a lower bound over a region (only a point is read)";
          let pos =
            List.mapi
              (fun j a ->
                match a with
                | L.Term.Var (x, _, _) when List.exists (fun (y, _) -> Ast.Ident.tvar_equal x y) params -> (x, j)
                | _ -> refuse "a quantified query whose arguments are not its parameters")
              args
          in
          if
            List.length (List.sort_uniq compare (List.map (fun (x, _) -> Ast.Ident.name_of_tvar x) pos))
            <> List.length pos
            || List.length params <> List.length pos
          then refuse "a quantified query whose arguments are not its parameters";
          let left = match left with None -> F.True | Some l -> formula_of pos l in
          let b = P.scale scale (poly_of_term pos bound) in
          let cap = F.and_ [ left; le b (v n) ] in
          (* values are non-negative: a negative bound somewhere in the
             region refutes the query at once *)
          let trivial =
            match S.sat ~nvars:n (F.and_ [ left; (if strict then cmp b F.Le zero else lt b zero) ]) with
            | S.Sat _ -> Some QFL.Problem.Invalid
            | S.Unsat -> None
            | exception S.Unknown _ -> None
          in
          { init; cap; kind; strict; region = true; trivial; point = None }
        end
    | _ -> refuse "only a bound check (P s0 <= p, P s0 >= p, or <= over a region) is read"
  in
  (sys, !has_domain, query)

(* [solve_qfl ~max_depth qfl]: the QFL problem's verdict by this procedure.

   The search answers one question, whether the least model mu is below the
   cap: [Proved] is upper evidence (mu <= bound on the cap's region), [Refuted]
   lower evidence (mu > bound at a point).  The verdict per query:
     mu <= p:  upper evidence -> valid;  lower evidence -> invalid.
     mu <  p:  lower evidence -> invalid; upper evidence says only mu <= p.
     mu >= p:  lower evidence -> valid;  upper evidence says only mu <= p
               (mu = p is possible, and a bound reached only in the limit of
               the unfolding is never shown by a finite witness).
     mu >  p:  lower evidence -> valid;  upper evidence -> invalid.
   Lower evidence is taken only where it is sound: on a problem relaxed from
   integer states only when [integer_closed] holds (otherwise a counterexample
   over the reals may lie between the integers), and on a problem with argument domains only from the system that
   reads the off-domain values as 0, which is below the problem's least
   model. *)
(* [integer_closed qfl]: whether a refutation of [qfl] relaxed to the reals
   is also a refutation of [qfl] over its integer states.  It holds when
   - the query asks about one ground point (no parameters), whose arguments in
     integer positions are integers, and
   - every argument of a function application in an integer position mentions
     only integer-sorted parameters of the function being defined -- never a
     variable bound by [rnd], [sup] or [unif], which range over the reals and
     may occur only in guards and in real positions.
   Then every state the relaxed equations reach from the query's point is an
   integer one (an integer-sorted term of the problem uses only operations
   that map integers to integers; the relaxation has already refused division,
   remainder and real-to-integer conversion), the relaxed operations agree
   with the integer ones there (a strict integer comparison rewritten
   [a + 1 <= b] included), and the value at a point depends only on the values
   at the points its body applies the functions to; so the relaxed least model
   and the integer one agree at the query's point, and a witness below the
   relaxed model there is below the integer model.  The argument is this
   solver's own (2026-11-08), not taken from a source.  Checked syntactically,
   on the problem before relaxation. *)
let integer_closed (qfl : QFL.Problem.t) =
  let arg_sorts =
    List.map (fun (pr : QFL.Pred.t) -> (pr.name, List.map snd pr.args)) qfl.preds
  in
  let is_int s = L.Term.is_int_sort s in
  let pred_ok (pr : QFL.Pred.t) =
    let int_params =
      List.filter_map (fun (x, s) -> if is_int s then Some x else None) pr.args
    in
    let ok = ref true in
    let check t =
      (match t with
      | L.Term.FunApp (L.FVar (f, _, _), args, _) -> (
          match List.assoc_opt f arg_sorts with
          | Some sorts when List.length sorts = List.length args ->
              List.iter2
                (fun a s ->
                  if is_int s then
                    if
                      not
                        (Core.Set.for_all (L.Term.tvs_of a) ~f:(fun x ->
                             List.exists (Ast.Ident.tvar_equal x) int_params))
                    then ok := false)
                args sorts
          | Some _ -> ok := false
          | None -> ())
      | _ -> ());
      t
    in
    ignore (L.Term.map_term true ~f:check pr.body);
    !ok
  in
  let query_ok =
    match qfl.query with
    | QFL.Problem.Check q -> (
        q.params = []
        &&
        match List.assoc_opt q.name arg_sorts with
        | Some sorts when List.length sorts = List.length q.args ->
            List.for_all2
              (fun a s ->
                (not (is_int s))
                ||
                match rational_of_ground a with
                | Some v -> Z.equal (Q.den v) Z.one
                | None -> false)
              q.args sorts
        | _ -> false)
    | _ -> false
  in
  query_ok && List.for_all pred_ok qfl.preds

(* [portfolio ?slice ~searches sys ~init ~cap ~max_depth]: one search over
   the same system per element of [searches], each taking into its bounds
   the interpolant of its own leaf chain (the leaves tried in order, as in
   [itp]), joined by the lower iteration when [lower_iteration] holds,
   scheduled as [race] says with [slice]; the first proof or refutation is
   the answer, and the run gives up only when every search of [searches]
   has.  Each search is the procedure of [searcher] with its own trace and
   every interpolant it takes meets [itp]'s contract (an external leaf's
   answer is checked exactly before use), so each answer is sound on its own
   and the schedule decides only which search answers first.  The default
   pair is the strongest and the weakest: the strongest interpolant keeps
   the bounds at the exact finite-horizon values (cheap, and it decides
   whatever stabilises at a finite depth), the weakest lowers a bound only
   to its cap (it reaches inductive bounds the finite-horizon values only
   approach, the equality cases among them); on the census of 2026-11-08
   each decided files the other did not.  A third search on MathSAT's
   proof-based interpolant (falling back to the strongest where MathSAT
   cannot answer) generalises across an unbounded argument of a point cap,
   which neither of the two does.  [gen] is passed to every search, as
   [race] says. *)
let portfolio ?gen ?slice ?(searches = [ [ Strongest ]; [ Weakest ] ]) (sys : system)
    ~init ~cap ~max_depth =
  race ?gen ?slice ~searches sys ~init ~cap ~max_depth

(* ---------- the run report ---------- *)

(* total degree of a polynomial (0 for a constant) *)
let rec tdeg = function
  | P.C _ -> 0
  | P.P (_, cs) ->
      let best = ref 0 in
      Array.iteri
        (fun i c -> if not (P.is_zero c) then best := max !best (i + tdeg c))
        cs;
      !best

(* formulas, atoms, distinct polynomials and their largest total degree *)
let formula_size (fs : F.t list) =
  let atoms = ref 0 in
  let rec go = function
    | F.True | F.False -> ()
    | F.Atom _ -> incr atoms
    | F.And l | F.Or l -> List.iter go l
    | F.Not f -> go f
  in
  List.iter go fs;
  let polys = List.sort_uniq P.compare (List.concat_map F.polys fs) in
  ( List.length fs,
    !atoms,
    List.length polys,
    List.fold_left (fun m p -> max m (tdeg p)) 0 polys )

(* per run: its label and, once it has answered, the answer's description *)
let stats_runs_key : (int, string * string) Hashtbl.t Domain.DLS.key =
  Domain.DLS.new_key (fun () -> Hashtbl.create 4)

(* whether a solve with a report not yet printed is in progress *)
let stats_active_key = Domain.DLS.new_key (fun () -> ref false)

let stats_kinds = [ "Top"; "Bot"; "Or"; "And"; "Ite"; "Exists"; "Rnd"; "Call" ]
let stats_classes = [ "closure"; "algebraic"; "depth"; "other" ]

let stats_lines ~cut =
  let t = Domain.DLS.get stats_key in
  let get r s k = Option.value (Hashtbl.find_opt t (r, s, k)) ~default:0 in
  let runs =
    List.sort compare
      (Hashtbl.fold (fun r v acc -> (r, v) :: acc) (Domain.DLS.get stats_runs_key) [])
  in
  let searches r =
    List.sort compare
      (Hashtbl.fold
         (fun (r', s) name acc -> if r' = r then (s, name) :: acc else acc)
         (Domain.DLS.get stats_names_key)
         [])
  in
  let per r s prefix names ~all =
    let items =
      List.filter_map
        (fun k ->
          let c = get r s (prefix ^ k) in
          if c = 0 && not all then None else Some (Printf.sprintf "%s:%d" k c))
        names
    in
    if items = [] then "-" else String.concat "," items
  in
  let pre = "[stochastic-horn stats] " in
  (* one line per external leaf of a search's chain (see [counted_leaf]):
     its calls, the calls it answered, the calls it passed on and to which
     leaf, and why, as calls = answered + fell_back *)
  let leaf_lines r s name =
    let chain = String.split_on_char '+' name in
    let rec lines = function
      | [] -> []
      | leaf :: rest when List.mem leaf external_leaf_names ->
          let fails =
            List.map (fun e -> (e, get r s ("leaf_fail_" ^ leaf ^ "_" ^ leaf_fail_name e))) leaf_fails
          in
          let fell = List.fold_left (fun acc (_, c) -> acc + c) 0 fails in
          (pre
          ^ Printf.sprintf "run=%d search=%d leaf=%s calls=%d answered=%d fell_back=%d %s to=%s"
              r s leaf
              (get r s ("leaf_call_" ^ leaf))
              (get r s ("leaf_answered_" ^ leaf))
              fell
              (String.concat " "
                 (List.map (fun (e, c) -> Printf.sprintf "%s=%d" (leaf_fail_name e) c) fails))
              (match rest with next :: _ -> next | [] -> "none"))
          :: lines rest
      | _ :: rest -> lines rest
    in
    lines chain
  in
  List.concat_map
    (fun (r, (label, result)) ->
      let ss = searches r in
      let answering = List.filter (fun (s, _) -> get r s "answered" > 0) ss in
      let who =
        match answering with
        | (s, name) :: _ ->
            Printf.sprintf "search=%d:%s depth=%d" s name (get r s "answer_depth")
        | [] -> "search=- depth=-"
      in
      (pre ^ Printf.sprintf "run=%d label=%s %s %s" r label result who)
      :: List.concat_map
           (fun (s, name) ->
             let status =
               if get r s "answered" > 0 then "answered"
               else
                 match
                   List.find_opt (fun c -> get r s ("stop_" ^ c) > 0) stats_classes
                 with
                 | Some c -> "gave_up:" ^ c
                 | None -> if cut then "cut" else "unfinished"
             in
             (pre
             ^ Printf.sprintf
                 "run=%d search=%d leaves=%s depth=%d status=%s calls=%s \
                  children=%s wit=%s witmax=%s witnodes=%s stops=%s \
                  tighten_unknown=%s compact_unknown=%s"
                 r s name (get r s "depth") status
                 (per r s "call_" stats_kinds ~all:false)
                 (per r s "child_" stats_kinds ~all:false)
                 (per r s "wit_" stats_kinds ~all:false)
                 (per r s "witmax_" stats_kinds ~all:false)
                 (per r s "witnodes_" stats_kinds ~all:false)
                 (per r s "stop_" stats_classes ~all:true)
                 (per r s "tighten_unknown_" stats_classes ~all:true)
                 (per r s "compact_unknown_" stats_classes ~all:true))
             :: leaf_lines r s name)
           ss)
    runs
  @ (if not !(budget_anchor ()) then []
     else
       (* the query-anchored budget's firing, summed over runs and searches *)
       let total k =
         Hashtbl.fold (fun (_, _, k') c acc -> if k' = k then acc + c else acc) t 0
       in
       [
         pre
         ^ Printf.sprintf "budget_anchor tried=%d used=%d blocked=%d failed=%d declined=%d"
             (total "budget_anchor_tried") (total "budget_anchor_used")
             (total "budget_anchor_blocked") (total "budget_anchor_failed")
             (total "budget_anchor_declined");
       ])
  @ (if not !(compose_calls ()) then []
     else
       (* with [compose_calls]: the budgets built over the child's own bound
          (each attempt that used it) and those that fell back to the composed
          reading, summed over runs and searches *)
       let total k =
         Hashtbl.fold (fun (_, _, k') c acc -> if k' = k then acc + c else acc) t 0
       in
       [
         pre
         ^ Printf.sprintf "budget_own used=%d declined=%d" (total "budget_own")
             (total "budget_own_declined");
       ])
  @
  let c = Cad.Stats.snapshot () in
  [
    pre
    ^ Printf.sprintf "cad decomps=%d decomp_cells=%d single_cells=%d%s"
        c.decomps c.decomp_cells c.single_cells
        (if cut then " cut" else "");
  ]

let stats_print ~cut =
  let active = Domain.DLS.get stats_active_key in
  if !active then (
    active := false;
    List.iter prerr_endline (stats_lines ~cut))

(* a run stopped by a termination signal runs no [at_exit], so with the
   phase-time account on the report is also printed from its hook, marked
   [cut]; installed once per process *)
let stats_hook_installed = (* global-ok: one hook per process *) Atomic.make false

let stats_reset () =
  Hashtbl.reset (Domain.DLS.get stats_key);
  Hashtbl.reset (Domain.DLS.get stats_names_key);
  Hashtbl.reset (Domain.DLS.get stats_runs_key);
  Domain.DLS.get stats_run_key := 0;
  Domain.DLS.get stats_search_key := 1;
  Domain.DLS.get stats_active_key := false;
  Cad.Stats.reset ()

let stats_begin_run label =
  let r = Domain.DLS.get stats_run_key in
  incr r;
  Domain.DLS.get stats_search_key := 1;
  Hashtbl.replace (Domain.DLS.get stats_runs_key) !r (label, "result=cut")

let stats_end_run a =
  let r = !(Domain.DLS.get stats_run_key) in
  let tbl = Domain.DLS.get stats_runs_key in
  let label = match Hashtbl.find_opt tbl r with Some (l, _) -> l | None -> "?" in
  let result =
    match a with
    | Proved u ->
        let nf, na, np, md = formula_size (List.concat (Array.to_list u)) in
        Printf.sprintf
          "result=proved bound_formulas=%d bound_atoms=%d bound_polys=%d \
           bound_maxdeg=%d"
          nf na np md
    | Refuted w ->
        let _, na, np, md = formula_size [ w ] in
        Printf.sprintf
          "result=refuted witness_atoms=%d witness_polys=%d witness_maxdeg=%d"
          na np md
    | Gave_up reason -> "result=gave_up stop=" ^ stop_class reason
  in
  Hashtbl.replace tbl r (label, result)

(* ---------- the certificate report ---------- *)

(* [certificate_lines_of sys ~init ~run src]: the certificate of a valid
   answer, as the lines [print_certificates] prints, each prefixed
   "[stochastic-horn certificate] ":
     route=<r> run=<label> search=<n:name> depth=<d> [frame=<k>]
     pred=<name> arity=<a> pieces=<p> args=x0:<arg>,...
                                               (one per predicate, then
       [<guard>] -> (<num>)/(<den>)<TAB>smt_guard=<g><TAB>smt_value=<v>
                                               one line per piece)
     unreadable_preds=<u>                      (only when u > 0)
     preds=<N> pieces=<P> max_pieces_per_pred=<M>
   The last line is the summary, always last and always in this form.
   Routes: [frame_closure] (a refinement search found two adjacent frames
   one below the other; frame k of the trace is the inductive bound, one
   bound per predicate), [lower_candidate] (the lower iteration's candidate
   passed Park induction; one bound per predicate), [witness] (the valid
   answer came from a refutation of a lower query: one function, the
   witness's upper reading over the initial predicate, which lies below the
   least model), and [trivial] (decided without a search; preds=0);
   [unrecorded] would mean a search answered without recording what
   answered, which no search does.
   A piece line carries the guard and the value twice: as the frame trace
   prints them, and, after the tabs, as SMT-LIB terms over the real
   constants x0, x1, ... ([CadSmtLib]: the predicate's arguments in order,
   named by [args=]; an integer-sorted argument is read as a real, as the
   procedure reads it), so the value is defined wherever the guard holds
   and a piece can be rechecked by an SMT solver on its own.
   A predicate's pieces are its bound read as a partition exactly as the
   frame trace reads it ([bound_pw]: the minimum, piece by piece, of the
   upper readings of its bound formulas, starting from 1), so a piece is
   one value expression with the disjunction of the guards where the bound
   takes it ([pw_group]); a predicate whose bound is still 1 everywhere has
   one piece.  A predicate whose reading refuses is printed
   [unreadable: <reason>] and counts in neither pieces nor max_pieces.
   The reading asks satisfiability questions of its own (answered from the
   per-node memo when the search already read that bound), so it is run
   only when asked, after the verdict is out. *)
let certificate_lines_of (sys : system) ~(args : string array array) ~init ~run
    (src : answered_by option) =
  let pre = "[stochastic-horn certificate] " in
  let route, preds =
    match src with
    | None ->
        ((if run = "-" then "route=trivial" else "route=unrecorded run=" ^ run), [])
    | Some a ->
        let head =
          Printf.sprintf "route=%s run=%s search=%s depth=%d%s" a.route run
            a.search a.depth
            (match a.frame with
            | Some k -> Printf.sprintf " frame=%d" k
            | None -> "")
        in
        let preds =
          match a.evidence with
          | Frames nodes ->
              Array.to_list
                (Array.mapi
                   (fun i (nd : node) -> (i, fun () -> bound_pw nd))
                   nodes)
          | Partitions f ->
              Array.to_list (Array.mapi (fun i fi -> (i, fun () -> fi)) f)
          | Witness w ->
              let n = sys.arity.(init) in
              [ (init, fun () -> read ~upper:true ~nd:n ~nv:(n + 1) w) ]
        in
        (head, preds)
  in
  let unreadable = ref 0 and total = ref 0 and most = ref 0 in
  let body =
    List.concat_map
      (fun (i, reading) ->
        let name = sys.names.(i) and arity = sys.arity.(i) in
        let arg_map =
          String.concat ","
            (List.init arity (fun j ->
                 CadSmtLib.var j ^ ":"
                 ^ if j < Array.length args.(i) then args.(i).(j) else "?"))
        in
        match reading () with
        | pw ->
            let p = List.length pw in
            total := !total + p;
            most := max !most p;
            Printf.sprintf "%spred=%s arity=%d pieces=%d args=%s" pre name arity p
              arg_map
            :: List.map
                 (fun (phi, r) ->
                   let value =
                     if P.equal r.den P.one then CadSmtLib.poly r.num
                     else
                       Printf.sprintf "(/ %s %s)" (CadSmtLib.poly r.num)
                         (CadSmtLib.poly r.den)
                   in
                   Printf.sprintf "%s  [%s] -> (%s)/(%s)\tsmt_guard=%s\tsmt_value=%s"
                     pre (F.to_string phi) (P.to_string r.num)
                     (P.to_string r.den) (CadSmtLib.formula phi) value)
                 pw
        | exception exn when not (Common.Timer.is_async exn) ->
            incr unreadable;
            let why =
              match exn with Unknown r -> r | e -> Printexc.to_string e
            in
            [
              Printf.sprintf "%spred=%s arity=%d args=%s unreadable: %s" pre name
                arity arg_map why;
            ])
      preds
  in
  ((pre ^ route) :: body)
  @ (if !unreadable > 0 then
       [ Printf.sprintf "%sunreadable_preds=%d" pre !unreadable ]
     else [])
  @ [
      Printf.sprintf "%spreds=%d pieces=%d max_pieces_per_pred=%d" pre
        (List.length preds) !total !most;
    ]

(* the certificates of the valid answers of this domain's [solve_qfl
   ~certificate:true] calls not yet printed, newest first, each read only
   when printed *)
let pending_certificates_key : (unit -> string list) list ref Domain.DLS.key =
  Domain.DLS.new_key (fun () -> ref [])

(* [certificate_lines ()]: the lines of every pending certificate, oldest
   first, and none pending afterwards.  Empty unless a [solve_qfl] with
   [~certificate:true] answered valid since the last call. *)
let certificate_lines () =
  let pending = Domain.DLS.get pending_certificates_key in
  let todo = List.rev !pending in
  pending := [];
  List.concat_map (fun f -> f ()) todo

(* [print_certificates ()]: [certificate_lines ()] on stderr.  The caller
   prints and flushes the verdicts on stdout first, so a run stopped while a
   bound is being read has already given its answer. *)
let print_certificates () = List.iter prerr_endline (certificate_lines ())

(* The census line of STOCHASTIC_HORN_HEAP_CENSUS (see [heap_census_on]):
   words reachable from each long-lived table (a structure shared by two
   tables is counted in both), the major heap's words and VmRSS. *)
let () =
  heap_census_hook :=
    fun () ->
      let rw x = Obj.reachable_words (Obj.repr x) in
      let tables =
        [
          ("sat_memo", rw (Domain.DLS.get sat_memo_key));
          ("down_closed", rw (Domain.DLS.get down_closed_key));
          ("weakest_memo", rw weakest_memo);
          ("bound_reading", rw (Domain.DLS.get bound_reading_key));
          ("read_memo", rw (Domain.DLS.get read_memo_key));
          ("cap_reading", rw (Domain.DLS.get cap_reading_key));
          ("integral_memo", rw (Domain.DLS.get integral_memo_key));
          ("bound_memo", rw (Domain.DLS.get bound_memo_key));
          ("onestep_memo", rw (Domain.DLS.get onestep_memo_key));
          ("zero_formulas", rw (Domain.DLS.get zero_formulas_key));
          ("zero_regions", rw (Domain.DLS.get zero_regions_key));
          ("zero_lemmas", rw (Domain.DLS.get zero_lemmas_key));
        ]
      in
      let rss =
        try
          let ic = open_in "/proc/self/status" in
          let rec go () =
            match input_line ic with
            | l when String.length l > 6 && String.sub l 0 6 = "VmRSS:" -> String.trim (String.sub l 6 (String.length l - 6))
            | _ -> go ()
            | exception End_of_file -> "?"
          in
          let r = go () in
          close_in ic;
          r
        with Sys_error _ -> "?"
      in
      let st = Gc.quick_stat () in
      prerr_endline
        (Printf.sprintf "[stochastic-horn heap] cpu=%.1f heap_words=%d top_heap_words=%d rss=%s %s"
           (Sys.time ()) st.Gc.heap_words st.Gc.top_heap_words rss
           (String.concat " " (List.map (fun (n, w) -> Printf.sprintf "%s=%d" n w) tables)))

(* [solve_qfl ~max_depth qfl]: the QFL problem's verdict by this procedure.
   With [~certificate:true], a valid answer leaves its certificate pending
   ([certificate_lines_of] says what it holds) for [print_certificates];
   the verdict and stdout are the same either way, and nothing is read
   until it is printed.
   With [~stats:true] a report of the search (the [stats_*] counters, the
   size of the answer's bound or witness, the CAD cells built) is printed on
   stderr at the answer, prefixed "[stochastic-horn stats] "; stdout and the
   questions the search asks are the same either way.  [template], when
   given, makes the closure the searches ask for a template lemma
   ([searcher]'s [gen]) from the system, the query's predicate, point,
   threshold and cap; it must answer only inductive bounds below the cap
   ([StochasticHornTemplate.generaliser] does). *)
(* [warn_absent_leaves chains]: one warning on stderr for each external leaf
   named in [chains] whose solver binary is not found (as [run_solver] looks
   for it: [./NAME], then the PATH), printed whether or not the report is on.
   Why: such a leaf passes every call to the next leaf of its chain, so a
   chain named after an external solver would otherwise run as the leaf after
   it with nothing on the output to say so.  It only looks the binaries up;
   no solver is run. *)
let warn_absent_leaves chains =
  let binaries = function
    | Cvc5 -> Some [ "cvc5" ]
    | Yices -> Some [ "yices-smt2" ]
    | Mathsat -> Some mathsat_names
    | Strongest | Weakest | Strongest_dropped | Farkas -> None
  in
  let warned = (* global-ok: local to one call *) ref [] in
  List.iter
    (fun chain ->
      let rec go = function
        | [] -> ()
        | leaf :: rest ->
            (match binaries leaf with
            | Some names
              when (not (List.mem leaf !warned))
                   && List.for_all
                        (fun b -> Option.is_none (ExternalSmt.ExtProcess.binary b))
                        names ->
                warned := leaf :: !warned;
                prerr_endline
                  (Printf.sprintf
                     "[stochastic-horn] warning: leaf %s is configured but no %s binary \
                      was found in the working directory or on the PATH; its calls fall back to %s"
                     (leaf_name leaf) (String.concat "/" names)
                     (match rest with
                     | next :: _ -> leaf_name next
                     | [] -> "no leaf (the search gives up)"))
            | _ -> ());
            go rest
      in
      go chain)
    chains

let solve_qfl ?(stats = false) ?(cell = Lazard) ?(itp = Strongest) ?portfolio_searches
    ?portfolio_slice
    ?(tighten = true) ?(linear = false) ?(weakest = By_elimination) ?(simplify = true) ?(lower = true)
    ?(constant_calls = true) ?(callee_structure = false) ?(water_level = false)
    ?(lower_share = 0.25) ?(strongest = Strongest_by_elimination) ?(cancel = false) ?(sat_attempt_work = 0) ?(nlsat_fixed_tactic = false) ?(sat_smt_work = 0) ?(budget_strict_late_on = false) ?(bracket = 0)
    ?(nonpoly = false) ?(nonpoly_parts = 1)
    ?(candidates = false) ?(exact_requests = false) ?(candidates_scaled = false) ?(depth_turns = false)
    ?(max_cells = 0) ?(partial_cells_on = false) ?(reading_coords_on = false) ?(reading_coords_pairs_on = false) ?(cover_coords_pairs_on = false) ?(cover_by_models_on = false) ?(cover_by_disjuncts_on = false) ?(cover_coords_forms_on = false) ?(cover_incremental_on = false) ?(reading_by_models_on = false) ?(reading_by_models_signs_on = false) ?(reading_by_models_min_polys_n = 0) ?(integrate_coords_pairs_on = false) ?(integrate_linear_cells_on = false) ?(coarsen_budget_n = 0) ?(coarsen_ladder_n = 0) ?(coarsen_box_grid_n = 0) ?(box_integrate_on = false) ?(query_lemma_on = false) ?(query_lemma_learnt_on = false) ?(cover_coords_pairs_skip_base_on = false) ?(certificate = false)
    ?(localise = false) ?(zero_set = false) ?(compose_calls_on = false) ?(strategy = false)
    ?(budget_strict_on = false) ?(budget_cap_on = false) ?(budget_uniform_on = false)
    ?(budget_anchor_on = false) ?(zero_step_k = 0)
    ?(zero_generalise_on = false) ?(zero_induct_on = false) ?(zero_closed_on = false) ?(strongest_uncovered_on = false) ?(closure_uncalled_on = false) ?(min_prefer_on = false) ?points ?template ~max_depth
    (qfl : QFL.Problem.t) =
  cell_impl () := cell;
  budget_anchor () := budget_anchor_on;

  Domain.DLS.get exact_requests_key := exact_requests;
  budget_uniform () := budget_uniform_on;
  zero_generalise () := zero_generalise_on;
  zero_induct () := zero_induct_on;
  strongest_uncovered () := strongest_uncovered_on;
  closure_uncalled () := closure_uncalled_on;
  min_prefer () := min_prefer_on;
  Hashtbl.reset (Domain.DLS.get min_pref_key);
  (Domain.DLS.get zero_lemmas_key) := [];
  Hashtbl.reset (Domain.DLS.get zero_memo_key);
  FormulaTbl.reset (Domain.DLS.get zero_formulas_key);
  Hashtbl.reset (Domain.DLS.get zero_regions_key);
  Hashtbl.reset (Domain.DLS.get zero_split_born_key);
  Hashtbl.reset (Domain.DLS.get zero_true_key);
  Hashtbl.reset (Domain.DLS.get zero_push_failed_key);
  zero_closed () := zero_closed_on;
  Hashtbl.reset (Domain.DLS.get strict_active_key);
  budget_strict () := budget_strict_on;
  budget_strict_late () := budget_strict_late_on;
  zero_horizon () := false;
  budget_cap () := budget_cap_on;
  strategy_on () := strategy;
  zero_step () := zero_step_k;
  compose_calls () := compose_calls_on;
  zero_set_on () := zero_set;
  localise_draws () := localise;
  lower_candidates () := candidates;
  Domain.DLS.get candidates_scaled_key := candidates_scaled;
  Domain.DLS.get depth_turns_key := depth_turns;
  reading_max_cells () := (if max_cells > 0 then Some max_cells else None);
  partial_cells () := partial_cells_on;
  reading_coords () := reading_coords_on;
  reading_coords_pairs () := reading_coords_pairs_on;
  cover_coords_pairs () := cover_coords_pairs_on;
  cover_by_models () := cover_by_models_on;
  cover_by_disjuncts () := cover_by_disjuncts_on;
  cover_coords_forms () := cover_coords_forms_on;
  cover_incremental () := cover_incremental_on;
  reading_by_models () := reading_by_models_on;
  reading_by_models_signs () := reading_by_models_signs_on;
  reading_by_models_min_polys () := (if reading_by_models_min_polys_n > 0 then reading_by_models_min_polys_n else max_int);
  integrate_coords_pairs () := integrate_coords_pairs_on;
  integrate_linear_cells_flag () := integrate_linear_cells_on;
  coarsen_budget () := coarsen_budget_n;
  coarsen_ladder () := coarsen_ladder_n;
  coarsen_box_grid () := coarsen_box_grid_n;
  box_integrate () := box_integrate_on;
  query_lemma () := query_lemma_on;
  query_lemma_learnt () := query_lemma_learnt_on;
  cover_coords_pairs_skip_base () := cover_coords_pairs_skip_base_on;
  cancel_density () := cancel;
  S.set_attempt_work (if sat_attempt_work > 0 then Some sat_attempt_work else None);
  S.set_fixed_tactic nlsat_fixed_tactic;
  S.set_smt_work (if sat_smt_work > 0 then Some sat_smt_work else None);
  nonpoly_bound () := nonpoly;
  nonpoly_split () := nonpoly_parts;
  IntegralMemo.reset (Domain.DLS.get integral_memo_key);
  bracket_width () :=
    if bracket > 0 then Some (Q.div Q.one (Q.of_bigint (Z.shift_left Z.one bracket)))
    else None;
  strongest_by () := strongest;
  weakest_by () := weakest;
  simplify_pieces () := simplify;
  lower_iteration () := lower;
  Domain.DLS.get lower_share_key := lower_share;
  tighten_calls () := constant_calls;
  tighten_struct_calls () := callee_structure;
  split_level_on () := water_level;
  (* node numbers are never reused, so this only frees what earlier solves
     memoised *)
  Hashtbl.reset (bound_memo ());
  linear_fastpath () := linear;
  tighten_fresh () := tighten;
  itp_leaves () :=
    (match itp with
    | Cvc5 | Yices | Farkas | Mathsat -> [ itp; Strongest ]
    | _ -> [ itp ]);
  (* The procedure reads every state as real.  A problem with integer-sorted
     states is first relaxed to the reals ([QFL.RelaxReals], through the
     binders [rnd], [sup] and [unif]; it refuses integer division, remainder
     and real-to-integer conversion).  A bound proved over the reals holds on
     the integer states, but a refutation over the reals may come from a real
     state no integer state reaches, so on a relaxed problem a refutation is
     answered [Unknown] unless [integer_closed] shows that the relaxed and the
     integer models agree at the query's point. *)
  let closed = integer_closed qfl in
  let qfl, relaxed =
    if not (QFL.RelaxReals.mentions_int qfl) then (qfl, false)
    else
      match qfl.query with
      | QFL.Problem.Check query -> (
          match QFL.RelaxReals.relax_to_reals ~through_binders:true qfl query with
          | Ok (qfl', _) -> (qfl', true)
          | Error reason ->
              refuse "integer states that cannot be relaxed to the reals: %s"
                reason)
      | _ -> refuse "only a bound check is read"
  in
  stats_reset ();
  warn_absent_leaves
    (!(itp_leaves ()) :: Option.value portfolio_searches ~default:[]);
  if stats then (
    Domain.DLS.get stats_active_key := true;
    if not (Atomic.exchange stats_hook_installed true) then
      Common.PhaseTime.at_report (fun () -> stats_print ~cut:true));
  let sys, has_domain, q = of_qfl ~off_domain:BTop qfl in
  (* what answered each run of this query, newest first, by label *)
  let answered_by = (* global-ok: local to one call *) ref [] in
  (* the run whose answer decided a valid verdict *)
  let valid_by = (* global-ok: local to one call *) ref None in
  let answer =
  match q.trivial with
  | Some answer -> answer
  | None -> (
      let note s = prerr_endline ("note: " ^ s) in
      (* every search of this query, the confirmations included, runs the
         same procedure: the portfolio of the given searches, or the
         configured leaf alone *)
      let run ?(cap = q.cap) ~label sys =
        stats_begin_run label;
        last_answer () := None;

        (* the template lemmas ([template], when configured) only at a point
           query: proofs on the reading with domains as 1, refutations on it
           and on the confirming reading with domains as 0 *)
        let gen =
          match (template, q.point) with
          | Some make, Some (s0, p)
            when (String.equal label "main" || String.equal label "off_domain_zero")
                 && not q.region ->
              (* on the reading with domains as 0 only refutations count *)
              Some (make sys ~init:q.init ~s0 ~p ~cap ~prove:(String.equal label "main"))
          | _ -> None
        in
        (* the zero-set iterates first ([zero_step_candidate]), on the main
           reading only; an answer there is checked inductive and below the
           cap, so it is a proof *)
        let by_zero_step =
          if (not (String.equal label "main")) || !(zero_step ()) <= 0 then None
          else
            match
              timed "zero_step" (fun () ->
                  zero_step_candidate sys ~init:q.init ~cap ~steps:!(zero_step ()))
            with
            | Some (k, f, u) ->
                record_answer ~route:"zero_step" ~depth:k (Partitions f);
                prerr_endline
                  (Printf.sprintf
                     "[stochastic-horn] zero step: inductive bound at step %d, below the cap" k);
                Some (Proved u)
            | None -> None
        in
        let a =
          match by_zero_step with
          | Some a -> a
          | None -> (
          match portfolio_searches with
          | Some searches ->
              portfolio ?gen ?slice:portfolio_slice ~searches sys ~init:q.init ~cap
                ~max_depth
          | None -> solve_cap ?gen sys ~init:q.init ~cap ~max_depth)
        in
        stats_end_run a;
        answered_by := (label, !(last_answer ())) :: !answered_by;
        a
      in
      (* [lower ~cap ~ok]: lower evidence against [cap], taken only where it
         is sound: never after relaxing integer states, and with argument
         domains only when the reading with 0 off the domains also refutes;
         [ok w] is what the witness must show besides violating the cap *)
      let lower ~cap ~ok first =
        if relaxed && not closed then (
          note
            "refuted over the reals after relaxing integer states, and a \
             relaxed state reachable from the query may not be an integer \
             one; a real counterexample says nothing about the integer problem";
          false)
        else if not (ok first) then false
        else if not has_domain then true
        else
          let sys_bot, _, _ = of_qfl ~off_domain:BBot qfl in
          match run ~cap ~label:"off_domain_zero" sys_bot with
          | Refuted w when ok w -> true
          | Refuted _ | Proved _ | Gave_up _ ->
              note
                "refuted only with argument domains read as 1 outside them; \
                 not confirmed with them read as 0";
              false
      in
      let any _ = true in
      (* [points]: the reachable-point evaluation (the caller passes
         [StochasticHornPoints.solve] when it is configured), asked first at a
         point query.  Its lower bound is lower evidence and is used under the
         same conditions as a refutation (no relaxed integer state unless
         [closed]; argument domains read as 0 off them, the [bot] reading);
         its upper bound is an inductive upper bound read with domains as 1
         off them, sound as a proof is.  Undecided: the search below runs. *)
      let from_points =
        match (points, q.point) with
        | Some solve_points, Some (s0, p) when not q.region -> (
            let sys_bot =
              if has_domain then
                let s, _, _ = of_qfl ~off_domain:BBot qfl in
                s
              else sys
            in
            let c = Q.compare in
            let at_least l =
              match (q.kind, q.strict) with
              | Ub, false | Lb, true -> c l p > 0
              | Ub, true | Lb, false -> c l p >= 0
            in
            let at_most u =
              match (q.kind, q.strict) with
              | Ub, false | Lb, true -> c u p <= 0
              | Ub, true | Lb, false -> c u p < 0
            in
            match
              solve_points ~top:sys ~bot:sys_bot ~init:q.init ~s0
                ~lower_ok:(not (relaxed && not closed)) ~at_least ~at_most ()
            with
            | `At_least _ -> Some (if q.kind = Ub then QFL.Problem.Invalid else QFL.Problem.Valid)
            | `At_most _ -> Some (if q.kind = Ub then QFL.Problem.Valid else QFL.Problem.Invalid)
            | `Undecided -> None)
        | _ -> None
      in
      let open QFL.Problem in
      match from_points with
      | Some answer -> answer
      | None ->
      match run ~label:"main" sys with
      | Proved _ -> (
          match (q.kind, q.strict, q.point) with
          | Ub, false, _ ->
              valid_by := Some "main";
              Valid
          | Lb, true, _ -> Invalid
          | Lb, false, Some (s0, p) -> (
              (* mu <= p is shown; mu >= p needs a witness reaching p.  A
                 refutation at a threshold just below p gives a witness w
                 below mu; if w's upper reading at s0 is at least p (decided
                 exactly), mu >= p.  A value reached only in the limit of the
                 unfolding stays unknown. *)
              let n = Array.length s0 in
              let at_point =
                List.init n (fun j -> cmp (v j) F.Eq (qc s0.(j)))
              in
              let p' = Q.mul p (Q.of_ints 1023 1024) in
              let cap' = F.and_ (le (qc p') (v n) :: at_point) in
              let reaches w =
                let f = F.and_ ((w :: le (qc p) (v n) :: at_point)) in
                let nvars =
                  1 + List.fold_left (fun m p -> max m (P.level p)) n (F.polys f)
                in
                match S.sat ~nvars f with
                | S.Sat _ -> true
                | S.Unsat -> false
                | exception S.Unknown _ -> false
              in
              match run ~cap:cap' ~label:"below_point" sys with
              | Refuted w when lower ~cap:cap' ~ok:reaches w ->
                  valid_by := Some "below_point";
                  Valid
              | _ ->
                  note
                    "the bound holds with <= and no finite witness reaches it, \
                     which does not decide this query";
                  Unknown)
          | Ub, true, _ | Lb, false, _ ->
              note "the bound holds with <= only, which does not decide this query";
              Unknown)
      | Refuted w -> (
          if not (lower ~cap:q.cap ~ok:any w) then Unknown
          else
            match q.kind with
            | Ub -> Invalid
            | Lb ->
                valid_by := Some "main";
                Valid)
      | Gave_up reason ->
          note ("stochastic Horn search gave up: " ^ reason);
          Unknown)
  in
  if stats then stats_print ~cut:false;
  (if certificate && (match answer with QFL.Problem.Valid -> true | _ -> false)
   then
     let run, src =
       match !valid_by with
       | None -> ("-", None) (* decided without a search ([q.trivial]) *)
       | Some label -> (
           match List.assoc_opt label !answered_by with
           | Some src -> (label, src)
           | None -> (label, None))
     in
     let init = q.init in
     let args =
       Array.of_list
         (List.map
            (fun (pr : QFL.Pred.t) ->
              Array.of_list
                (List.map (fun (x, _) -> Ast.Ident.name_of_tvar x) pr.args))
            qfl.preds)
     in
     let pending = Domain.DLS.get pending_certificates_key in
     pending :=
       (fun () -> certificate_lines_of sys ~args ~init ~run src) :: !pending);
  answer
