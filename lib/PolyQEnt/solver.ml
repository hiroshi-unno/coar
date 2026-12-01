(* Backend that hands a system of polynomial quantified entailments to the
   external PolyQEnt tool, or decides it by CoAR's own encoding ([Native]).
   Its unknowns must be constants of sort Real (template coefficients) or,
   for the native encoding only, Int (answered with integer values; the
   external tool, which reads every unknown as a real, is not asked such a
   problem); a problem with any other unknown, such as a predicate, is
   refused with an [Error] before anything is written.  The
   entailments are printed as SMT-LIB assertions to a file in a per-call
   scratch directory under the system temporary directory, and
   PolyQEnt is run on it as a separate process (under [timeout] when a
   budget is given) in a process group of its own, killed with everything
   in it when the call raises or this process ends, with the Z3 of
   [z3_path] first on its [PATH]; a [sat]
   answer's model is parsed back into real values.
   PolyQEnt's [unsat] and [unknown] both become the [Unknown] verdict, since
   neither shows that no real assignment exists, and so does a run the
   budget stopped; any other non-zero exit, or empty output, becomes an
   [Error]. *)
open Core
open Common
open Common.Ext
open Ast
open Ast.Logic

(* What a native call learned besides its answer.

   [cex_point]: a failed answer check.  A model the encoding returned, with
   its values substituted, was not proved valid: [constr] is the first
   constraint (the candidate substituted) whose validity check came back
   [Invalid], and [point] the values the negation's model gives that
   constraint's universals -- a point where the candidate violates it.
   [where] names the check: an encoding stage, ["int rounding"] (a real model
   rounded for an Int unknown) or ["candidate"] (a candidate file's values).
   Guarantee: [constr] is false at [point] according to the checking solver's
   model; nothing re-checks it.

   [evidence]: [refuted] is [solve_native_classified]'s flag (the last
   encoding was unsatisfiable at stage [full] while complete, so the problem
   has no solution over the reals; or, with [native_sample_refuter], finitely
   many instances of it had no common solution, so it has none over the
   declared sorts); [account] the completeness of the last
   encoding asked; [points] every [cex_point] of the call in the order found;
   [undecided] the failed checks that gave no point (the check's [unknown], or
   an exception it raised).  Answer-neutral: gathering it changes no check,
   no call and no answer. *)
type cex_point = {
  where : string;
  constr : LogicOld.Formula.t;
  point : LogicOld.model;
}

type evidence = {
  refuted : bool;
  account : string;
  points : cex_point list;
  undecided : int;
}

module type SolverType = sig
  val solve :
    ?timeout:int option ->
    ?print_sol:bool ->
    ?objective:LogicOld.Term.t ->
    PCSP.Problem.t ->
    PCSP.Problem.solution Or_error.t
  (** [objective]: a term over the problem's unknowns whose least value the
      native back end asks for wherever the encoded system is linear
      ([Native.linear_goal]); elsewhere, and on the other back ends, it is
      ignored and any model is returned, as without it.  Every answer is
      checked as without it. *)

  val solve_standalone :
    ?timeout:int option ->
    PCSP.Problem.t ->
    (PCSP.Problem.solution * string) Or_error.t
  (** [solve] for a caller that reads the answer itself (the standalone
      [-p pqe]): the native back end also answers [Unsat] where its encoding
      is complete (see [solve_native_classified]); the string is a one-line
      account of the completeness of the last encoding asked, for stderr *)

  val solve_with_evidence :
    ?timeout:int option ->
    ?print_sol:bool ->
    ?objective:LogicOld.Term.t ->
    PCSP.Problem.t ->
    (PCSP.Problem.solution * evidence option) Or_error.t
  (** [solve] that also returns what the call learned ([evidence]).
      Contract: the answer is exactly the one [solve] returns on the same
      problem, through the same calls; the evidence is [Some] only when the
      configured back end is [Native] and the problem is one it is asked
      (every unknown of sort Real or Int), [None] otherwise. *)
end

(* the number of queries copied so far by this process.  At the top level
   rather than in [Make]: a solver is made afresh for each problem a caller
   hands over, so a counter inside the functor restarted at 0 for every call
   and each call's copy overwrote the previous one, leaving only the last
   query of a run. *)
(* [fixed_multipliers_override]: when [Some p], the native back end asks the
   restriction of [native_fixed_multipliers] at position [p] whatever the
   configuration says.  Set only by a caller that races the same procedure
   under two positions in forked copies (MuVal's QFL solver), each copy
   setting its own value; [None] everywhere else.  Any position keeps every
   answer a checked one. *)
let fixed_multipliers_override : Config.fixed_multipliers option ref = ref None (* global-ok: per process; written only inside a forked copy (and restored after), read by every native call of that process *)

(* [race_shadow]: when set, this process is one of two forked copies that run
   the same procedure from the same state, one ([Leader]) with the
   configured position of the fixed-multiplier stage and one ([Shadow]) with
   [fixed_multipliers_override] at [Before_first].  The two compute the same
   thing until the first native call where the shadow's stage returns a
   checked model, so up to there the shadow takes each call's answer from
   the leader instead of computing it again, and a run where no call has a
   multiplier to fix costs the shadow no solver time beyond its own
   encodings.

   Protocol.  Native calls are numbered from 0 in each copy, in the order
   they reach the attempts (both copies make the same calls in the same
   order while their paths agree).  The leader writes call [k]'s outcome to
   [dir/k] (to a temporary name, then renamed, so a reader sees either
   nothing or the whole record), keyed by a digest of the problem, and
   [dir/END] when its procedure returns.  The shadow, at call [k], asks its
   own stage first; if the stage gives no checked model (no multiplier to
   fix, or no model of the restriction), the rest of the call is exactly
   what the leader computes, so it waits for [dir/k] and adopts the recorded
   outcome when the digest matches.  It stops following, and computes every
   later call itself, once its stage answers a call (its path may differ
   from there on), once a digest differs, or once the leader can no longer
   write [dir/k]: [dir/END] is there without it, or the leader process is
   gone.

   Why an adopted answer is as good as a computed one.  The recorded outcome
   is the leader's answer to the same problem (same digest) by the same
   procedure, and a model was checked by the leader against every
   constraint before it was recorded, so the shadow's path is one the
   procedure could have taken itself.  Waiting is not a budget: the shadow
   waits only for a call the leader is computing, and stops at once when the
   leader cannot finish it. *)
type race_role = Leader | Shadow of { leader_pid : int }

type race_shadow = {
  dir : string;
  role : race_role;
  mutable next : int;  (** the number of this copy's native calls so far *)
  mutable following : bool;
      (** shadow only: still adopting the leader's answers *)
}

let race_shadow : race_shadow option ref = ref None (* global-ok: per process; set only inside one of the two forked copies of a race, read by every native call of that process *)

(* what the leader records for one call: the problem's digest and the values
   of its checked model ([None]: no checked model).  Plain data, so it can
   be marshalled between processes (no extensible variant). *)
type shadow_record = { digest : string; values : (string * Q.t) list option }

let shadow_write (s : race_shadow) k (r : shadow_record) =
  let path = Filename.concat s.dir (Int.to_string k) in
  let tmp = path ^ ".tmp" in
  try
    Out_channel.write_all tmp
      ~data:(Stdlib.Marshal.to_string r [ Stdlib.Marshal.No_sharing ]);
    Core_unix.rename ~src:tmp ~dst:path
  with exn_ when not (Timer.is_async exn_) -> ()

let shadow_end (s : race_shadow) =
  try Out_channel.write_all (Filename.concat s.dir "END") ~data:""
  with exn_ when not (Timer.is_async exn_) -> ()

(* [shadow_read s ~leader_pid k digest]: [Some values] for the leader's
   outcome of call [k] when its digest is [digest]; [None] when the shadow
   must compute the call itself, and from then on ([s.following] is
   cleared) *)
let shadow_read (s : race_shadow) ~leader_pid k digest =
  let path = Filename.concat s.dir (Int.to_string k) in
  let fin = Filename.concat s.dir "END" in
  let alive () =
    match Signal_unix.send Signal.zero (`Pid (Pid.of_int leader_pid)) with
    | `Ok -> true
    | `No_such_process -> false
    | exception Core_unix.Unix_error _ -> false
  in
  let read () =
    match
      (Stdlib.Marshal.from_string (In_channel.read_all path) 0 : shadow_record)
    with
    | r when String.equal r.digest digest -> Some r.values
    | _ -> None
    | exception exn_ when not (Timer.is_async exn_) -> None
  in
  let rec wait () =
    if Stdlib.Sys.file_exists path then read ()
    else if Stdlib.Sys.file_exists fin || not (alive ()) then
      (* the record may have landed between the two tests *)
      if Stdlib.Sys.file_exists path then read () else None
    else (
      ignore (Core_unix.nanosleep 0.02 : float);
      wait ())
  in
  match wait () with
  | Some v ->
      ActCensus.note "pqe_native.fixmult.shadow_adopted";
      Some v
  | None ->
      s.following <- false;
      ActCensus.note "pqe_native.fixmult.shadow_diverged";
      None

let query_copies = Atomic.make 0 (* global-ok: a per-process counter that names copies apart; an atomic, so domains share it safely *)

(* The copied native calls of this process that have not yet printed their
   closing line ([query_copy_dir], an instrument): the copy's name, the
   call's start, and what the refuter has done so far.  Kept so that a call
   that does not return -- the run stopped by a termination signal while the
   call's encoding was still running, which is how a whole-file run at its
   time limit ends -- still prints one closing line, from the termination
   signal's print hooks ([PhaseTime.at_any_signal_print]).  Those hooks run
   only when the run's phase account is on (a run without it dies by the
   signal and prints nothing), and in a raced or forked copy only under
   COAR_COPY_REPORT, whose copies have a watcher of their own; a copy killed
   outright prints nothing.  A raced copy's line reaches the run's standard
   error behind the copy's name ("[negation] PQE native call ..."), as every
   line such a copy writes does.
   Contract: a call is in the list from its copy until its closing line, and
   the hook removes what it prints, so no call is closed twice by the hook;
   diagnostics only, nothing reads the list but the printers. *)
let open_native_calls : (string * float * string ref) list Atomic.t =
  Atomic.make [] (* global-ok: per process, like at_exit's list; an atomic, so domains share it safely *)

let rec update_open_native_calls f =
  let old = Atomic.get open_native_calls in
  if not (Atomic.compare_and_set open_native_calls old (f old)) then
    update_open_native_calls f

(* the closing line of a copied native call; its format is read by the
   measurement scripts: name, what the call ended with, its seconds, and the
   refuter's account *)
let print_native_call_end name what secs refuter_said =
  prerr_endline
    (sprintf "PQE native call %s: %s in %.2f s; refuter %s" name what secs
       refuter_said)

(* the termination signal's print hook, registered once per process at the
   first copied call: one closing line for every call still open *)
let open_native_calls_hook =
  lazy
    (PhaseTime.at_any_signal_print (fun () ->
         let now = Core_unix.gettimeofday () in
         let calls = Atomic.exchange open_native_calls [] in
         List.iter (List.rev calls) ~f:(fun (name, t0, refuter_said) ->
             print_native_call_end name "stopped by a termination signal"
               (now -. t0) !refuter_said)))

module Make (Config : Config.ConfigType) : SolverType = struct
  let config = Config.config

  module Debug =
    Debug.Make ((val Debug.Config.(if config.verbose then enable else disable)))

  (* PolyQEnt decides polynomial quantified entailments: its unknowns are
     real-valued template coefficients, declared as constants, and it has no
     notion of an unknown predicate (the translation below declares every
     unknown that some constraint mentions as a [Real] constant).  A problem with one -- any CHC or pCSP
     input given to this backend directly -- used to fail inside the
     translation below with a message about SMT printing or the clausal form,
     reported as a crash; it is a pairing this backend declines. *)
  let non_real_unknowns pqes =
    Map.Poly.fold
      (PCSP.Problem.senv_of @@ PCSP.Problem.remove_unused_params pqes)
      ~init:[]
      ~f:(fun ~key ~data acc ->
        if ExtTerm.is_real_sort data || ExtTerm.is_int_sort data then acc
        else key :: acc)

  (* the unknowns of sort Int a constraint mentions.  The native back end
     honours the sort (every value it answers for one is an integer); the
     external PolyQEnt reads every unknown as a real, so it is not asked a
     problem that has one. *)
  let int_unknowns pqes =
    Map.Poly.keys
    @@ Map.Poly.filter ~f:ExtTerm.is_int_sort
    @@ PCSP.Problem.senv_of
    @@ PCSP.Problem.remove_unused_params pqes

  (* [polyqent_names names] is the renaming under which the query is printed:
     it maps every name in [names] that PolyQEnt cannot read to a fresh one it
     can, and leaves out the others (they are printed as they are).

     PolyQEnt's SMT-LIB reader takes a variable only as a run of the
     characters [a-zA-Z0-9_]: it has no rule for a quoted symbol [|...|], nor
     for SMT-LIB's other simple-symbol characters ([~ ! @ $ % ^ & * - + = < > .
     ? /] and the [#] and ['] the tool's own fresh names carry, as in
     [#tvar6]).  A query naming such a variable is refused by PolyQEnt's
     parser and the problem loses its answer.  Quoting the name would be legal
     SMT-LIB and still unreadable to PolyQEnt, so the name is replaced instead.

     Guarantees: every name in the image matches [[a-zA-Z_][a-zA-Z0-9_]*], is
     a legal SMT-LIB simple symbol, is not a word PolyQEnt's grammar reserves
     ([and], [or], [Int], [Real]), is not in [names], and is the image of
     exactly one name, so the map is injective, its inverse reads PolyQEnt's
     model back, and applying it to a formula captures nothing.  A name that is
     already readable, and not reserved, is not in the map. *)
  let polyqent_names names =
    let readable name =
      (not (String.is_empty name))
      && (Char.is_alpha name.[0] || Char.equal name.[0] '_')
      && String.for_all name ~f:(fun c -> Char.is_alphanum c || Char.equal c '_')
      && not (List.mem [ "and"; "or"; "Int"; "Real" ] name ~equal:String.equal)
    in
    let taken =
      ref (Set.Poly.map names ~f:Ident.name_of_tvar)
    in
    Set.fold names ~init:Map.Poly.empty ~f:(fun renaming x ->
        let name = Ident.name_of_tvar x in
        if readable name then renaming
        else
          let stem =
            "pq_"
            ^ String.filter name ~f:(fun c ->
                  Char.is_alphanum c || Char.equal c '_')
          in
          let rec fresh i =
            let candidate = sprintf "%s_%d" stem i in
            if Set.mem !taken candidate then fresh (i + 1) else candidate
          in
          let name' = fresh 0 in
          taken := Set.add !taken name';
          Map.Poly.add_exn renaming ~key:x ~data:(Ident.Tvar name'))

  (* [and_or_tree phi]: [phi] is built from comparison atoms with [and] and
     [or] only, the formulas PolyQEnt's reader takes on either side of an
     implication (its [dnf] and [cnf] rules are both any [and]/[or] tree of
     comparisons; it has no [not], no [=>] below the top and no
     [distinct]). *)
  let rec and_or_tree = function
    | LogicOld.Formula.BinaryOp ((And | Or), phi1, phi2, _) ->
        and_or_tree phi1 && and_or_tree phi2
    | LogicOld.Formula.Atom
        (LogicOld.Atom.App (LogicOld.Predicate.Psym LogicOld.T_bool.Neq, _, _), _) ->
        false
    | LogicOld.Formula.Atom (LogicOld.Atom.App (LogicOld.Predicate.Psym _, _, _), _)
      ->
        true
    | _ -> false

  (* [to_and_or phi]: a formula equivalent to [phi] that is an [and]/[or]
     tree of atoms wherever [phi] is a Boolean combination of comparisons
     over ordered numbers.  [phi] is put in negation normal form, a negated
     comparison becomes the complementary one ([not (a >= b)] is [a < b],
     exact over the integers and the reals) and a disequality [a <> b]
     becomes [a < b or a > b].  A [phi] already in that shape is returned as
     it is, so a formula PolyQEnt could read before is printed as before.  A
     negated atom with no complement (a Boolean variable) is left negated,
     and PolyQEnt refuses it as it did. *)
  let to_and_or phi =
    let open LogicOld in
    let rec go = function
      | Formula.BinaryOp (And, phi1, phi2, info) ->
          Formula.mk_and ~info (go phi1) (go phi2)
      | Formula.BinaryOp (Or, phi1, phi2, info) ->
          Formula.mk_or ~info (go phi1) (go phi2)
      | Formula.UnaryOp (Not, Formula.Atom (atom, info), _) as phi -> (
          match Atom.negate atom with
          | Some atom -> go (Formula.mk_atom ~info atom)
          | None -> phi)
      | Formula.Atom (Atom.App (Predicate.Psym T_bool.Neq, [ t1; t2 ], _), _)
        ->
          Formula.mk_or (Formula.lt t1 t2) (Formula.gt t1 t2)
      | phi -> phi
    in
    if and_or_tree phi then phi else go (Formula.nnf_of phi)

  (* [horn_parts phi] is [(ants, concs)] with [phi] equivalent to
     [and ants => or concs], each element an [and]/[or] tree ([to_and_or]).
     The disjunction at the top of [phi] is split: a disjunct [not psi] or
     the antecedent [psi] of a disjunct [psi => chi] goes to [ants] (and
     [chi] is split in turn), any other disjunct to [concs].  Exact:
     [not psi \/ R] and [(psi => chi) \/ R] are [psi => R] and
     [psi => chi \/ R].

     Why: PolyQEnt's reader takes an assertion only as an [and]/[or] tree, as
     [(=> T T')] with both trees, or as [(forall (...) (=> T T'))], and the
     constraint generators of the QFL checkers emit implications inside a
     disjunction (an invariant's case split around an [if] eliminated into
     implications, [c => R >= ...]).  Printed as they came, PolyQEnt
     rejected the file and the problem lost its answer.  A hypothesis is
     kept on the left rather than turned into a negated comparison on the
     right, because PolyQEnt's positivity certificates (Farkas, Handelman,
     Putinar) use the left side as the hypotheses of the entailment. *)
  let horn_parts phi =
    let open LogicOld in
    let rec go (ants, concs) = function
      | Formula.BinaryOp (Or, phi1, phi2, _) -> go (go (ants, concs) phi1) phi2
      | Formula.BinaryOp (Imply, phi1, phi2, _) -> go (phi1 :: ants, concs) phi2
      | Formula.UnaryOp (Not, phi1, _) -> (phi1 :: ants, concs)
      | phi -> (ants, phi :: concs)
    in
    let ants, concs = go ([], []) phi in
    (List.rev_map ants ~f:to_and_or, List.rev_map concs ~f:to_and_or)

  (* [legacy_shape ~quantified phi]: the shape every assertion was printed in
     before [horn_parts]: the negated disjuncts of [phi] as the antecedent,
     the others as the conclusion, and a dummy antecedent [0 >= 0] for a
     quantified one with no hypothesis (PolyQEnt takes a universally
     quantified assertion only as an implication). *)
  let legacy_shape ~quantified phi =
    let open LogicOld in
    let phis1, phis2 =
      List.partition_map (Formula.disjuncts_list_of phi) ~f:(function
        | Formula.UnaryOp (Not, phi, _) -> First phi
        | phi -> Second phi)
    in
    if List.is_empty phis1 then
      let conc = Formula.or_of phis2 in
      if (not quantified) || Formula.is_imply conc then conc
      else Formula.mk_imply (Atom.elim_true (Formula.mk_true ())) conc
    else Formula.mk_imply (Formula.and_of phis1) (Formula.or_of phis2)

  (* [readable ~quantified phi]: [phi] is in a shape PolyQEnt's reader takes
     as the body of an assertion: [(=> T T')], or, unquantified, [T], with
     [T] and [T'] trees of the kind [and_or_tree] accepts *)
  let readable ~quantified = function
    | LogicOld.Formula.BinaryOp (Imply, l, r, _) -> and_or_tree l && and_or_tree r
    | phi -> (not quantified) && and_or_tree phi

  (* [assertion_body ~quantified phi]: the formula printed for the assertion
     of [phi] (universally closed when [quantified]).  The legacy shape when
     PolyQEnt can read it, so every query it read before is printed byte for
     byte as before; otherwise [horn_parts]'s, an equivalent formula in the
     readable shape whenever [phi] is a Boolean combination of comparisons.
     Guarantees: the result is equivalent to [phi] (for every valuation of
     its free variables). *)
  let assertion_body ~quantified phi =
    let legacy = legacy_shape ~quantified phi in
    if readable ~quantified legacy then legacy
    else
      let open LogicOld in
      let ants, concs = horn_parts phi in
      let conc = Atom.elim_false (Formula.or_of concs) in
      if List.is_empty ants then
        if quantified then
          Formula.mk_imply (Atom.elim_true (Formula.mk_true ())) conc
        else conc
      else Formula.mk_imply (Formula.and_of ants) conc

  (* [rational_constant t]: the rational value of [t] when [t] is closed and
     simplifies to a numeral, [None] otherwise *)
  let rational_constant t =
    let open LogicOld in
    if not (Set.is_empty (Term.fvs_of t)) then None
    else
      match Evaluator.simplify_term t with
      | Term.FunApp (T_real.Real q, [], _) -> Some q
      | Term.FunApp (T_int.Int n, [], _) -> Some (Q.of_bigint n)
      | _ -> None

  (* [divisions_by_constants phi]: [phi] with every real division by a
     non-zero rational constant [c] replaced by multiplication by the exact
     rational [1/c] -- [(/ t c)] becomes the product of [1/c] and [t], and
     a division of a constant by a constant becomes the one numeral it
     equals -- or [Error d]
     for the first division [d] (innermost first) whose divisor is not a
     non-zero rational constant.

     Why: PolyQEnt's reader takes [/] only between two numerals ([(/ 1 2)],
     its [fraction] rule), so a quotient whose operand is any other term --
     [(/ x (/ 1 2))], or [(/ t 2)] with [t] a product, which a bound such as
     [x / 0.5] or [y * (1 - p) / p] gives -- made it fail with a parse error
     and the problem lost its answer.  A numeral is printed as [(/ p q)] when
     it is not an integer, which is the shape the rule takes.

     Assumes nothing of [phi].  Guarantees: on [Ok phi'], [phi'] is equivalent
     to [phi] for every valuation (multiplication by [1/c] is division by
     [c] whenever [c <> 0]) and every [/] left in it is a numeral; division
     by zero, whose value SMT-LIB leaves unspecified, is reported, never
     rewritten.  Rewrites bottom-up, so a divisor that is itself a quotient
     of constants is folded first. *)
  let divisions_by_constants phi =
    let open LogicOld in
    let bad = ref None in
    let phi =
      Formula.map_term phi ~f:(function
        | Term.FunApp (T_real.RDiv, [ a; b ], info) as t -> (
            match rational_constant b with
            | Some c when not (Q.equal c Q.zero) -> (
                let c_inv = Q.inv c in
                match rational_constant a with
                | Some a -> T_real.mk_real ~info (Q.mul a c_inv)
                | None -> T_real.mk_rmul ~info (T_real.mk_real c_inv) a)
            | _ ->
                if Option.is_none !bad then bad := Some t;
                t)
        | t -> t)
    in
    match !bad with None -> Ok phi | Some d -> Error d

  (* [unprintable_universal pqes]: a universally quantified variable of
     [pqes] whose sort PolyQEnt cannot declare (it takes [Int] and [Real]
     only), with that sort.  A function-sorted one is what a [min] or [max]
     left in a constraint looks like (an application of a function symbol is
     collected as a universal of arrow sort); printing its sort raised an
     uncaught exception. *)
  let unprintable_universal pqes =
    List.find_map (Set.to_list (PCSP.Problem.formulas_of pqes))
      ~f:(fun (usenv, _) ->
        List.find (Map.Poly.to_alist usenv) ~f:(fun (_, sort) ->
            not (ExtTerm.is_real_sort sort || ExtTerm.is_int_sort sort)))

  (* The files of one call -- the query, PolyQEnt's derived system, the
     configuration copy and the [bin/z3] link of [z3_path] -- live in a directory of their own under the
     system's temporary directory ([TMPDIR], else [/tmp]), named
     [coar_polyqent_p<pid>_<random>].  A directory per call keeps two calls
     apart even inside one process (two solver domains), and puts whatever a
     killed run leaves behind outside the directory the tool runs from. *)
  let scratch_prefix = "coar_polyqent_p"
  let scratch_files =
    [ "query.smt2"; "system.smt2"; "config.json"; Filename.concat "bin" "z3" ]

  (* Remove [dir] if it holds nothing but this wrapper's files; anything else
     in it is left alone, and so is a directory already gone. *)
  let remove_scratch dir =
    List.iter scratch_files ~f:(fun name ->
        try Core_unix.unlink (Filename.concat dir name)
        with Core_unix.Unix_error _ -> ());
    (try Core_unix.rmdir (Filename.concat dir "bin")
     with Core_unix.Unix_error _ -> ());
    try Core_unix.rmdir dir with Core_unix.Unix_error _ -> ()

  (* Collect the directories of runs that no longer exist: a run killed by
     SIGKILL, or by a termination signal while no handler was installed,
     cannot remove its own.  A directory is removed only when the process id
     in its name names no live process (signal 0 finds no such process) and it
     holds nothing but this wrapper's files. *)
  let collect_dead_scratch () =
    let tmp = Stdlib.Filename.get_temp_dir_name () in
    let dead pid =
      match Signal_unix.send Signal.zero (`Pid (Pid.of_int pid)) with
      | `No_such_process -> true
      | `Ok -> false
      | exception Core_unix.Unix_error _ -> false
    in
    match Stdlib.Sys.readdir tmp with
    | exception Sys_error _ -> ()
    | entries ->
        Array.iter entries ~f:(fun entry ->
            match String.chop_prefix entry ~prefix:scratch_prefix with
            | None -> ()
            | Some rest -> (
                match
                  Option.bind (List.hd (String.split rest ~on:'_'))
                    ~f:Int.of_string_opt
                with
                | Some pid when pid > 0 && dead pid ->
                    remove_scratch (Filename.concat tmp entry)
                | _ -> ()))

  (* the scratch directories of calls in flight, each with the process that
     made it, removed by the hooks below.  A forked copy inherits the list and
     the hooks, and must not remove the directory of a call its parent is
     still inside, so a hook removes only its own process's directories. *)
  let live_scratch : (int * string) list Atomic.t = Atomic.make []

  let rec update_live f =
    let old = Atomic.get live_scratch in
    if not (Atomic.compare_and_set live_scratch old (f old)) then update_live f

  let remove_live () =
    let self = Pid.to_int @@ Core_unix.getpid () in
    List.iter (Atomic.get live_scratch) ~f:(fun (pid, dir) ->
        if pid = self then remove_scratch dir)

  (* Register before this module is shared by solver domains: concurrent
     forcing of a lazy first-use initializer can raise Lazy.Undefined. *)
  let () =
    PhaseTime.at_signal remove_live;
    Stdlib.at_exit remove_live

  (* Run [f dir] with a fresh scratch directory [dir] and remove it afterwards,
     whether [f] returns or raises; the exception, an alarm's timeout included,
     is re-raised unchanged.  While [f] runs, the directory is also removed by
     the termination-signal hook ([PhaseTime.at_signal], run when the phase
     account is on) and at exit, so a run stopped by SIGTERM under the account,
     or one that exits while a solver domain is still inside this call, leaves
     nothing.  SIGKILL, and SIGTERM with no handler installed, can leave the
     directory; [collect_dead_scratch] removes it on a later call. *)
  let with_scratch f =
    collect_dead_scratch ();
    let pid = Pid.to_int @@ Core_unix.getpid () in
    let dir =
      Stdlib.Filename.temp_dir (sprintf "%s%d_" scratch_prefix pid) ""
    in
    update_live (List.cons (pid, dir));
    let finish () =
      remove_scratch dir;
      update_live (List.filter ~f:(fun (_, d) -> not (String.equal d dir)))
    in
    match f dir with
    | v ->
        finish ();
        v
    | exception exn ->
        finish ();
        raise exn

  (* The process groups of PolyQEnt runs in flight, each with the process
     that started it.  A run is started as the leader of a session and
     process group of its own ([setsid] execs the command in place, so the
     group's id is the pid of the process that writes the output), and
     everything it starts -- the Python process, the [timeout] of the
     budget, the Z3 behind the [z3] shim and the shim's filter -- stays in
     that group: [timeout] makes itself a group leader, which it already
     is.  Without this, the [timeout] of the budget put the tool and its Z3
     in a group of their own that nothing outside it killed, so a run of
     this process stopped by its own timer or by a signal left that Z3
     running at full processor use until it finished on its own.  The group
     also holds a watcher ([group_command]) that kills the group once the
     process that started the run has ended, however it ended: a forked
     copy is SIGKILLed when its parent stops, before it can handle any
     signal, and SIGKILL is never caught.  A group is killed (SIGKILL, every
     member):
     - when the call that started it raises, its timer's timeout included,
       before the wait for the leader, which would otherwise block until the
       tool ended; and when it returns, after that wait, which ends the
       watcher ([read_in_group]);
     - at exit, and on SIGTERM or SIGINT through [PhaseTime.at_signal] (the
       phase account's handler) or through [stop_on_signal] (installed while
       a run is in flight where the signal has its default action: a run
       stopped by an outside [timeout] with the account off);
     - by its watcher, within a second of the end of the process that started
       it.
     A registered group's id cannot have been reused: until its leader is
     reaped the id is taken, and after that the watcher, a member, keeps the
     group alive until the group is killed.  A forked copy inherits the list
     and kills only the groups its own process started. *)
  let live_groups : (int * int) list Atomic.t = Atomic.make [] (* global-ok: the process groups this process has running, each entry tagged with the process that started it; a signal handler and at_exit read it *)

  let rec update_groups f =
    let old = Atomic.get live_groups in
    if not (Atomic.compare_and_set live_groups old (f old)) then update_groups f

  let kill_group pgid =
    try Caml_unix.kill (-pgid) Stdlib.Sys.sigkill
    with Caml_unix.Unix_error _ -> ()

  let kill_live_groups () =
    let self = Pid.to_int @@ Core_unix.getpid () in
    List.iter (Atomic.get live_groups) ~f:(fun (pid, pgid) ->
        if pid = self then kill_group pgid)

  let () =
    PhaseTime.at_signal kill_live_groups;
    Stdlib.at_exit kill_live_groups

  (* The handler for SIGTERM and SIGINT while a run is in flight: kill the
     groups and remove the scratch directories, then end the process by the
     same signal with its default action, so that a caller sees the exit
     status it would have seen without the handler. *)
  let stop_on_signal n =
    kill_live_groups ();
    remove_live ();
    Stdlib.Sys.set_signal n Stdlib.Sys.Signal_default;
    (try Signal_unix.send_i (Signal.of_caml_int n) (`Pid (Core_unix.getpid ()))
     with Core_unix.Unix_error _ -> ());
    Common.ProcessExit.exit (if n = Stdlib.Sys.sigint then 130 else 143)

  let signal_lock = Stdlib.Mutex.create ()
  let runs_in_flight = ref 0 (* global-ok: per process, under signal_lock; decides when this process's signal handler is armed *)
  let armed_signals : int list ref = ref [] (* global-ok: per process, under signal_lock; the signals whose handler this process installed *)

  (* the first run in flight installs [stop_on_signal] where SIGTERM or
     SIGINT has its default action (a handler already there, such as the
     phase account's, is left in place), and the last to end puts the
     default back where the handler is still [stop_on_signal] *)
  let arm_signals () =
    Stdlib.Mutex.protect signal_lock (fun () ->
        if !runs_in_flight = 0 then
          armed_signals :=
            List.filter [ Stdlib.Sys.sigterm; Stdlib.Sys.sigint ] ~f:(fun n ->
                match
                  Stdlib.Sys.signal n (Stdlib.Sys.Signal_handle stop_on_signal)
                with
                | Stdlib.Sys.Signal_default -> true
                | old ->
                    Stdlib.Sys.set_signal n old;
                    false);
        incr runs_in_flight)

  let disarm_signals () =
    Stdlib.Mutex.protect signal_lock (fun () ->
        decr runs_in_flight;
        if !runs_in_flight = 0 then (
          List.iter !armed_signals ~f:(fun n ->
              match Stdlib.Sys.signal n Stdlib.Sys.Signal_default with
              | Stdlib.Sys.Signal_handle h when phys_equal h stop_on_signal -> ()
              | other -> Stdlib.Sys.set_signal n other);
          armed_signals := []))

  (* [group_command cmd]: the shell command that runs [cmd] (one simple
     command, possibly after variable assignments) as the leader of a new
     session and process group, with the watcher beside it: a subshell, its
     standard streams detached from the pipe the caller reads, that checks
     every second whether the process calling this (this process or a forked
     copy of it) still exists and, once it does not, kills its own process
     group. *)
  let group_command cmd =
    let watcher =
      sprintf
        "(while kill -0 %d 2>/dev/null; do sleep 1; done; kill -KILL 0) \
         </dev/null >/dev/null 2>&1 &"
        (Pid.to_int @@ Core_unix.getpid ())
    in
    "exec setsid sh -c " ^ Filename.quote (watcher ^ " exec env " ^ cmd)

  (* [read_in_group cmd ~f]: [Common.Util.Command.read_process] of
     [group_command cmd], with the group registered while it runs (see
     [live_groups]): [f]'s exception kills the group before the leader is
     waited for, and once the call has returned (the leader reaped) the
     group, by then only the watcher and anything the tool left, is
     killed. *)
  let read_in_group cmd ~f =
    let entry = ref None and killed = ref false in
    let unregister () =
      Option.iter !entry ~f:(fun ((_, pgid) as e) ->
          (* not twice: once every member is gone the id may be reused *)
          if not !killed then kill_group pgid;
          update_groups (List.filter ~f:(fun e' -> not (phys_equal e e'))))
    in
    arm_signals ();
    Timer.protect
      ~finally:(fun () ->
        unregister ();
        disarm_signals ())
      (fun () ->
        Common.Util.Command.read_process (group_command cmd) ~f:(fun child cin ->
            let e = (Pid.to_int @@ Core_unix.getpid (), Pid.to_int child) in
            entry := Some e;
            update_groups (List.cons e);
            match f cin with
            | v -> v
            | exception exn ->
                kill_group (snd e);
                killed := true;
                raise exn))

  (* [prune_infeasible_guards memo usenv phi]: [phi] (universally closed over
     [usenv]) as a list of entailments whose conjunction is equivalent to it,
     with the premise cases that cannot hold left out.

     [phi]'s premise and conclusion are those [horn_parts] reads (the
     antecedents of its implications and its negated disjuncts, and the
     rest).  The premise is put in
     disjunctive normal form (when that has at most [max_cases] disjuncts;
     otherwise [phi] is returned alone and unchanged), and one entailment
     [D => conclusion] is made per disjunct [D], which is equivalent to the
     original since [(D1 \/ D2) => C] is [(D1 => C) /\ (D2 => C)].  A
     disjunct whose atoms over the universal variables alone (no unknown
     coefficient) are unsatisfiable, as Z3 decides within a budget, holds
     vacuously and is dropped; an undecided one is kept.  [memo] holds the
     answers already given, keyed by the printed atoms, for one call.  So the result is
     equivalent to [phi] for every value of the unknowns; a [phi] with one
     premise case, none dropped and no literal removed, is returned as it
     was.

     Why: the if-then-else elimination of a guarded template writes the
     negations of the earlier guards beside each branch's guard, and the
     disjunctive normal form PolyQEnt computes from them is mostly
     contradictory guard combinations (on a probabilised program's first
     omega-regular query, 362 of 441 premise cases).  PolyQEnt builds for
     every case a certificate of the conclusion and two of the premise's
     infeasibility, all multiplied by the invariant template's unknown
     coefficients; the contradictory cases made its derivation about four
     times slower and the Z3 problem it hands on disjunctive and several
     times larger, while saying nothing. *)
  let prune_infeasible_guards memo usenv phi =
    let open LogicOld in
    let max_cases = 256 in
    (* a premise literal that is [true] and a conclusion literal that is
       [false] say nothing; left in, PolyQEnt moves the other disjuncts of the
       conclusion onto the premise and asks for a certificate of [false] *)
    let ants, concs, cleaned =
      let ants0, concs0 = horn_parts phi in
      let ants =
        List.filter ants0 ~f:(fun a ->
            not (Formula.is_true (Evaluator.simplify a)))
      in
      let concs =
        List.filter concs0 ~f:(fun c ->
            not (Formula.is_false (Evaluator.simplify c)))
      in
      ( ants,
        concs,
        List.length ants < List.length ants0
        || List.length concs < List.length concs0 )
    in
    if Map.is_empty usenv then [ (usenv, phi) ]
    else
      (* the premise's disjunctive normal form, as lists of literals, or
         [None] past [max_cases] *)
      let rec dnf = function
        | Formula.BinaryOp (And, a, b, _) -> (
            match (dnf a, dnf b) with
            | Some da, Some db when List.length da * List.length db <= max_cases
              ->
                Some
                  (List.concat_map da ~f:(fun x ->
                       List.map db ~f:(fun y -> x @ y)))
            | _ -> None)
        | Formula.BinaryOp (Or, a, b, _) -> (
            match (dnf a, dnf b) with
            | Some da, Some db when List.length da + List.length db <= max_cases
              ->
                Some (da @ db)
            | _ -> None)
        | lit -> Some [ [ lit ] ]
      in
      match
        if List.is_empty ants then Some [ [] ] else dnf (Formula.and_of ants)
      with
      | None -> [ (usenv, phi) ]
      | Some cases ->
          let universals = Map.key_set usenv in
          let infeasible lits =
            match
              List.filter lits ~f:(fun lit ->
                  Set.is_subset (Formula.tvs_of lit) ~of_:universals)
            with
            | [] -> false
            | fixed ->
                (* the same guard combinations recur across the system's
                   entailments, so each is decided once per call *)
                Hashtbl.find_or_add memo
                  (String.concat ~sep:" /\\ "
                     (List.sort ~compare:String.compare
                        (List.map fixed ~f:Formula.str_of)))
                  ~default:(fun () ->
                    match
                      try
                        Z3Smt.Z3interface.check_sat ~id:None
                          ~timeout:(Some 2000) (get_fenv ())
                          [ Formula.and_of fixed ]
                      with exn_ when not (Timer.is_async exn_) ->
                        `Unknown (Exn.to_string exn_)
                    with
                    | `Unsat -> true
                    | _ -> false)
          in
          let conc = Formula.or_of concs in
          let kept =
            List.filter_map cases ~f:(fun lits ->
                if infeasible lits then None
                else if List.is_empty lits then Some (usenv, conc)
                else Some (usenv, Formula.mk_imply (Formula.and_of lits) conc))
          in
          Debug.print
          @@ lazy
               (sprintf "PolyQEnt premise cases: %d kept, %d infeasible dropped"
                  (List.length kept)
                  (List.length cases - List.length kept));
          if (not cleaned) && List.length cases = 1 && List.length kept = 1 then
            [ (usenv, phi) ]
          else kept

  (* [polyqent_text pqes]: [pqes] as the SMT-LIB text PolyQEnt reads (and
     [-p pqe] reads back), with the inverse of the renaming it is printed
     under, by which a name in PolyQEnt's model is read back.  Assumes every
     unknown has sort Real and every division is between numerals (the
     callers check both first); a violation raises.  Pure. *)
  let polyqent_text pqes =
    if true then (
      let pqes =
        PCSP.Problem.elim_ite_quant @@ PCSP.Problem.remove_unused_params pqes
      in
      Debug.print ~id:None
      @@ lazy
           (sprintf "******* if-eliminated PQEs:\n%s"
           @@ PCSP.Problem.str_of pqes);
      let esenv = PCSP.Problem.senv_of pqes in
      let formulas =
        List.map (Set.to_list (PCSP.Problem.formulas_of pqes))
          ~f:(fun (usenv, c) ->
            (* total here: a division [divisions_by_constants] refuses
               was refused above, before anything was written *)
            ( usenv,
              match
                divisions_by_constants
                  (Logic.ExtTerm.to_old_fml esenv usenv c)
              with
              | Ok phi -> phi
              | Error d ->
                  failwith
                    ("PolyQEnt printing: a division by a non-constant \
                      that the check before printing let through: "
                    ^ LogicOld.Term.str_of d) ))
      in
      let formulas =
        if config.prune_infeasible_guards then
          let memo = Hashtbl.create (module String) in
          List.concat_map formulas ~f:(fun (usenv, phi) ->
              prune_infeasible_guards memo usenv phi)
        else formulas
      in
      let names =
        Set.Poly.union_list
        @@ Map.key_set esenv
           :: List.concat_map formulas ~f:(fun (usenv, phi) ->
               [ Map.key_set usenv; LogicOld.Formula.tvs_of phi ])
      in
      let renaming = polyqent_names names in
      let name_of x =
        Ident.name_of_tvar
        @@ Option.value (Map.Poly.find renaming x) ~default:x
      in
      String.concat
        ((Map.data
         @@ Map.Poly.mapi esenv ~f:(fun ~key ~data ->
             assert (ExtTerm.is_real_sort data);
             "(declare-const " ^ name_of key ^ " Real)\n"))
        @ Set.to_list
            (Set.Poly.of_list @@ List.filter_map formulas
               ~f:(fun (usenv, phi) ->
                 if LogicOld.Formula.is_true @@ Evaluator.simplify phi then
                   None
                 else
                   let phi = LogicOld.Formula.rename renaming phi in
                   Option.return
                   @@ sprintf "(assert %s)\n"
                        (let s =
                           SMT.Smtlib2.str_of_formula
                           @@ assertion_body
                                ~quantified:(not (Map.is_empty usenv))
                                phi
                         in
                         if Map.is_empty usenv then s
                         else
                           sprintf "(forall (%s) %s)"
                             (String.concat_map_list ~sep:" "
                                (Map.Poly.to_alist usenv) ~f:(fun (x, sort) ->
                                  sprintf "(%s %s)" (name_of x)
                                    (SMT.Smtlib2.str_of_sort
                                       (ExtTerm.to_old_sort sort))))
                             s)))
        @ [ "(check-sat)\n"; "(get-model)\n" ]),
        let original =
          Map.Poly.of_alist_exn
          @@ List.map (Map.Poly.to_alist renaming) ~f:(fun (x, y) ->
              (Ident.name_of_tvar y, x))
        in
        fun v ->
          Option.value (Map.Poly.find original v) ~default:(Ident.Tvar v) )
    else
      ( Printer.Smtlib2.of_pcsp ~id:None (*ToDo*) ~add_missing_forall:false
          pqes,
        fun v -> Ident.Tvar v )

  (* [solve_native ~timeout pqes]: [pqes] decided by [Native]'s encoding and
     the Z3 CoAR links instead of PolyQEnt.  The entailments are prepared as
     for PolyQEnt (if-then-else eliminated, unused unknowns removed, the
     premise cases pruned when [prune_infeasible_guards] is on, each split by
     [horn_parts]).

     Contract: [Sat sol] only when every constraint of [pqes], with [sol]
     substituted (an unknown the model leaves out is 0), is proved valid by
     Z3 within [native_check_timeout_ms] each, so a defect of the encoding
     or a wrong model costs the answer, never its correctness; otherwise
     [Unknown] (an unsatisfiable encoding included: it is a degree-bounded
     relaxation, and over the reals only).  A problem outside the polynomial
     fragment is an [Error], as an input PolyQEnt cannot read is. *)
  let solve_native_classified ?objective ~timeout pqes =
    let now () = Core_unix.gettimeofday () in
    let t0 = now () in
    match unprintable_universal pqes with
    | Some (x, sort) ->
        Or_error.errorf
          "PQE native: the universally quantified %s has sort %s; only Int \
           and Real are read"
          (Ident.name_of_tvar x)
          (LogicOld.Term.str_of_sort (ExtTerm.to_old_sort sort))
    | None -> (
        (* with [query_copy_dir] (an instrument), the call's problem as
           [-p pqe] reads it, so that one native call can be replayed alone
           under another configuration, and one line when the call returns
           (below); a problem PolyQEnt's text cannot carry (an unknown not of
           sort Real, a division by a non-numeral) is not copied *)
        let copy_name =
          Option.bind config.query_copy_dir ~f:(fun copy_dir ->
              if not (List.is_empty (non_real_unknowns pqes)) then None
              else
                match polyqent_text pqes with
                | exception exn_ when not (Timer.is_async exn_) -> None
                | text, _ ->
                    let copy =
                      Filename.concat copy_dir
                        (sprintf "pqe_p%d_%d.smt2"
                           (Pid.to_int @@ Core_unix.getpid ())
                           (Atomic.fetch_and_add query_copies 1))
                    in
                    Out_channel.write_all copy ~data:(text ^ "\n");
                    prerr_endline ("PQE native query copied to " ^ copy);
                    Some (Filename.basename copy))
        in
        let call_t0 = now () in
        let pqes' =
          PCSP.Problem.elim_ite_quant @@ PCSP.Problem.remove_unused_params pqes
        in
        let esenv = PCSP.Problem.senv_of pqes' in
        let formulas =
          List.map (Set.to_list (PCSP.Problem.formulas_of pqes'))
            ~f:(fun (usenv, c) -> (usenv, Logic.ExtTerm.to_old_fml esenv usenv c))
        in
        (* the constraints as read, before the pruning below: what the SDP
           check of [native_sdp] certifies, so that its certificate is about
           the constraints themselves *)
        let sdp_formulas = formulas in
        let formulas =
          if config.prune_infeasible_guards then
            let memo = Hashtbl.create (module String) in
            List.concat_map formulas ~f:(fun (usenv, phi) ->
                prune_infeasible_guards memo usenv phi)
          else formulas
        in
        let plain, ents =
          List.partition_map formulas ~f:(fun (usenv, phi) ->
              if Map.is_empty usenv then First phi
              else
                let ants, concs = horn_parts phi in
                let ints =
                  Map.key_set
                  @@ Map.filter usenv ~f:ExtTerm.is_int_sort
                in
                Second (Map.key_set usenv, ints, ants, concs))
        in
        let unknowns =
          Set.Poly.map (Map.key_set esenv) ~f:Ident.name_of_tvar
        in
        let unknowns_esenv = Map.key_set (PCSP.Problem.senv_of pqes) in
        (* this call's content up to the names of its variables (unknowns and
           universals, whose fresh names differ between runs): the key a
           candidate file written for this call carries ([Candidate]) *)
        let call_key =
          lazy
            (let names =
               Set.Poly.union_list
                 (Set.Poly.map unknowns_esenv ~f:Ident.name_of_tvar
                 :: List.map (Set.to_list (PCSP.Problem.formulas_of pqes))
                      ~f:(fun (usenv, _) ->
                        Set.Poly.map (Map.key_set usenv) ~f:Ident.name_of_tvar))
             in
             Candidate.canonical_key ~names:(Set.mem names)
               (PCSP.Problem.str_of pqes))
        in
        (* every universal is real: the precondition of the affine
           completeness theorem, which is over the reals *)
        let all_real =
          List.for_all ents ~f:(fun (_, ints, _, _) -> Set.is_empty ints)
        in
        (* [refuted]: the whole system (emptiness certificates included) was
           found unsatisfiable by the solver while every case was complete;
           [account]: the completeness of the last encoding asked *)
        let refuted = ref false in
        let account = ref "" in
        (* the call's failed answer checks ([evidence]), newest first *)
        let points = ref [] in
        let undecided = ref 0 in
        let wall_ms =
          match timeout with Some _ -> timeout | None -> config.timeout_ms
        in
        (* the unknowns of sort Int, by name: the encoding reads them as
           reals and asks the SMT solver for integer values ([is_int]) *)
        let int_names =
          Set.Poly.of_list
          @@ List.filter_map (Map.Poly.to_alist (PCSP.Problem.senv_of pqes))
               ~f:(fun (x, s) ->
                 if ExtTerm.is_int_sort s then Some (Ident.name_of_tvar x)
                 else None)
        in
        if not (Set.is_empty int_names) then
          ActCensus.note "pqe_native.int_unknowns";
        (* the values a model gives the unknowns; one the model leaves out
           is 0.  Pre: every value of an unknown of sort Int is an integer
           ([integral]) *)
        let sol_of values =
          Map.Poly.of_alist_exn
          @@ List.map (Set.to_list unknowns_esenv) ~f:(fun x ->
                 let v =
                   Option.value ~default:(Native.Rat Q.zero)
                     (List.Assoc.find values ~equal:String.equal
                        (Ident.name_of_tvar x))
                 in
                 ( x,
                   match v with
                   | _ when Set.mem int_names (Ident.name_of_tvar x) ->
                       ExtTerm.mk_int (Q.num (Native.approx v))
                   | Native.Rat q -> ExtTerm.mk_real q
                   | Native.Alg (poly, n, _) ->
                       ExtTerm.of_old_term (LogicOld.T_real.mk_alge poly n) ))
        in
        (* [values] with every algebraic value replaced by its rational lower
           bound *)
        let rational values =
          List.map values ~f:(fun (x, v) -> (x, Native.Rat (Native.approx v)))
        in
        let has_algebraic values =
          List.exists values ~f:(fun (_, v) ->
              match v with Native.Alg _ -> true | Native.Rat _ -> false)
        in
        (* a model can give an unknown of sort Int a non-integer value when
           the solver that found it was not asked for integers (Yices, which
           is handed the formula without the [is_int] assertions); such a
           model is not an answer *)
        let integral values =
          List.for_all values ~f:(fun (x, v) ->
              (not (Set.mem int_names x))
              ||
              match v with
              | Native.Rat q -> Z.equal (Q.den q) Z.one
              | Native.Alg _ -> false)
        in
        (* [script] with an [is_int] assertion for every unknown of sort Int
           it declares *)
        let with_integrality goal script =
          let declared =
            Set.Poly.map (LogicOld.Formula.term_sort_env_of goal)
              ~f:(fun (x, _) -> Ident.name_of_tvar x)
          in
          let ints = Set.to_list (Set.inter int_names declared) in
          if List.is_empty ints then script
          else
            String.substr_replace_first script ~pattern:"(check-sat)\n"
              ~with_:
                (String.concat
                   (List.map ints ~f:(fun x ->
                        sprintf "(assert (is_int %s))\n"
                          (SMT.Smtlib2.str_of_term
                             (LogicOld.Term.mk_var (Ident.Tvar x)
                                LogicOld.T_real.SReal))))
                ^ "(check-sat)\n")
        in
        (* every constraint of [pqes] proved valid by Z3 under [sol]; a
           failure is kept in [points] (with the negation's model restricted
           to the constraint's universals) or counted in [undecided].  The
           checks are exactly those of [PCSP.Problem.check_valid] over
           [Z3interface.is_valid_exn], in the same order: [find_invalid]
           makes [check_valid]'s calls, and [check_valid] is the call
           [is_valid_exn] makes, read without discarding the model *)
        let valid ~where sol =
          let senv = PCSP.Problem.senv_of pqes in
          let fenv = PCSP.Problem.fenv_of pqes in
          match
            PCSP.Problem.find_invalid
              (fun uni_senv t ->
                let phi = Logic.ExtTerm.to_old_fml senv uni_senv t in
                match
                  Z3Smt.Z3interface.check_valid
                    ~timeout:(Some config.native_check_timeout_ms)
                    ~id:None fenv phi
                with
                | `Valid -> None
                | `Invalid model ->
                    Some
                      (`Point
                         ( phi,
                           List.filter model ~f:(fun ((x, _), _) ->
                               Map.Poly.mem uni_senv x) ))
                | _ -> Some `Undecided
                | exception exn_ when not (Timer.is_async exn_) ->
                    Some `Undecided)
              pqes sol
          with
          | None -> true
          | Some (_, _, `Point (constr, point)) ->
              ActCensus.note "pqe_native.cex.check_point";
              points := { where; constr; point } :: !points;
              Debug.print
              @@ lazy
                   (sprintf
                      "PQE native check (%s) refuted at %s: %s"
                      where
                      (LogicOld.str_of_model point)
                      (LogicOld.Formula.str_of constr));
              false
          | Some (_, _, `Undecided) ->
              ActCensus.note "pqe_native.cex.check_undecided";
              incr undecided;
              false
        in
        (* the preparation's time, added to the first attempt's derive time
           only *)
        (* [complete st]: an unsatisfiable encoding with these statistics
           shows that the problem has no solution.  Every case is affine in
           its universals (the affine Farkas lemma with strict inequalities,
           i.e. Motzkin's transposition theorem, makes degree 1 exact for each
           value of the unknowns, emptiness certificates included), every
           universal is real (the theorem is over the reals), no premise atom
           was rounded to the integers, no case has a premise [is_int x]
           (which restricts the case to integer points the real encoding
           cannot see), and no case was kept without its
           emptiness certificate on an undecided satisfiability question (the
           only case left without one is then one whose unknown-free premise
           has a real point, where none exists).  Rests on the solver's
           [unsat] of the encoded system, which is not re-checked. *)
        let complete (st : Native.stats) =
          all_real && (not config.native_int_tighten)
          && st.Native.tightened = 0 && st.Native.int_premises = 0
          && st.Native.undecided = 0
          && st.Native.affine = st.Native.cases - st.Native.dropped
        in
        let completeness_account (st : Native.stats) =
          if complete st then
            sprintf
              "completeness: all %d case(s) affine in real universals: Farkas/Motzkin \
               at degree 1 is complete here"
              (st.Native.cases - st.Native.dropped)
          else
            sprintf
              "completeness: incomplete here (%d affine case(s); %d on a bounded \
               polytope free of unknowns, where Handelman's representation exists \
               at some degree for a strictly positive conclusion; %d with \
               unknowns in the premise and %d unbounded or non-polyhedral, sound \
               only; %d undecided premise(s)%s%s)"
              st.Native.affine st.Native.bounded st.Native.parametric
              st.Native.unbounded st.Native.undecided
              (if all_real then "" else "; integer universals")
              (if config.native_int_tighten then "; integer rounding on" else "")
        in
        (* A system with no unknown left after the unused ones are removed,
           every constraint a Boolean combination of linear comparisons: its
           only possible model is the empty one, and the check every model
           passes before it is answered ([valid]) decides it on its own, so
           it is asked first.  The encoding would pay for the certificates'
           multipliers before reaching the same check: on a 91-entailment
           system of this kind (an upper bound whose recursive functions were
           all inlined) Z3 took 0.30 s to solve the encoded system and 0.07 s
           to check the empty model.  Exact: [Sat] is answered only after
           [valid], as on every other path; when the check does not pass,
           the call goes on as without this step (so an unsatisfiable
           encoding is still reported as [refuted] where it is complete).
           Linearity is decided from the shape before the call, so the
           extra check cannot be a non-linear question that holds the call
           back. *)
        let parameter_free_valid =
          Map.is_empty esenv
          && List.for_all formulas ~f:(fun (_, phi) -> Native.linear_goal phi)
          &&
          (ActCensus.note "pqe_native.param_free.asked";
           valid ~where:"parameter-free" (sol_of []))
        in
        if parameter_free_valid then (
          ActCensus.note "pqe_native.param_free.valid";
          account :=
            "completeness: no unknown; the constraints were checked valid";
          Debug.print
          @@ lazy
               "PQE native: no unknown and every constraint linear; checked \
                valid without an encoding";
          Ok
            ( PCSP.Problem.Sat (sol_of []),
              true,
              {
                refuted = !refuted;
                account = !account;
                points = List.rev !points;
                undecided = !undecided;
              } ))
        else
        let prep_counted = ref false in
        (* the counts of the last attempt's encoding when the solver answered
           [unsat] on it ([None] for any other verdict, or an attempt not
           asked), and of the stage [full]'s encoding when it was answered
           [unsat]: what the affine refutation below reads *)
        let last_unsat : Native.stats option ref = ref None in
        let full_unsat : Native.stats option ref = ref None in
        (* the values of the last checked model, which a race's leader
           records ([race_shadow]) *)
        let checked_values = ref None in
        let prep_once t1 =
          if !prep_counted then 0.
          else (
            prep_counted := true;
            t1 -. t0)
        in
        (* one attempt: encode (with the emptiness certificates when
           [infeasibility], with the multipliers of products mentioning an
           unknown restricted to 0 or 1 when [fix]), solve, check; [Some sol]
           only for a checked model.  With [fix], an encoding that fixed no
           multiplier is not asked: it would be the unrestricted system,
           which the later stages ask in their own order. *)
        let attempt ?(fix = false) ?(sos = false) ?(putinar = 0)
            ?(putinar_atoms = true) ?(raise = true) ?(only_affine = false)
            ~stage ~infeasibility () =
          let t1 = now () in
          last_unsat := None;
          let system, st =
            Native.encode ~degree:config.native_degree ~infeasibility
              ~sos ~putinar ~putinar_atoms
              ~univariate_skip:config.native_putinar_univariate_skip
              ~raise_degree:raise ~only_affine
              ~int_tighten:config.native_int_tighten
              ~linear_emptiness:config.native_linear_emptiness
              ~fix_multipliers:fix ~unknowns ents
          in
          account := completeness_account st;
          if fix && st.fixable = 0 then (
            Debug.print
            @@ lazy
                 (sprintf "PQE native %s: no multiplier to fix; not asked" stage);
            None)
          else if (not raise) && st.raised = 0 then (
            Debug.print
            @@ lazy
                 (sprintf "PQE native %s: no certificate degree raised; not asked"
                    stage);
            None)
          else if
            config.native_putinar_univariate_skip && putinar >= 2
            && putinar_atoms && st.atom_blocks = 0
          then (
            (* no case kept a multiplier on a premise atom, so this system
               is the one asked without [putinar_atoms] (stage [putinar0]),
               up to the names of fresh multipliers *)
            ActCensus.note "pqe_native.putinar.atoms_stage_skipped";
            Debug.print
            @@ lazy
                 (sprintf
                    "PQE native %s: no premise-atom multiplier kept, the \
                     system without them was asked; not asked"
                    stage);
            None)
          else (
            if fix then ActCensus.note "pqe_native.fixmult.stage_asked";
            if not raise then ActCensus.note "pqe_native.farkas_first.asked";
            let goal = LogicOld.Formula.and_of (plain @ [ system ]) in
            let plain_script = Native.smtlib_of goal in
            let int_script = with_integrality goal plain_script in
            (* the real question, presolved when it is linear; the integer
               one is asked of [goal] itself, whose unknowns it names *)
            let presolved =
              if config.native_presolve then Native.presolve goal else None
            in
            let real_goal, real_script =
              match presolved with
              | Some pre ->
                  ActCensus.note "pqe_native.presolve.applied";
                  (pre.reduced, Native.smtlib_of pre.reduced)
              | None -> (goal, plain_script)
            in
            let t2 = now () in
            Debug.print
            @@ lazy
                 (sprintf "PQE native %s: encoded in %.2f s (%s); asking Z3" stage
                    (t2 -. t1) (Native.str_of_stats st));
            (* the encoded system as an SMT-LIB file beside the copies of the
               queries, so that a call can be replayed by hand *)
            Option.iter config.query_copy_dir ~f:(fun copy_dir ->
                let copy =
                  Filename.concat copy_dir
                    (sprintf "native_p%d_%d.smt2"
                       (Pid.to_int @@ Core_unix.getpid ())
                       (Atomic.fetch_and_add query_copies 1))
                in
                Out_channel.write_all copy ~data:int_script;
                (* beside it, the call's key and its canonical names, so that
                   a candidate computed from this copy can be offered to the
                   same call of another run ([native_candidate_file]) *)
                (let key, renaming = Lazy.force call_key in
                 Out_channel.write_all (copy ^ ".key")
                   ~data:
                     (sprintf "key %s\n%s" key
                        (String.concat
                           (List.map renaming ~f:(fun (c, n) ->
                                sprintf "%s %s\n" c n)))));
                (* beside it, one line per composition case (the
                   multiplier of the premise template in the conclusion's
                   certificate, the affine map of the universals, guarded
                   or not), so that a multiplier can be fixed by hand *)
                if not (List.is_empty st.compositions) then
                  Out_channel.write_all (copy ^ ".comp")
                    ~data:
                      (String.concat
                         (List.rev_map st.compositions
                            ~f:(fun (l, s, unguarded) ->
                              sprintf "%s\t%s\t%s\n" l
                                (if unguarded then "unguarded" else "guarded")
                                s)));
                prerr_endline
                  (sprintf "PQE native %s: system copied to %s" stage copy));
            (* which solver's answer was taken, for the trace: a race whose
               answers all came from Z3 gave what [Z3] alone gives *)
            let decider = ref "" in
            let on_decider who = decider := sprintf " [race: %s decided]" who in
            (* [ask ~pre goal script]: the unknowns' values in a model of
               [script] (the text of [goal]); with [pre], [goal] is its
               reduced system, the model is asked also for the variables the
               eliminated definitions read, and it is extended by them
               before it is cut down to the unknowns *)
            (* the integer search beside this stage's questions, asked of
               [goal] itself (the unknowns it names are the Int ones) *)
            let search =
              let ints =
                Set.to_list
                  (Set.inter int_names
                     (Set.Poly.map (LogicOld.Formula.term_sort_env_of goal)
                        ~f:(fun (x, _) -> Ident.name_of_tvar x)))
              in
              match config.native_smt with
              | Z3 when config.native_int_search && not (List.is_empty ints)
                ->
                  ActCensus.note "pqe_native.int_search.started";
                  (* the [L] entries of the [L D L^T] multipliers too, so
                     that every product left is linear once in binary *)
                  Some
                    (Native.start_int_search ~timeout:wall_ms
                       ~unknowns:
                         (Set.Poly.map unknowns_esenv ~f:Ident.name_of_tvar)
                       ~ints:(ints @ st.Native.gram_ints) goal)
              | _ -> None
            in
            (* the system with [is_int] asked beside its real relaxation
               from the start, rather than only once the relaxation is
               undecided or its model fails: either can be the question
               the solver decides at once while the other hangs (the real
               relaxation of a Putinar system with Int unknowns stayed
               undecided for 300 s where the [is_int] system was answered
               in 0.3 s).  A model it finds has integral unknowns and is
               checked like any. *)
            let int_ask =
              match config.native_smt with
              | Z3
                when config.native_int_beside
                     && not (String.equal int_script plain_script) ->
                  ActCensus.note "pqe_native.int_beside.started";
                  Some
                    (Native.start_ask ~timeout:wall_ms
                       ~unknowns:
                         (Set.Poly.map unknowns_esenv ~f:Ident.name_of_tvar)
                       int_script)
              | _ -> None
            in
            let beside = Option.to_list search @ Option.to_list int_ask in
            let ask ?pre goal script =
              try
                let unknowns =
                  Set.Poly.map unknowns_esenv ~f:Ident.name_of_tvar
                in
                let asked =
                  match pre with
                  | None -> unknowns
                  | Some pre ->
                      Set.union unknowns
                        (Set.Poly.of_list
                           (Set.to_list (Native.presolve_inputs pre)))
                in
                let unknowns = asked in
                let res =
                  match config.native_smt with
                  | Z3 -> (
                      match beside with
                      | [] ->
                          (* the least value of the caller's objective,
                             asked only of a linear system: there the
                             optimiser's answer is exact, and elsewhere the
                             question is asked as without it *)
                          let objective =
                            Option.bind objective ~f:(fun obj ->
                                if Native.linear_goal goal then
                                  Native.objective_text ?pre goal obj
                                else None)
                          in
                          if Option.is_some objective then (
                            ActCensus.note "pqe_native.objective.asked";
                            Debug.print
                            @@ lazy
                                 (sprintf
                                    "PQE native %s: asking Z3's optimiser for \
                                     the least value of the objective (linear \
                                     system)"
                                    stage));
                          Native.solve ?objective ~timeout:wall_ms ~unknowns
                            script
                      | hs ->
                          Native.solve_with_search hs ~timeout:wall_ms
                            ~unknowns script)
                  | Yices -> Native.solve_yices ~timeout:wall_ms ~unknowns goal
                  | Race ->
                      Native.solve_race ~on_decider ~timeout:wall_ms ~unknowns
                        ~goal script
                  | Race_keep_z3_models ->
                      Native.solve_race ~yices_models:false ~on_decider
                        ~timeout:wall_ms ~unknowns ~goal script
                  | Race_mathsat ->
                      Native.solve_race ~second:`Mathsat ~on_decider
                        ~timeout:wall_ms ~unknowns ~goal script
                in
                match (pre, res) with
                | Some pre, `Sat values ->
                    let unknowns =
                      Set.Poly.map unknowns_esenv ~f:Ident.name_of_tvar
                    in
                    `Sat
                      (List.filter (Native.extend pre values) ~f:(fun (x, _) ->
                           Set.mem unknowns x))
                | _ -> res
              with exn_ when not (Timer.is_async exn_) ->
                `Unknown (Exn.to_string exn_)
            in
            let ask_real () = ask ?pre:presolved real_goal real_script in
            let ask_int () =
              match int_ask with
              | None -> ask goal int_script
              | Some h -> (
                  match Native.await_search ~also:(Option.to_list search) [ h ] with
                  | `Sat values ->
                      ActCensus.note "pqe_native.int_beside.answered";
                      let unknowns =
                        Set.Poly.map unknowns_esenv ~f:Ident.name_of_tvar
                      in
                      `Sat
                        (List.filter values ~f:(fun (x, _) ->
                             Set.mem unknowns x))
                  | `Unsat -> `Unsat
                  | `Unknown why -> `Unknown ("the system with is_int: " ^ why))
            in
            (* With unknowns of sort Int, the system is asked over the reals
               first, which the solver decides far more often than the
               mixed-integer system (on PolyQEnt's RevTerm inputs the latter
               ran into a 180 s cap on most files whose real relaxation is
               decided at once): a real model that is integral on those
               unknowns is taken; one that is not is rounded to the nearest
               integers, which is taken only if the answer check proves it;
               otherwise the system with [is_int] is asked.  A real [unsat]
               is final, since every integer model is a real one.  Every
               answer is still a checked one, so the order changes which
               model is found and when, never whether an answer is right. *)
            let say fmt =
              ksprintf
                (fun m ->
                  Debug.print @@ lazy (sprintf "PQE native %s: %s" stage m))
                fmt
            in
            (* the nearest integer, halves rounded up *)
            let round q =
              let h = Q.add q (Q.of_ints 1 2) in
              let z = Q.to_bigint h in
              Q.of_bigint (if Q.lt h (Q.of_bigint z) then Z.pred z else z)
            in
            let res =
              (* the search ends with this stage's question *)
              Timer.protect
                ~finally:(fun () -> List.iter beside ~f:Native.stop_int_search)
              @@ fun () ->
              if String.equal int_script plain_script then ask_real ()
              else
                match ask_real () with
                | `Sat values when integral values -> `Sat values
                | `Sat values ->
                    let rounded =
                      List.map values ~f:(fun (x, v) ->
                          if Set.mem int_names x then
                            (x, Native.Rat (round (Native.approx v)))
                          else (x, v))
                    in
                    say "the real model is not integral; checking it rounded";
                    if valid ~where:"int rounding" (sol_of rounded) then `Sat rounded
                    else (
                      say "the rounded model fails the check; asking with is_int";
                      ask_int ())
                | `Unsat -> `Unsat
                | `Unknown why ->
                    say "the real system: unknown (%s); asking with is_int" why;
                    ask_int ()
            in
            let t3 = now () in
            let verdict, checked, answer =
              match res with
              | `Sat values when not (integral values) ->
                  ("sat", "an integer unknown has a non-integer value", None)
              | `Sat values -> (
                  (* An irrational value is checked first through its
                     rational lower bound, as every value was before
                     algebraic values were read, so a model that bound
                     satisfies is answered exactly as then; only when that
                     check fails is the model checked with the algebraic
                     numbers themselves (Z3 decides the validity question
                     with them as [root-obj] constants, exactly).  Why: a
                     system can force an irrational value -- PolySynth's
                     [friction] forces [(a0 + a1)^2 = 12500/2009], not the
                     square of a rational -- and then no rational value,
                     bound or rounding, passes an exact check. *)
                  let approximate = rational values in
                  let sol = sol_of approximate in
                  if valid ~where:stage sol then (
                    checked_values := Some approximate;
                    ("sat", "valid", Some sol))
                  else if has_algebraic values then (
                    ActCensus.note "pqe_native.algebraic.checked";
                    let sol = sol_of values in
                    if valid ~where:(stage ^ " (algebraic)") sol then (
                      ActCensus.note "pqe_native.algebraic.answered";
                      checked_values := Some values;
                      ("sat", "valid (algebraic values)", Some sol))
                    else ("sat", "FAILED (algebraic values too)", None))
                  else ("sat", "FAILED", None))
              | `Unsat ->
                  if String.equal stage "full" && complete st then (
                    ActCensus.note "pqe_native.refuted_complete";
                    refuted := true);
                  last_unsat := Some st;
                  if String.equal stage "full" then full_unsat := Some st;
                  ("unsat", "none", None)
              | `Unknown reason -> ("unknown (" ^ reason ^ ")", "none", None)
            in
            Debug.print
            @@ lazy
                 (sprintf
                    "PQE native %s: derive %.2f s (%s); Z3 %.2f s: %s%s; check \
                     %.2f s: %s"
                    stage
                    (t2 -. t1 +. prep_once t1)
                    (Native.str_of_stats st) (t3 -. t2) verdict !decider
                    (now () -. t3) checked);
            if fix && Option.is_some answer then
              ActCensus.note "pqe_native.fixmult.answered";
            answer)
        in
        (* With the emptiness certificates on, the system without them is
           asked first: it is the same system with one disjunct of every
           disjunction removed, so a model of it is one of the whole system
           (and is checked like any), and it is linear wherever the
           unknowns occur only in conclusions.  Only when it gives no
           checked model is the whole system asked.  Why: an emptiness
           certificate multiplies the unknowns of a premise by fresh
           multipliers, and on the omega-regular queries the whole bilinear
           system took Z3 15-77 s where the system without them was
           answered in 0.1-1.9 s, the same verdict both times. *)
        (* With [native_fixed_multipliers] at [After_first], when the first
           attempt (the system without emptiness certificates, or the only
           one) gives no checked model, a restriction of the system asked
           next is asked before it: every multiplier of a premise product
           mentioning an unknown is 0 or 1, which makes it linear where the
           premise atoms are affine in the unknowns.  A model of it is a
           model of the whole system and is checked like any; on no checked
           model the next stage runs as without it.  At [Before_first] the
           same restriction (with the emptiness certificates when they are
           on) is asked before the first attempt.  Either position keeps
           every answer a checked one and changes only which model is found
           and when; the difference matters on the omega-regular queries,
           which narrow their parameters from each call's model: asked
           first, the restriction answers calls the first attempt also
           answers, with other models, and that turned some inputs answered
           in every run into timeouts and others the other way round
           (3 runs a side at 120 s); after the first attempt it changes no
           model the first attempt finds. *)
        let policy =
          Option.value !fixed_multipliers_override
            ~default:config.native_fixed_multipliers
        in
        let fixed () =
          match policy with
          | Off -> None
          | After_first | Before_first ->
              attempt ~fix:true ~stage:"fixed"
                ~infeasibility:config.native_infeasibility ()
        in
        let after_first =
          match policy with
          | After_first -> true
          | Off | Before_first -> false
        in
        (* With [native_sos], when the stages above give no checked model,
           the system with the sum-of-squares addends is asked last (stage
           [sos]): its models include every model of the system without them
           (an addend with a zero Gram matrix is no addend), so the stage can
           only add answers; asked last because the Gram factors make every
           system with a conclusion of degree 2 or more bilinear, which made
           Z3 slower on systems the plain encoding answers (measured on
           PolyQEnt's termination set: answers lost when the addends were in
           every stage). *)
        let sos_stage () =
          if config.native_sos then
            attempt ~sos:true ~stage:"sos"
              ~infeasibility:config.native_infeasibility ()
          else None
        in
        (* With [native_putinar = 2k >= 2], when every stage above gives no
           checked model, the system with a sum-of-squares multiplier of
           degree [2k] on every premise atom (and on the constant 1) is
           asked last (stage [putinar]); its models include every model of
           the [sos] stage's system (a zero Gram matrix is no multiplier),
           so the stage can only add answers.  Last because the multipliers
           make the system nonlinear wherever a premise atom carries an
           unknown.  It is asked first with the multiplier of the constant 1
           alone (stage [putinar0]: one Gram matrix per case, the premises'
           products keeping constant multipliers), a restriction of the full
           stage whose system is far smaller -- on a RevTerm DoubleNeg case,
           the whole certificate is [(s^2 + s + 1)] plus constant multiples
           of premises -- and then with every premise atom's. *)
        let putinar_stage () =
          if config.native_putinar >= 2 then
            match
              attempt ~sos:config.native_sos ~putinar:config.native_putinar
                ~putinar_atoms:false ~stage:"putinar0"
                ~infeasibility:config.native_infeasibility ()
            with
            | Some sol -> Some sol
            | None ->
                attempt ~sos:config.native_sos ~putinar:config.native_putinar
                  ~stage:"putinar" ~infeasibility:config.native_infeasibility
                  ()
          else None
        in
        let staged () =
          (* [native_farkas_first]: every certificate at [native_degree]
             first, asked only when some case's degree is raised (else it is
             the next stage's system); its models are the raised system's
             models whose extra products have multiplier 0 *)
          let farkas () =
            if config.native_farkas_first then (
              let r =
                attempt ~raise:false ~stage:"farkas" ~infeasibility:false ()
              in
              if Option.is_some r then
                ActCensus.note "pqe_native.farkas_first.answered";
              r)
            else None
          in
          match farkas () with
          | Some sol -> Some sol
          | None ->
          let plain =
            if config.native_infeasibility then
              match attempt ~stage:"first" ~infeasibility:false () with
              | Some sol -> Some sol
              | None -> (
                  match if after_first then fixed () else None with
                  | Some sol -> Some sol
                  | None -> attempt ~stage:"full" ~infeasibility:true ())
            else
              match attempt ~stage:"only" ~infeasibility:false () with
              | Some sol -> Some sol
              | None -> if after_first then fixed () else None
          in
          (* With [native_affine_refutation], when the stage [full] answered
             [unsat] on a system with both affine and non-affine cases, the
             system of its affine cases alone is asked (stage [affine]); its
             [unsat], with every unknown-free premise decided, ends the call
             as the later stages would have ended it, with no checked model.
             Why exact: a model of any later stage's system (sum-of-squares
             addends or Putinar multipliers on the same cases, the same
             premise atoms) holds every case at its unknowns' values, and
             there an affine case that holds has a degree-1 certificate by
             Farkas's lemma and Motzkin's transposition theorem -- the
             emptiness disjunct where the premise is empty, which is in the
             encoding wherever the premise mentions an unknown, and otherwise
             the premise was proved satisfiable -- so that model would give
             one of the [affine] system.  Those stages could therefore only
             answer [unsat] or fail to return, and on systems whose
             non-affine cases carry hundreds of Gram multipliers they did
             not return within minutes where this question took a fraction
             of a second.  A model of the [affine] system is checked like
             every answer.  [account] stays the [full] stage's. *)
          let affine_refuted () =
            match !full_unsat with
            | Some st
              when config.native_affine_refutation
                   && (config.native_sos || config.native_putinar >= 2)
                   && st.Native.affine > 0
                   && st.Native.affine < st.Native.cases - st.Native.dropped
              -> (
                ActCensus.note "pqe_native.affine_refutation.asked";
                let saved = !account in
                match
                  attempt ~only_affine:true ~stage:"affine"
                    ~infeasibility:true ()
                with
                | Some sol ->
                    ActCensus.note "pqe_native.affine_refutation.answered";
                    `Answer sol
                | None -> (
                    match !last_unsat with
                    | Some ast when ast.Native.undecided = 0 ->
                        account := saved;
                        ActCensus.note "pqe_native.affine_refuted";
                        Debug.print
                        @@ lazy
                             (sprintf
                                "PQE native affine: unsat with %d non-affine \
                                 case(s) left out; the sos and putinar stages \
                                 are skipped"
                                ast.Native.omitted);
                        `Refuted
                    | _ -> `Go_on))
            | _ -> `Go_on
          in
          (* a complete refutation needs no further stage *)
          match plain with
          | Some sol -> Some sol
          | None when !refuted -> None
          | None -> (
              match affine_refuted () with
              | `Answer sol -> Some sol
              | `Refuted -> None
              | `Go_on -> (
                  match sos_stage () with
                  | Some sol -> Some sol
                  | None -> putinar_stage ()))
        in
        (* the race's two copies ([race_shadow]): this call's number, and the
           problem's digest that keys the leader's record of it *)
        let shadow =
          Option.map !race_shadow ~f:(fun s ->
              let k = s.next in
              s.next <- k + 1;
              (s, k, Stdlib.Digest.to_hex (Stdlib.Digest.string
                                            (PCSP.Problem.str_of pqes))))
        in
        (* the shadow follows only a leader whose calls are [staged ()] with
           no stage of its own: then a shadow call whose stage gave no
           checked model goes on exactly as the leader's call *)
        let follows (s : race_shadow) =
          s.following
          && (match config.native_fixed_multipliers with
             | Off -> true
             | After_first | Before_first -> false)
        in
        (* With [native_candidate_file]: the candidate's vectors, tried
           before every stage of this call.  A vector is answered only after
           [valid]; the fixed system decides only whether [valid] is asked:
           it is skipped when the fixed system has no solution and every case
           is affine in its universals (with the emptiness certificates in
           the encoding), since then by Farkas' lemma and Motzkin's theorem
           some case fails at those values; otherwise, an undecided or
           unsatisfiable fixed system of a non-affine case included, [valid]
           decides. *)
        let candidate_values =
          lazy
            (Option.bind config.native_candidate_file ~f:(fun file ->
                 match Candidate.read (In_channel.read_all file) with
                 | Ok kv -> Some kv
                 | Error msg ->
                     prerr_endline
                       (sprintf "PQE native: candidate file %s ignored: %s"
                          file msg);
                     None
                 | exception exn_ when not (Timer.is_async exn_) ->
                     prerr_endline
                       (sprintf "PQE native: candidate file %s ignored: %s"
                          file (Exn.to_string exn_));
                     None))
        in
        let candidate () =
          (* a keyed file's canonical names, renamed to this call's when the
             key is this call's; [None] when the file is for another call *)
          let for_this_call = function
            | None, values -> Some values
            | Some key, values ->
                let key', renaming = Lazy.force call_key in
                if not (String.equal key key') then None
                else
                  Some
                    (List.filter_map values ~f:(fun (c, q) ->
                         List.Assoc.find renaming ~equal:String.equal c
                         |> Option.map ~f:(fun n -> (n, q))))
          in
          match Option.bind (Lazy.force candidate_values) ~f:for_this_call with
          | None ->
              if Option.is_some config.native_candidate_file then (
                ActCensus.note "pqe_native.candidate.other_call";
                Debug.print
                @@ lazy
                     (sprintf "PQE native candidate: for another call (this one %s)"
                        (fst (Lazy.force call_key))));
              None
          | Some values
            when not (List.exists values ~f:(fun (n, _) -> Set.mem unknowns n))
            ->
              ActCensus.note "pqe_native.candidate.not_covered";
              Debug.print
              @@ lazy "PQE native candidate: names none of this call's unknowns";
              None
          | Some values ->
              ActCensus.note "pqe_native.candidate.covered";
              let system, st =
                Native.encode ~degree:config.native_degree
                  ~infeasibility:config.native_infeasibility
                  ~int_tighten:config.native_int_tighten
                  ~linear_emptiness:config.native_linear_emptiness ~unknowns
                  ents
              in
              let all_affine =
                config.native_infeasibility && st.affine = st.cases
              in
              let goal = LogicOld.Formula.and_of (plain @ [ system ]) in
              (* an unknown the candidate does not name is 0, as in a model
                 that leaves it out; the check below decides either way *)
              let values, filled = Candidate.complete values unknowns in
              if filled > 0 then
                Debug.print
                @@ lazy
                     (sprintf
                        "PQE native candidate: %d of %d unknowns not given, \
                         taken as 0"
                        filled (Set.length unknowns));
              (* [sdp_certify ~where v]: every constraint certified at the
                 values [v] by [SdpCheck] (an unknown [v] does not name is
                 0, and an unknown of sort Int takes the integer [sol_of]
                 gives it); one line on stderr says how many were *)
              let sdp_certify ~where v =
                ActCensus.note "pqe_native.sdp.asked";
                if not (Sys_unix.file_exists_exn config.native_sdp_path) then (
                  ActCensus.note "pqe_native.sdp.no_csdp";
                  prerr_endline
                    (sprintf
                       "PQE native SDP (%s): skipped, no SDP solver at %s"
                       where config.native_sdp_path);
                  false)
                else
                  let t = now () in
                  let value x =
                    if not (Set.mem unknowns x) then None
                    else
                      let q =
                        Option.value ~default:Q.zero
                          (List.Assoc.find v ~equal:String.equal x)
                      in
                      Some
                        (if Set.mem int_names x then Q.of_bigint (Q.num q)
                         else q)
                  in
                  let stats = SdpCheck.new_stats () in
                  let n = List.length sdp_formulas in
                  let whys = ref [] in
                  let k =
                    List.count sdp_formulas ~f:(fun (_, phi) ->
                        match
                          SdpCheck.check_formula ~csdp:config.native_sdp_path
                            ~degree:config.native_degree ~sos:config.native_sos
                            ~putinar:config.native_putinar ~value stats phi
                        with
                        | SdpCheck.Certified -> true
                        | SdpCheck.Not_certified why ->
                            whys := why :: !whys;
                            false)
                  in
                  prerr_endline
                    (sprintf
                       "PQE native SDP (%s): %d of %d constraints certified; \
                        %s; %.2f s%s"
                       where k n
                       (SdpCheck.str_of_stats stats)
                       (now () -. t)
                       (match List.rev !whys with
                        | [] -> ""
                        | why :: _ -> "; first failure: " ^ why));
                  if k = n then ActCensus.note "pqe_native.sdp.certified_all";
                  k = n
              in
              List.find_map (Candidate.schedule values) ~f:(fun v ->
                  let t1 = now () in
                  let fixed =
                    try
                      Native.solve ~timeout:wall_ms ~unknowns:Set.Poly.empty
                        (Native.smtlib_of (Native.fix_unknowns v goal))
                    with exn_ when not (Timer.is_async exn_) ->
                      `Unknown (Exn.to_string exn_)
                  in
                  let t2 = now () in
                  let ask, fixed_str =
                    match fixed with
                    | `Sat _ -> (true, "sat")
                    | `Unsat -> (not all_affine, "unsat")
                    | `Unknown why -> (true, "unknown (" ^ why ^ ")")
                  in
                  let rational_v =
                    List.map v ~f:(fun (x, q) -> (x, Native.Rat q))
                  in
                  let sol = sol_of rational_v in
                  let undecided_before = !undecided in
                  let ok = ask && valid ~where:"candidate" sol in
                  let undecided_now = !undecided > undecided_before in
                  (* With [native_sos] or [native_putinar], when the values
                     are valid and the fixed system above has no model, they
                     are asked of
                     the system with the sum-of-squares addends and the
                     Putinar multipliers of the last stages (their models
                     include the plain system's).  Diagnostic only: it says
                     whether the richer certificate space expresses a
                     certificate at values already proved, and decides nothing
                     (the answer is the [valid] above); its own call is
                     bounded by two minutes, which bounds how long it delays
                     the answer but does not keep it from delaying it. *)
                  (* With [native_sdp]: values whose [valid] check above was
                     undecided are answered when every constraint is
                     certified at them by an exact rational certificate
                     ([SdpCheck]), a proof of validity for every model;
                     values [valid] refuted are never asked *)
                  let ok =
                    ok
                    || ask && config.native_sdp && undecided_now
                       && sdp_certify ~where:"candidate, undecided" v
                  in
                  if ok && undecided_now then
                    ActCensus.note "pqe_native.sdp.promoted";
                  (* Both diagnostics below are gated by
                     [native_candidate_diagnostic] (off by default): they run
                     after the answer is decided and before it is returned,
                     so each holds back a checked answer for as long as it
                     takes (the Z3 one up to its two-minute bound) while
                     deciding nothing.  The promotion above is not gated. *)
                  (match fixed with
                   | `Sat _ -> ()
                   | `Unsat | `Unknown _
                     when not config.native_candidate_diagnostic ->
                       if
                         ok
                         && ((config.native_sdp && not undecided_now)
                            || config.native_sos || config.native_putinar >= 2)
                       then ActCensus.note "pqe_native.candidate.diagnostic_off"
                   | `Unsat | `Unknown _ ->
                       if ok && config.native_sdp && not undecided_now then
                         (* in place of the Z3 diagnostic below: whether the
                            exact SDP certificate covers values already
                            proved; decides nothing *)
                         ignore
                           (sdp_certify ~where:"candidate, diagnostic" v
                             : bool)
                       else if ok && (config.native_sos || config.native_putinar >= 2)
                       then (
                         let t = now () in
                         let rich, _ =
                           Native.encode ~degree:config.native_degree
                             ~infeasibility:config.native_infeasibility
                             ~sos:config.native_sos
                             ~putinar:config.native_putinar
                             ~int_tighten:config.native_int_tighten
                             ~linear_emptiness:config.native_linear_emptiness
                             ~unknowns ents
                         in
                         let r =
                           try
                             Native.solve
                               ~timeout:
                                 (Some
                                    (Option.value_map wall_ms ~default:120_000
                                       ~f:(Int.min 120_000)))
                               ~unknowns:Set.Poly.empty
                               (Native.smtlib_of
                                  (Native.fix_unknowns v
                                     (LogicOld.Formula.and_of
                                        (plain @ [ rich ]))))
                           with exn_ when not (Timer.is_async exn_) ->
                             `Unknown (Exn.to_string exn_)
                         in
                         prerr_endline
                           (sprintf
                              "PQE native candidate: fixed system with sos=%b \
                               putinar=%d: %.2f s: %s"
                              config.native_sos config.native_putinar
                              (now () -. t)
                              (match r with
                               | `Sat _ -> "sat"
                               | `Unsat -> "unsat"
                               | `Unknown why -> "unknown (" ^ why ^ ")"))));
                  Debug.print
                  @@ lazy
                       (sprintf
                          "PQE native candidate: max denominator %s; fixed \
                           system %.2f s: %s; check %.2f s: %s"
                          (Z.to_string
                             (List.fold v ~init:Z.one ~f:(fun m (_, q) ->
                                  Z.max m (Q.den q))))
                          (t2 -. t1) fixed_str (now () -. t2)
                          (if not ask then "not asked"
                           else if ok then "valid"
                           else "FAILED"));
                  if ok then (
                    ActCensus.note "pqe_native.candidate.answered";
                    checked_values := Some rational_v;
                    Some sol)
                  else None)
        in
        (* [native_sample_refuter]: [true] when finitely many instances of
           the system were found jointly unsatisfiable ([Samples.refute]),
           which shows the system has no solution over the declared sorts,
           and then the call is [refuted].  Asked only after the encoding
           gave no checked model ([outcome] below).  Assumes: no stage has
           answered and the encoding did not already refute the system.
           Guarantees: on [true], [refuted] and [account] say so; on [false],
           nothing of the call's answer or evidence changes but
           [refuter_said] *)
        let refuter_said =
          ref (if config.native_sample_refuter then "not asked" else "off")
        in
        let sample_refuted () =
          config.native_sample_refuter
          &&
          let old_env =
            List.map ~f:(fun (x, s) -> (x, ExtTerm.to_old_sort s))
          in
          let sample_ents =
            List.filter_map formulas ~f:(fun (usenv, phi) ->
                if Map.is_empty usenv then None
                else
                  Some
                    {
                      Samples.universals = old_env (Map.Poly.to_alist usenv);
                      body = phi;
                    })
          in
          (* [native_sample_gate]: decided from the shape alone, before the
             refuter asks anything; a declined call goes on as without the
             refuter.  One line per call says which way and why *)
          let gate_asks =
            (not config.native_sample_gate)
            ||
            match
              Samples.gate ~unknowns:(Map.key_set esenv) sample_ents
            with
            | `Ask why ->
                ActCensus.note "pqe_native.samples.gate_asked";
                Debug.print @@ lazy ("PQE samples gate: asked: " ^ why);
                true
            | `Decline why ->
                ActCensus.note "pqe_native.samples.gate_declined";
                Debug.print @@ lazy ("PQE samples gate: declined: " ^ why);
                false
          in
          gate_asks
          &&
          (ActCensus.note "pqe_native.samples.asked";
           let refuter_t0 = now () in
           match
             Samples.refute ~max_rounds:config.native_sample_rounds
               ~max_conjuncts:config.native_sample_conjuncts
               ~check_timeout_ms:config.native_check_timeout_ms
               ~print:Debug.print ~fenv:(PCSP.Problem.fenv_of pqes)
               ~unknowns:(old_env (Map.Poly.to_alist esenv))
               ~plain:
                 (List.filter_map formulas ~f:(fun (usenv, phi) ->
                      if Map.is_empty usenv then Some phi else None))
               sample_ents
           with
           | Samples.Refuted { rounds; points = n; core } ->
               ActCensus.note "pqe_native.samples.refuted";
               refuter_said :=
                 sprintf "refuted in %.2f s (%d round(s), %d point(s))"
                   (now () -. refuter_t0) rounds n;
               refuted := true;
               account :=
                 sprintf
                   "refuted by finite instantiation: %d point(s) in %d \
                    round(s), a confirmed unsatisfiable core of %d \
                    conjunct(s); no certificate of any degree exists"
                   n rounds (List.length core);
               true
           | Samples.Open { rounds; points = n; reason } ->
               ActCensus.note "pqe_native.samples.open";
               refuter_said :=
                 sprintf "open in %.2f s (%d round(s), %d point(s): %s)"
                   (now () -. refuter_t0) rounds n reason;
               false)
        in
        (* The order of a call: the candidate file's vectors, then the
           encoding's stages, then (with [native_sample_refuter]) the
           refuter, asked only when the encoding gave no checked model and
           did not refute the system itself.  Contract: the answer is the
           encoding's -- a [sat] only for values checked against every
           constraint -- and the refuter can add nothing but the [refuted]
           flag.  Why this order changes no answer the refuter-first order
           gave: a system the refuter refutes has no solution over the
           declared sorts, so no stage can give a checked model of it and
           each stage answers [unsat], [unknown] or nothing; asked first, the
           refuter only skipped those stages.  Why the encoding goes first:
           on calls the encoding decides, it decided most within a second,
           while the refuter on the same calls could spend its whole round
           and size bounds without deciding (measured: one input's open
           calls spent minutes in the refuter where the encoding decided
           each within seconds).  What moves is time only: a call whose
           encoding runs out of the call's time no longer reaches the
           refuter, so a refutation the refuter found behind such an
           encoding is lost.  A system the encoding cannot read goes to the
           refuter too, so a refutation of it is kept *)
        let encoding () =
          match policy with
          | Before_first -> (
              match fixed () with
              | Some sol ->
                  Option.iter shadow ~f:(fun (s, _, _) ->
                      if s.following then (
                        s.following <- false;
                        ActCensus.note "pqe_native.fixmult.shadow_diverged"));
                  Some sol
              | None -> (
                  match shadow with
                  | Some (({ role = Shadow { leader_pid }; _ } as s), k, digest)
                    when follows s -> (
                      match shadow_read s ~leader_pid k digest with
                      | Some (Some values) ->
                          Some
                            (sol_of
                               (List.map values ~f:(fun (x, q) ->
                                    (x, Native.Rat q))))
                      | Some None -> None
                      | None -> staged ())
                  | _ -> staged ()))
          | Off | After_first -> staged ()
        in
        let outcome () =
          match candidate () with
          | Some sol -> Some sol
          | None -> (
              match encoding () with
              | Some sol -> Some sol
              | None ->
                  if config.native_sample_refuter && !refuted then
                    refuter_said := "not asked (the encoding refuted the system)"
                  else ignore (sample_refuted () : bool);
                  None
              | exception Native.Unreadable _
                when (not !refuted) && sample_refuted () ->
                  None)
        in
        (* the leader records every call's outcome, a raised one with a
           digest no call has, so that the shadow computes it itself *)
        let outcome () =
          match shadow with
          | Some (({ role = Leader; _ } as s), k, digest) -> (
              match outcome () with
              | answer ->
                  shadow_write s k
                    (match (answer, !checked_values) with
                    | None, _ -> { digest; values = None }
                    | Some _, Some values when not (has_algebraic values) ->
                        {
                          digest;
                          values =
                            Some
                              (List.map values ~f:(fun (x, v) ->
                                   (x, Native.approx v)));
                        }
                    (* an algebraic model is not marshalled: the shadow
                       computes the call itself *)
                    | Some _, Some _ -> { digest = ""; values = None }
                    | Some _, None -> { digest = ""; values = None });
                  answer
              | exception exn_ ->
                  shadow_write s k { digest = ""; values = None };
                  raise exn_)
          | _ -> outcome ()
        in
        let evidence () =
          {
            refuted = !refuted;
            account = !account;
            points = List.rev !points;
            undecided = !undecided;
          }
        in
        (* the line closing a copied call: its answer, its time, and what
           the refuter did.  Printed on every exit of the call, a raised one
           included, unless the termination signal's hook has already printed
           it; the call leaves the open list first *)
        let ended what =
          Option.iter copy_name ~f:(fun name ->
              let still_open = ref false in
              update_open_native_calls (fun calls ->
                  still_open :=
                    List.exists calls ~f:(fun (n, _, _) -> String.equal n name);
                  List.filter calls ~f:(fun (n, _, _) ->
                      not (String.equal n name)));
              if !still_open then
                print_native_call_end name what (now () -. call_t0)
                  !refuter_said)
        in
        (* a copied call is open from here until its closing line ([ended]
           below, or the termination signal's hook); the preparation above
           runs before, so a call stopped there prints no closing line *)
        Option.iter copy_name ~f:(fun name ->
            Lazy.force open_native_calls_hook;
            update_open_native_calls (fun calls ->
                (name, call_t0, refuter_said) :: calls));
        match outcome () with
        | exception Native.Unreadable msg ->
            ended "unreadable";
            Or_error.errorf "PQE native: cannot read this problem: %s" msg
        (* a call stopped from outside (an enclosing budget's timeout, a
           break) or by an error of its own: the closing line says so and
           the exception goes on unchanged *)
        | exception exn_ ->
            ended
              (if Timer.is_async exn_ then
                 "stopped by " ^ String.prefix (Exn.to_string exn_) 80
               else "raised " ^ String.prefix (Exn.to_string exn_) 80);
            raise exn_
        | Some sol ->
            ended "sat";
            Ok (PCSP.Problem.Sat sol, true, evidence ())
        | None ->
            ended (if !refuted then "unknown (refuted)" else "unknown");
            Ok (PCSP.Problem.Unknown, !refuted, evidence ()))

  (* [solve_native]: [solve_native_classified] read as the answer every
     caller inside the tool takes: [sat] or [unknown], never [unsat] (a
     caller that turns a missing certificate into a verdict of its own would
     otherwise need the completeness premises too) *)
  let solve_native ?objective ~timeout pqes =
    Or_error.map (solve_native_classified ?objective ~timeout pqes)
      ~f:(fun (s, _, _) -> s)

  (* [solve_native] that keeps the evidence ([evidence]); the same call *)
  let solve_native_evidence ?objective ~timeout pqes =
    Or_error.map (solve_native_classified ?objective ~timeout pqes)
      ~f:(fun (s, _, ev) -> (s, ev))

  (* [solve_with ~native ~timeout ~print_sol pqes]: [solve] with the backend
     read from [native] ([`Native], [`Then_external] or [`External]) rather
     than from the configuration, so that [Native_then_external] can ask the
     external path itself *)
  let rec solve_with ?objective ~native ~timeout ~print_sol pqes =
    match non_real_unknowns pqes with
    | _ :: _ as unknowns ->
        Or_error.error_string
        @@ sprintf
             "PolyQEnt solves polynomial quantified entailments whose \
              unknowns are real-valued template coefficients, but this \
              problem has %d unknown(s) of another sort, such as a predicate: \
              %s.  Use PCSat."
             (List.length unknowns)
             (String.concat ~sep:", " (List.rev_map unknowns ~f:Ident.name_of_tvar))
    | [] when (match native with `Native -> true | `Then_external | `External -> false) ->
        Or_error.map (solve_native ?objective ~timeout pqes) ~f:(fun sol ->
            if print_sol then
              print_endline (PCSP.Problem.str_of_sol_with_witness sol);
            sol)
    (* the native encoding first; anything but a [sat] (which it gives only
       for values checked against every constraint) passes the same query to
       PolyQEnt with what is left of the budget.  The answers are the union of
       the two backends' (an [unknown] or an error of one is never kept over
       the other's [sat]); the time is the native call's alone whenever it
       answers *)
    | [] when (match native with `Then_external -> true | `Native | `External -> false) -> (
        let t0 = Core_unix.gettimeofday () in
        match solve_native ?objective ~timeout pqes with
        | Ok (PCSP.Problem.Sat _ as sol) ->
            if print_sol then
              print_endline (PCSP.Problem.str_of_sol_with_witness sol);
            Ok sol
        | res ->
            let spent_ms =
              Float.iround_up_exn ((Core_unix.gettimeofday () -. t0) *. 1000.)
            in
            Debug.print
            @@ lazy
                 (sprintf "PQE native gave %s after %d ms: asking PolyQEnt"
                    (match res with
                    | Ok sol -> PCSP.Problem.str_of_solution sol
                    | Error e -> "an error (" ^ Error.to_string_hum e ^ ")")
                    spent_ms);
            let timeout =
              Option.map
                (match timeout with Some _ -> timeout | None -> config.timeout_ms)
                ~f:(fun ms -> Int.max 1 (ms - spent_ms))
            in
            solve_with ~native:`External ~print_sol ~timeout pqes)
    (* PolyQEnt declares every unknown it writes as a real, so a value it
       finds for an unknown of sort Int need not be an integer, and nothing
       on this path checks one: such a problem is not handed to it *)
    | [] when not (List.is_empty (int_unknowns pqes)) ->
        prerr_endline
          (sprintf
             "PolyQEnt reads every unknown as a real; this problem has \
              unknown(s) of sort Int (%s), so it is not asked: unknown"
             (String.concat ~sep:", "
                (List.map (int_unknowns pqes) ~f:Ident.name_of_tvar)));
        if print_sol then
          print_endline (PCSP.Problem.str_of_solution PCSP.Problem.Unknown);
        Ok PCSP.Problem.Unknown
    | [] ->
    (* the fields of PolyQEnt's own configuration, copied into each call's
       configuration below; an unreadable one is refused before anything runs *)
    match
      match config.config_path with
      | None -> Ok []
      | Some config_path -> (
        match Yojson.Safe.from_file config_path with
        | `Assoc fields -> Ok fields
        | _ -> Or_error.errorf "PolyQEnt configuration %s is not a JSON object" config_path
        | exception (Sys_error msg | Yojson.Json_error msg) ->
            Or_error.errorf "PolyQEnt configuration cannot be read: %s" msg)
    with
    | Error _ as e -> e
    | Ok config_fields ->
    (* the Z3 PolyQEnt is to run, as an absolute path (the link to it is made
       in the call's scratch directory); a configured one that is not there
       is refused, rather than leaving PolyQEnt to whatever [z3] [PATH]
       holds *)
    match
      match config.z3_path with
      | None -> Ok None
      | Some z3 when Sys_unix.file_exists_exn z3 ->
          Ok
            (Some
               (if Filename.is_relative z3 then
                  Filename.concat (Sys_unix.getcwd ()) z3
                else z3))
      | Some z3 ->
          Or_error.errorf
            "the Z3 executable PolyQEnt is configured to run (z3_path %s) is \
             not there: link one there (the Z3 executable of the release \
             CoAR links, 5.1.0), or set z3_path to null to let PolyQEnt run \
             the first z3 on PATH"
            z3
    with
    | Error _ as e -> e
    | Ok z3_exe ->
    match unprintable_universal pqes with
    | Some (x, sort) ->
        Or_error.errorf
          "PolyQEnt cannot read this problem: the universally quantified %s \
           has sort %s, and PolyQEnt declares only Int and Real variables (a \
           min or max left in a constraint is one such variable)"
          (Ident.name_of_tvar x)
          (LogicOld.Term.str_of_sort (ExtTerm.to_old_sort sort))
    | None ->
    match
      List.find_map (Set.to_list (PCSP.Problem.formulas_of pqes))
        ~f:(fun (usenv, c) ->
          Result.error
          @@ divisions_by_constants
          @@ Logic.ExtTerm.to_old_fml (PCSP.Problem.senv_of pqes) usenv c)
    with
    | Some d ->
        Or_error.errorf
          "PolyQEnt cannot read this problem: it takes a division only \
           between two numerals, and %s divides by a term that is not a \
           non-zero constant"
          (LogicOld.Term.str_of d)
    | None ->
    if false then (
      Debug.print @@ lazy (PCSP.Problem.str_of pqes);
      Debug.print @@ lazy "");
    (* output generated PQEs, and the inverse of the renaming they were printed
       under, by which a name in PolyQEnt's model is read back *)
    let s, model_name = polyqent_text pqes in
    (* why PolyQEnt gave no answer, for the error message: a non-zero exit
       (its own parse error on a non-polynomial term is the usual case) or no
       output at all *)
    let failure_reason = ref "" in
    let res =
      (* the query file is this call's alone (it is in this call's scratch
         directory) and nothing reads it once PolyQEnt has answered, so it is
         removed on every exit, an exception or a timeout included.  A failing
         run's query is printed under [verbose] instead of being kept. *)
      with_scratch (fun dir ->
          let filename = Filename.concat dir "query.smt2" in
          Out_channel.with_file filename ~f:(fun channel ->
              Format.fprintf (Format.formatter_of_out_channel channel) "%s@." s);
          (* the copy is named by process and call, so calls never share one;
             it is the same text PolyQEnt is given *)
          Option.iter config.query_copy_dir ~f:(fun copy_dir ->
              let copy =
                Filename.concat copy_dir
                  (sprintf "query_p%d_%d.smt2"
                     (Pid.to_int @@ Core_unix.getpid ())
                     (Atomic.fetch_and_add query_copies 1))
              in
              Out_channel.write_all copy ~data:(s ^ "\n");
              prerr_endline ("PolyQEnt query copied to " ^ copy));
          (* PolyQEnt writes the polynomial system it derives to its
             [output_path] and hands that file to its solver, and it fills a
             missing [output_path] with one fixed name in the working
             directory, so two runs at once from one directory read each
             other's system.  Each call therefore passes a copy of the
             configuration whose [output_path] is in the call's scratch
             directory; the copy and the system go with it. *)
          let system_file = Filename.concat dir "system.smt2" in
          let config_file = Filename.concat dir "config.json" in
          (Yojson.Safe.to_file config_file
           @@ `Assoc
                (List.filter config_fields ~f:(fun (k, _) ->
                     not (String.equal k "output_path"))
                @ [ ("output_path", `String system_file) ]));
          (* PolyQEnt d9a87b83d406c21e904467c3a0549ed5e1e89b0d *)
          let wall_ms =
            match timeout with Some _ -> timeout | None -> config.timeout_ms
          in
          (* PolyQEnt runs the first [z3] on [PATH] (its own bundled copy only
             when there is none) and passes it no limit.  Left to [PATH], the
             solver, and with it the time of a call, depends on how the
             caller's shell was set up: Z3 releases differ by a factor of
             fifty or more on PolyQEnt's nonlinear systems, in both
             directions (an unsatisfiable Handelman system of an almost-sure
             termination query is refuted in about 1 s by Z3 4.12.0 and in
             about 68 s by 5.1.0, while another query's system is answered in
             about 1 s by 5.1.0 and not within 150 s by 4.12.0), so the same
             run took 3 s in one shell and over 70 s in another.  With
             [z3_path] the call's own [bin] directory holds a link [z3] to that
             executable and comes first on the [PATH] PolyQEnt sees, so every
             environment runs the same solver.

             The [z3] there is not the executable itself but a script that
             runs it and joins the lines of each entry of its [(get-value
             ...)] answer into one.  PolyQEnt reads that answer one line per
             unknown (it drops the line's first and last character and splits
             off the name), but Z3 breaks a long value over several lines --
             [(c (/ N] on one and [D))] on the next once a numeral has more
             than about eighty digits -- so PolyQEnt reported [(/ N.] with the
             denominator lost, which cannot be read back, and an unknown whose
             name sat alone on its line ([(c] followed by its value) would
             have been left out of the model.  The script prints a line break
             only where the parentheses opened since the last one are back
             at depth one or less, i.e. after a complete entry of the answer's
             outer list (or a [sat]/[unsat] line), which is the layout
             PolyQEnt expects.  Parentheses inside a string literal (only
             in an [(error "...")] line, after which PolyQEnt answers
             unknown) can merge later lines, which changes nothing then. *)
          (* PolyQEnt's launcher runs the first [python3] on [PATH], and its
             modules (pysmt among them) are installed only in its own
             virtual environment, not in the system Python: a caller whose
             shell did not put that environment first failed with "No module
             named 'pysmt'" although the tool was installed.  So the
             environment's [bin] goes on the [PATH] PolyQEnt sees, after the
             z3 directory below: the one beside the executable
             ([<dir of path>/.venv]) or, failing that, the working
             directory's [.venv]; when neither holds a [python3], [PATH] is
             left as the caller set it. *)
          let venv_bin =
            List.find
              [
                Filename.concat (Filename.dirname config.path) ".venv/bin";
                Filename.concat (Sys_unix.getcwd ()) ".venv/bin";
              ]
              ~f:(fun bin ->
                Sys_unix.file_exists_exn (Filename.concat bin "python3"))
            |> Option.map ~f:(fun bin ->
                   if Filename.is_relative bin then
                     Filename.concat (Sys_unix.getcwd ()) bin
                   else bin)
          in
          let path_dirs =
            match z3_exe with
            | None -> Option.to_list venv_bin
            | Some z3 ->
                let bin = Filename.concat dir "bin" in
                Core_unix.mkdir bin;
                let shim = Filename.concat bin "z3" in
                Out_channel.write_all shim
                  ~data:
                    (sprintf
                       "#!/bin/sh\n\
                        %s \"$@\" 2>&1 | awk '{ b = (b == \"\" ? $0 : b \" \" \
                        $0); o = gsub(/\\(/, \"(\"); c = gsub(/\\)/, \")\"); d \
                        += o - c; if (d <= 1) { print b; b = \"\" } } END { if \
                        (b != \"\") print b }'\n"
                       (Filename.quote z3));
                Core_unix.chmod shim ~perm:0o755;
                bin :: Option.to_list venv_bin
          in
          let path_prefix =
            match path_dirs with
            | [] -> ""
            | dirs ->
                sprintf "PATH=%s:\"$PATH\" "
                  (String.concat ~sep:":" (List.map dirs ~f:Filename.quote))
          in
          let cmd =
            path_prefix
            ^ (match wall_ms with
              | None -> ""
              | Some timeout -> sprintf "timeout %f " (float_of_int timeout /. 1000.))
            ^ Filename.quote config.path ^ " " ^ Filename.quote filename
            ^ " " ^ Filename.quote config_file
          in
          (* [budget_spent status]: the call was stopped by the wall-clock
             budget above ([timeout] exits 124) rather than failing.  A budget
             that runs out is not an answer about the system, so it is
             reported as the [unknown] verdict, never as an error. *)
          let budget_spent = function
            | Error (`Exit_non_zero 124) -> Option.is_some wall_ms
            | _ -> false
          in
          let (s0, ss1), status =
            (* in a process group of its own, so that every process of the
               run is stopped with it ([live_groups]) *)
            read_in_group cmd ~f:(fun cin ->
              let s0 =
                ignore (In_channel.input_line cin);
                In_channel.input_line cin
              in
              let ss1 =
                ignore (In_channel.input_line cin);
                let rec loop acc =
                  match In_channel.input_line cin with
                  | None -> acc
                  | Some s -> loop (s :: acc)
                in
                List.rev @@ loop []
              in
              (s0, ss1))
          in
          match (status, s0) with
          | (Error _ as st), _ when budget_spent st ->
              Debug.print
              @@ lazy
                   (sprintf "PolyQEnt stopped by its budget (%s): unknown"
                      (Core_unix.Exit_or_signal.to_string_hum st));
              Some None
          | Error err, _ ->
              Debug.print
              @@ lazy (Core_unix.Exit_or_signal.to_string_hum (Error err));
              Debug.print @@ lazy "Error";
              Debug.print @@ lazy (sprintf "the query PolyQEnt failed on:\n%s" s);
              failure_reason :=
                sprintf "PolyQEnt %s (the query is printed under verbose)"
                  (Core_unix.Exit_or_signal.to_string_hum (Error err));
              None
          | Ok _, Some "The system is sat" ->
              let ss =
                let rec loop acc = function
                  | [] -> if String.(acc = "") then [] else [ acc ]
                  | s :: ss ->
                      if String.contains s ':' then
                        if String.(acc = "") then loop s ss else acc :: loop s ss
                      else loop (acc ^ s) ss
                in
                loop "" ss1
              in
              Some (Some ss)
          | Ok _, Some "The system is unsat" -> Some None
          (* PolyQEnt could not decide the system.  Reported as the [unknown]
             verdict, the same as its [unsat] just above (which is also not a
             conclusion about the entailment): turning it into an exception made
             the tool print a backtrace where it had an answer to give. *)
          | Ok _, Some "The system is unknown" -> Some None
          (* any other verdict line is an answer this wrapper cannot read:
             [unknown], with the line under [verbose], as for a model that
             cannot be read below *)
          | Ok _, Some line ->
              Debug.print
              @@ lazy
                   (sprintf "PolyQEnt answered %S, which is not a verdict: unknown"
                      line);
              Some None
          | Ok _, None ->
              failure_reason := "PolyQEnt printed no answer";
              None
      )
    in
    let open Or_error in
    (match res with
      | None ->
          Or_error.error_string
          @@ sprintf "PQE solving failed: %s" !failure_reason
      | Some (Some ss) -> (
          Debug.print @@ lazy "satisfiable";
          (* [read_value v r]: the real number PolyQEnt printed as [r] for the
             unknown [v].  Raises when [r] is not a closed SMT-LIB real term
             (a truncated or mangled value). *)
          let read_value r =
            let r =
              Typeinf.typeinf_term
                ~print:(fun _ -> ())
                ~sort_opt:(Some LogicOld.T_real.SReal)
                ~default:(Some LogicOld.T_real.SReal (*ToDo*))
              @@ SMT.Smtlib2.of_term ~print:Debug.print ~inline:true
                   SMT.Problem.
                     {
                       decl_reading = SMT.Problem.Synthesize;
                       lifted_universals = Map.Poly.empty;
                       candidates = Map.Poly.empty;
                       uni_sort = Set.Poly.empty;
                       uni_senv = Map.Poly.empty;
                       exi_senv = Map.Poly.empty;
                       dep_map = Map.Poly.empty;
                       kind_map = Map.Poly.empty;
                       fenv = Map.Poly.empty;
                       dtenv = Map.Poly.empty;
                     }
              @@ SMT.Parser.sexp SMT.Lexer.token
              @@ Lexing.from_string r
            in
            match Evaluator.eval_term r with
            | Value.Real r -> ExtTerm.mk_real r
            | _ -> failwith ("not a real number: " ^ LogicOld.Term.str_of r)
          in
          (* An answer that cannot be read back is no answer: it is reported
             as the [unknown] verdict with the reason under [verbose], never
             as an exception, which would end the caller's whole run where an
             [unknown] lets it go on (another template, another engine). *)
          match
            List.map ss ~f:(fun s ->
                match String.split s ~on:':' with
                | [ v; r ] -> (model_name v, read_value r)
                | _ -> failwith ("not of the form name: value: " ^ s))
          with
          | model -> (
              match Map.Poly.of_alist model with
              | `Ok model -> Ok (PCSP.Problem.Sat model)
              | `Duplicate_key x ->
                  Debug.print
                  @@ lazy
                       (sprintf
                          "PolyQEnt's model gives %s twice: unknown"
                          (Ident.name_of_tvar x));
                  Ok PCSP.Problem.Unknown)
          | exception exn_ when not (Timer.is_async exn_) ->
              Debug.print
              @@ lazy
                   (sprintf
                      "PolyQEnt's model cannot be read (%s): unknown; its \
                       lines were:\n%s"
                      (Exn.to_string exn_) (String.concat ~sep:"\n" ss));
              Ok PCSP.Problem.Unknown)
      | Some None ->
          (* We cannot conclude that PQEs is unsatisfiable, even though PolyQEnt reports unsat. *)
          Debug.print @@ lazy "unknown";
          Ok PCSP.Problem.Unknown)
    >>= fun sol ->
    if print_sol then print_endline (PCSP.Problem.str_of_sol_with_witness sol);
    Ok sol

  (* Every call is noted for the act census ([pqe.call_reached], once per
     process): a census of a switch acting inside the PQE solver can then
     tell a run that never called it from one whose calls gave the switch
     nothing to act on.  Answer-neutral: the note only prints. *)
  let solve ?(timeout = None) ?(print_sol = false) ?objective pqes =
    ActCensus.note "pqe.call_reached";
    solve_with ?objective
      ~native:
        (match config.backend with
        | Native -> `Native
        | Native_then_external -> `Then_external
        | External -> `External)
      ~timeout ~print_sol pqes

  (* the standalone reading: with [Native], a call whose last system was
     unsatisfiable while complete, or whose finitely many instances had no
     common solution ([native_sample_refuter]), is [Unsat]
     ([solve_native_classified]) *)
  let solve_standalone ?(timeout = None) pqes =
    match (config.backend, non_real_unknowns pqes) with
    | Native, [] ->
        ActCensus.note "pqe.call_reached";
        Or_error.map (solve_native_classified ~timeout pqes)
          ~f:(fun (sol, refuted, ev) ->
            match sol with
            | PCSP.Problem.Unknown when refuted ->
                (PCSP.Problem.Unsat None, ev.account)
            | _ -> (sol, ev.account))
    | _ -> Or_error.map (solve ~timeout pqes) ~f:(fun sol -> (sol, ""))

  (* [solve] keeping the native call's evidence: the arm of [solve_with] that
     [solve] takes for [Native] on a problem it asks (every unknown of sort
     Real or Int), with [solve_native_evidence] in place of [solve_native];
     every other configuration and problem goes through [solve] itself *)
  let solve_with_evidence ?(timeout = None) ?(print_sol = false) ?objective
      pqes =
    match (config.backend, non_real_unknowns pqes) with
    | Native, [] ->
        ActCensus.note "pqe.call_reached";
        Or_error.map (solve_native_evidence ?objective ~timeout pqes)
          ~f:(fun (sol, ev) ->
            if print_sol then
              print_endline (PCSP.Problem.str_of_sol_with_witness sol);
            (sol, Some ev))
    | _ ->
        Or_error.map (solve ~timeout ~print_sol ?objective pqes) ~f:(fun sol ->
            (sol, None))
end

let make (config : Config.t) =
  (module Make (struct
    let config = config
  end) : SolverType)
