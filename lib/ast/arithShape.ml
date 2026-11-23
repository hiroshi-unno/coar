(* Shapes of integer arithmetic that decide, before a solver is asked, which
   theory fragment a question lies in.

   A question in linear integer arithmetic (Presburger arithmetic) is
   decidable, and so is the elimination of a quantifier from it (Cooper's
   procedure; Z3's [qe] tactic implements a variant).  Once a product of two
   non-constant integer terms occurs, the question is in nonlinear integer
   arithmetic, whose satisfiability is undecidable (Matiyasevich, after
   Hilbert's tenth problem), and an existential over a variable that occurs
   in such a product has in general no quantifier-free equivalent at all
   ([exists r. x = r * r] defines the perfect squares, which no Boolean
   combination of polynomial constraints in [x] defines).  A solver given such
   a question runs an incomplete search that may not end, and its own budget
   is then the only bound -- a wall clock, so whether it ends depends on the
   load.  The tests below name the shape, so that a caller can decide from
   the formula what to ask instead. *)
open Core
open LogicOld

let is_constant t = Set.is_empty (Term.fvs_of t)

(* [nonlinear_int_term t]: [t] is an integer product of two non-constant
   factors, an integer division or remainder by a non-constant divisor, or an
   integer power of a non-constant base by anything but the exponents 0 and 1.
   Constant factors are recognised by having no free variable, so [(2 + 1) *
   x] is linear and [x * y] is not; a term over bound variables only counts
   as non-constant, which is what a quantified question needs. *)
let nonlinear_int_term = function
  | Term.FunApp (T_int.Mul, [ t1; t2 ], _) ->
      (not (is_constant t1)) && not (is_constant t2)
  | Term.FunApp ((T_int.Div _ | T_int.Rem _), [ _; t2 ], _) ->
      not (is_constant t2)
  | Term.FunApp (T_int.Power, [ t1; t2 ], _) -> (
      (not (is_constant t1))
      &&
      match t2 with
      | Term.FunApp (T_int.Int n, [], _) -> Z.(gt n one)
      | _ -> true)
  | _ -> false

(* the nonlinear integer terms of [phi] (see [nonlinear_int_term]) *)
let nonlinear_int_terms phi = Formula.filtered_terms_of phi ~f:nonlinear_int_term

let has_nonlinear_int phi = not (Set.is_empty (nonlinear_int_terms phi))

(* [nonlinear_in x phi]: the variable [x] occurs inside a nonlinear integer
   term of [phi], so [phi] is not linear in [x] whatever the other variables
   are fixed to; a nonlinear term over the other variables only is not
   counted (it is a constant once they are fixed). *)
let nonlinear_in x phi =
  Set.exists (nonlinear_int_terms phi) ~f:(fun t ->
      Set.mem (Term.fvs_of t) x)

(* Whether the two callers that decline a question of a nonlinear integer
   shape ask it instead, as they did before the shape test: [Z3interface]'s
   callers cannot reach these switches' owners, so they live here.  Both
   [false] by default (the shape test declines); a configuration sets one
   [true] for the whole process ([PCSat]'s [z3] block), and the census below
   sets both.
   - [ask_bound_questions]: predicate elimination's three shortcut questions
     about an unknown's bounds ([PvarEliminator.elim_pvars_with_lb_ub]).
   - [ask_result_qelim]: the quantifier elimination that turns a qualifier
     mentioning a functional unknown's integer result into a qualifier over
     its arguments ([Qual.extract_terms_from_quals]). *)
let census_ask =
  Option.is_some (Sys.getenv "COAR_NONLINEAR_GATE_ASK")

let ask_bound_questions = Atomic.make census_ask (* global-ok: a process-wide switch set once from configuration before solving *)
let ask_result_qelim = Atomic.make census_ask (* global-ok: as above *)

type policy = { ask_bound_questions : bool; ask_result_qelim : bool }

let policy_key : policy option Domain.DLS.key =
  Domain.DLS.new_key ~split_from_parent:Fn.id (fun () -> None)

let with_policy policy f =
  let saved = Domain.DLS.get policy_key in
  Domain.DLS.set policy_key (Some policy);
  Exn.protect ~f ~finally:(fun () -> Domain.DLS.set policy_key saved)

let current_policy () =
  match Domain.DLS.get policy_key with
  | Some policy -> policy
  | None ->
      {
        ask_bound_questions = Atomic.get ask_bound_questions;
        ask_result_qelim = Atomic.get ask_result_qelim;
      }

let asks_bound_questions () = (current_policy ()).ask_bound_questions
let asks_result_qelim () = (current_policy ()).ask_result_qelim

(* The census of the shape test (diagnostic; nothing is written unless the
   environment says so).  With [COAR_NONLINEAR_GATE_CENSUS=file], every
   question of a nonlinear integer shape that reaches one of the two callers
   appends lines to [file]: [declined] when the caller declined it, or
   [start] before and [end] (its outcome and wall-clock seconds) after when it
   was asked; a [start] with no [end] is a question the run's end cut short.
   A question of a linear shape that reaches either caller gets one [end]
   line under the site's name suffixed [-linear], so the census also shows
   the shortcuts and eliminations the test leaves alone.  Each line names the
   site, a key (process id and a counter), the outcome, the seconds, the
   formula's size and the input file of the run.  With
   [COAR_NONLINEAR_GATE_ASK] as well, both callers ask (see above), so the
   census reads what the questions the test declines would have answered. *)
module Census = struct
  let file = Sys.getenv "COAR_NONLINEAR_GATE_CENSUS"
  let count = Atomic.make 0 (* global-ok: a diagnostic counter *)
  let lock = Stdlib.Mutex.create ()

  let input =
    lazy
      (let argv = Sys.get_argv () in
       match
         Array.find (Array.rev argv) ~f:(fun a ->
             (not (String.is_prefix a ~prefix:"-"))
             && String.mem a '.' && not (String.is_suffix a ~suffix:".json"))
       with
       | Some a -> a
       | None -> "-")

  let write site key event outcome secs phi =
    match file with
    | None -> ()
    | Some file ->
        let line =
          sprintf "%s\t%s\t%s\t%s\t%.3f\t%d\t%s\n" site key event outcome secs
            (Formula.ast_size phi) (Lazy.force input)
        in
        Stdlib.Mutex.lock lock;
        (try
           Out_channel.with_file file ~append:true ~f:(fun oc ->
               Out_channel.output_string oc line)
         with exn_ when not (Common.Timer.is_async exn_) -> ());
        Stdlib.Mutex.unlock lock

  let key () =
    sprintf "%d.%d"
      (Pid.to_int (Core_unix.getpid ()))
      (Atomic.fetch_and_add count 1)

  let declined ~site phi =
    if Option.is_some file then write site (key ()) "declined" "-" 0. phi

  (* [asked ~site ~outcome phi f]: [f ()], with a [start] line before it and
     an [end] line naming [outcome] of its result after it *)
  let asked ~site ~outcome phi f =
    match file with
    | None -> f ()
    | Some _ ->
        let k = key () in
        write site k "start" "-" 0. phi;
        let t0 = Common.Clock.now_float () in
        let r = f () in
        let secs =
          Time_float.Span.to_sec (Time_float.diff (Common.Clock.now_float ()) t0)
        in
        write site k "end" (outcome r) secs phi;
        r

  (* [answered ~site ~outcome phi r]: one [end] line for a question of a
     linear shape the caller asked anyway, so that the census also counts
     the shortcuts and eliminations the test leaves alone; [r] returned *)
  let answered ~site ~outcome phi r =
    if Option.is_some file then write site (key ()) "end" (outcome r) 0. phi;
    r
end
