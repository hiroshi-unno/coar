(* The syntactic translation of a probabilistic program and a deterministic
   parity automaton into a QFL equation system with values in [0, 1].

   Programs:
     c ::= skip | x := e | x ~ uniform(a, b) | x ~ D(params) | {c1} [p] {c2}
         | event(a) | c1; c2 | if g then c1 else c2 | while g do c
   over real variables; [x ~ uniform(a, b)] draws [x] uniformly from [a, b];
   [x ~ D(params)] draws [x] from a distribution of [Moments]
   (the distributions of [Moments]);
   [{c1} [p] {c2}] runs [c1] with probability [p] (a constant) and [c2]
   otherwise; [event(a)] emits the letter [a], every other step is silent.

   The quantity.  For an automaton [A] with min-even priorities and initial
   state [q0], the value of the main function at a valuation [v] is the
   probability that the run of [c] from [v] is infinite, emits infinitely many
   events, and its event word is accepted by [A], plus the expected terminal
   reward [reward (q, m) v] of the runs that terminate, [q] being the automaton
   state after the last event.  A run with finitely many events but no
   termination contributes 0.

   The translation (trans[c] of the PLDI 2027 framework draft, with its
   restriction dep[c] to the indices that occur).  A continuation-passing
   translation over indices [k = (q, m)]: [q] the automaton state, [m] the
   least priority seen since the enclosing loop's body was last entered (a
   value in [1 .. d], [d] odd and larger than every priority of [A], [d]
   meaning "none yet").
     skip                 cont k
     x := e               cont k with x replaced by e
     x ~ uniform(a, b)    unif r. (cont k with x replaced by a + (b - a) r)
     x ~ D(params)        draw x ~ D(params). cont k
     {c1} [p] {c2}        p * trans c1 k cont + (1 - p) * trans c2 k cont
     event(a)             cont (q', min m (prio q'))   where q' = step q a
     c1; c2               trans c1 k (fun k' -> trans c2 k' cont)
     if g ...             if g then trans c1 k cont else trans c2 k cont
     while g do b (loop l)
                          X_{l,k}(vars), with the equation
       X_{l,(q,m)}(vars) =eta_m  if g then trans b (q, d) (fun k' -> X_{l,k'}(vars))
                                 else cont (q, m)
   where [eta_m] is mu for odd [m] and nu for even [m], and the equation's
   priority is [m].  A draw is the draft's [x <- mu], [int P_{q,m} mu(dx)]:
   it leaves the index alone, like the uniform draw, and its binder is the
   expectation the bound checker integrates by the distribution's moments.

   Two modes, both of the draft.  [Dep] (the default) generates equations only
   for the pairs (l, k) the translation reaches, which is the draft's dep[c].
   [Plain] generates one for every (l, q, m) in loops x Q x [1 .. d], the
   draft's first definition (trans[c] over all indices).  The system lists
   them by priority, lowest (outermost) first; equations of one priority have
   the same fixpoint and their order among themselves does not matter.

   Both modes give the main function the same value.  Let S be the variables
   of the [Dep] system (Main and the reached (l, k)).  S is closed under
   reference: a right-hand side refers to X_{l,k'} only through [app l k'],
   which every generating site precedes by [ensure k'], so every variable a
   member of S mentions is in S.  The [Plain] system is the [Dep] system with
   more equations interleaved by priority, none of them in S.  For a
   hierarchical system E (outermost first) and a set S closed under reference,
   the solution of E restricted to S equals that of E|S (E's equations of S,
   in E's order), at every environment rho; by induction on E, with the
   standard semantics [[(X =eta f) E']]rho = [[E']](rho[X := v*]),
   v* = eta(fun v -> f([[E']](rho[X := v]))):
   - X not in S: by induction [[E']](rho[X := v*]) agrees on S with
     [[E'|S]](rho[X := v*]), and E'|S does not mention X (S is closed and X
     is not in S), so that is [[E'|S]]rho = [[E|S]]rho on S;
   - X in S: f mentions only S, so f([[E']](rho[X := v])) = f([[E'|S]](rho[X
     := v])) by induction, hence v* is the same for E and E|S, and the rest
     follows by induction.
   The [Plain] system restricted to S is the [Dep] system up to the order of
   equations within one priority, which does not matter.  So the extra
   equations are unreachable from the main formula and change no value; they
   only make the system larger, which is what the draft's question "does dep
   give smaller systems" measures.

   Correctness is the draft's conjecture (the value equals the product's
   acceptance probability); it is an open obligation there and here.  The
   translation inlines continuations, so code after a conditional is copied
   into both branches; equations exist only at loops. *)
open Core
open Common.Ext
open Ast
open Ast.LogicOld

type stmt =
  | Skip
  | Assign of Ident.tvar * Term.t
  | Uniform of Ident.tvar * Term.t * Term.t
  | Sample of Ident.tvar * string * Term.t list * Sort.t
      (** [Sample (x, dist, params, sort)]: [x] drawn from [dist(params)], a
          distribution [Moments.mk] knows, [sort] the sort of [x] *)
  | Choice of Term.t * stmt * stmt
  | Event of string
  | Seq of stmt * stmt
  | If of Formula.t * stmt * stmt
  | While of Formula.t * stmt

type mode = Dep | Plain

let mode_of_string = function
  | "dep" -> Some Dep
  | "plain" -> Some Plain
  | _ -> None

let string_of_mode = function Dep -> "dep" | Plain -> "plain"

type t = {
  preds : Pred.t list;
  main : Ident.tvar;  (** the function whose value is the quantity *)
  vars : sort_env_list;
  equations_by_priority : (int * int) list;  (** (priority, count) *)
}

let rec events_of = function
  | Event a -> [ a ]
  | Skip | Assign _ | Uniform _ | Sample _ -> []
  | Choice (_, a, b) | Seq (a, b) | If (_, a, b) -> events_of a @ events_of b
  | While (_, b) -> events_of b

let translate ?(reward = fun _ -> T_real.rzero ()) ?(mode = Dep)
    ~(vars : sort_env_list) (dpa : OmegaAutomata.Dpa.t) (c : stmt) : t =
  OmegaAutomata.Dpa.check_events dpa (events_of c);
  let d =
    let p = OmegaAutomata.Dpa.max_priority dpa + 1 in
    if p % 2 = 1 then p else p + 1
  in
  let args = List.map vars ~f:(fun (x, s) -> Term.mk_var x s) in
  let sorts = List.map vars ~f:snd in
  let taken =
    let names = Set.Poly.of_list (List.map vars ~f:fst) in
    fun v -> Set.mem names v
  in
  let name l (q, m) = Ident.Tvar (sprintf "X_l%d_q%d_m%d" l q m) in
  let app l k = Term.mk_fvar_app (name l k) sorts T_real.SReal args in
  let generated = Hashtbl.Poly.create () in
  let equations = ref [] in
  let next_loop = ref 0 in
  (* loop ids are assigned at the first visit of each occurrence; the AST is
     annotated once so that revisits (same loop, other index) reuse the id *)
  let rec annotate = function
    | (Skip | Assign _ | Uniform _ | Sample _ | Event _) as c -> `S c
    | Choice (p, a, b) -> `Choice (p, annotate a, annotate b)
    | Seq (a, b) -> `Seq (annotate a, annotate b)
    | If (g, a, b) -> `If (g, annotate a, annotate b)
    | While (g, b) ->
        let id = !next_loop in
        incr next_loop;
        `While (id, g, annotate b)
  in
  let subst x e t = Term.subst (Map.Poly.singleton x e) t in
  let rec trans c ((q, m) as k) cont =
    match c with
    | `S Skip -> cont k
    | `S (Assign (x, e)) -> subst x e (cont k)
    | `S (Uniform (x, a, b)) ->
        let r =
          Ident.mk_fresh_tvar_avoiding ~prefix:"r" ~taken:(fun v -> taken v) ()
        in
        let e =
          T_real.mk_radd a
            (T_real.mk_rmul (T_real.mk_rsub b a) (Term.mk_var r T_real.SReal))
        in
        Unif.mk r (subst x e (cont k))
    | `S (Sample (x, dist, params, sort)) ->
        (* [Moments.mk] binds [x] in the continuation, renamed apart *)
        Moments.mk ~sort dist params x (cont k)
    | `S (Event a) ->
        let q' = OmegaAutomata.Dpa.step dpa q a in
        cont (q', Int.min m dpa.priority.(q'))
    | `S (Choice _ | Seq _ | If _ | While _) -> assert false
    | `Choice (p, a, b) ->
        T_real.mk_radd
          (T_real.mk_rmul p (trans a k cont))
          (T_real.mk_rmul (T_real.mk_rsub (T_real.rone ()) p) (trans b k cont))
    | `Seq (a, b) -> trans a k (fun k' -> trans b k' cont)
    | `If (g, a, b) -> T_bool.ifte g (trans a k cont) (trans b k cont)
    | `While (l, g, body) ->
        (* the equation of (l, k) is made the first time (l, k) is referred
           to, at the loop's entry or at an exit of its body: the body's exits
           reach indices the entry did not, and each needs its equation (the
           closure dep[c] of the draft) *)
        let rec ensure ((q, m) as k) =
          if not (Hashtbl.mem generated (l, k)) then (
            Hashtbl.set generated ~key:(l, k) ~data:();
            let rhs =
              T_bool.ifte g
                (trans body (q, d) (fun k' ->
                     ensure k';
                     app l k'))
                (cont k)
            in
            let kind = if m % 2 = 1 then Predicate.Mu else Predicate.Nu in
            equations := (m, Pred.make kind (name l k) vars rhs) :: !equations)
        in
        (match mode with
        | Dep -> ensure k
        | Plain ->
            for q = 0 to dpa.states - 1 do
              for m = 1 to d do
                ensure (q, m)
              done
            done);
        app l k
  in
  let main_term = trans (annotate c) (dpa.initial, d) (fun k -> reward k) in
  let main = Ident.Tvar "Main" in
  let by_priority =
    List.stable_sort (List.rev !equations) ~compare:(fun (a, _) (b, _) ->
        Int.compare a b)
  in
  let counts =
    List.fold by_priority ~init:[] ~f:(fun acc (p, _) ->
        match acc with
        | (p', n) :: rest when p = p' -> (p, n + 1) :: rest
        | _ -> (p, 1) :: acc)
    |> List.rev
  in
  {
    preds =
      Pred.make Predicate.Mu main vars main_term :: List.map by_priority ~f:snd;
    main;
    vars;
    equations_by_priority = counts;
  }

(* the bound query [Main(init) >= bound] (lower) or [<= bound] (upper) *)
let problem ?(lower = true) (tr : t) ~(init : Term.t list) ~(bound : Term.t) =
  Problem.make tr.preds
    (Problem.Check
       {
         eparams = [];
         econstr = Formula.mk_true ();
         params = [];
         left = None;
         kind = (if lower then Problem.LB else Problem.UB);
         name = tr.main;
         args = init;
         bound;
         strict = false;
       })
