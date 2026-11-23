(* The product translation (translation B): a probabilistic control graph
   and a deterministic parity automaton into a QFL equation system with values
   in [0, 1], one equation per reachable product state.

   The control graph.  Nodes are numbered; each is a step:
     Skip k              go to k
     Assign (x, e, k)    x := e, go to k
     Uniform (x, a, b, k) x drawn uniformly from [a, b], go to k
     Sample (x, D, ps, s, k) x drawn from D(ps) ([Moments]), go to k
     Event (a, k)        emit the letter a, go to k
     Choice (p, k1, k2)  go to k1 with probability p (a constant), else k2
     Branch (g, k1, k2)  go to k1 if g holds, else k2
     Terminal            the run ends (terminal reward 0)
   [of_stmt] builds it from a program of [OmegaTrans]; another front end (a
   probabilised transition system) can build it directly.

   The product.  A state is (node n, automaton state q, e) where e says
   whether the step into it emitted an event.  Its equation's priority is
   [prio q] when e holds and [d] otherwise, [d] odd and larger than every
   automaton priority, so that a run with finitely many events ends in an
   infinite suffix of priority d and is rejected, and a run with infinitely
   many events is accepted exactly when the automaton accepts its event word
   (the silent steps' d never is the least recurring priority then).  This is
   the draft's automaton A^bot over the alphabet with a silent letter.
   Equations of odd priority are least fixpoints, of even greatest; they are
   listed by priority, lowest first; only states reachable from the initial
   one are generated.  The value of the initial state is the probability that
   the run emits infinitely many events and its event word is accepted.

   Correctness (equal to translation A, and both to the product Markov
   chain's acceptance probability) is an obligation of the draft; the test
   [test/omega_oracle.exe] compares both with Storm on random programs. *)
open Core
open Common.Ext
open Ast
open Ast.LogicOld

type node =
  | Skip of int
  | Assign of Ident.tvar * Term.t * int
  | Uniform of Ident.tvar * Term.t * Term.t * int
  | Sample of Ident.tvar * string * Term.t list * Sort.t * int
  | Event of string * int
  | Choice of Term.t * int * int
  | Branch of Formula.t * int * int
  | Terminal

type cfg = { nodes : node array; entry : int }

(* [of_stmt c] is the control graph of the program [c]: one node per
   occurrence of an atomic statement ([skip], an assignment, a draw, an event),
   of a probabilistic choice, of a conditional and of a loop (its test node,
   whose body returns to it), plus one [Terminal] node; a sequence is no node,
   [c1; c2] being [c1] built with [c2]'s entry as its continuation.

   Contract.  Assumes nothing of [c].  Guarantees: [entry] and every
   successor index are indices of [nodes]; exactly one node is [Terminal], and
   it is reached exactly when the program terminates.  Read as a labelled
   Markov chain over (node, valuation) -- [Assign (x, e, k)] moves to
   (k, v[x := e(v)]) with label "silent", [Uniform (x, a, b, k)] to
   (k, v[x := a(v) + (b(v) - a(v)) r]) with r uniform on [0, 1], [Event (a, k)]
   to (k, v) with label [a], [Choice (p, k1, k2)] to k1 with probability p and
   to k2 otherwise, [Branch (g, k1, k2)] to k1 when g(v) holds and to k2
   otherwise, [Skip k] to k, all silent -- the chain from (entry, v) is the
   program's small-step chain from (c, v), one node step per program step:
   node n stands for the program configuration "the statement occurrence of n,
   followed by the continuation it was built with", the step taken is the one
   the statement takes, and its successor stands for the configuration the
   program step reaches.  So the two chains have the same distribution of
   runs up to that renaming of states: the same emitted event words, the same
   valuations along the run, the same terminating runs and the same runs
   with only finitely many events.  This is what makes the product with a
   parity automaton ([translate]) compute the same quantity as the syntactic
   translation [OmegaTrans.translate] of [c] against the same automaton.  The
   graph has size linear in [c]: no statement is copied. *)
let of_stmt (c : OmegaTrans.stmt) : cfg =
  let nodes = ref [] and next = ref 0 in
  let fresh () =
    let n = !next in
    incr next;
    n
  in
  let set n v = nodes := (n, v) :: !nodes in
  let rec build (c : OmegaTrans.stmt) k =
    match c with
    | Skip ->
        let n = fresh () in
        set n (Skip k);
        n
    | Assign (x, e) ->
        let n = fresh () in
        set n (Assign (x, e, k));
        n
    | Uniform (x, a, b) ->
        let n = fresh () in
        set n (Uniform (x, a, b, k));
        n
    | Sample (x, dist, params, sort) ->
        let n = fresh () in
        set n (Sample (x, dist, params, sort, k));
        n
    | Event a ->
        let n = fresh () in
        set n (Event (a, k));
        n
    | Seq (a, b) -> build a (build b k)
    | Choice (p, a, b) ->
        let n = fresh () in
        let ka = build a k and kb = build b k in
        set n (Choice (p, ka, kb));
        n
    | If (g, a, b) ->
        let n = fresh () in
        let ka = build a k and kb = build b k in
        set n (Branch (g, ka, kb));
        n
    | While (g, body) ->
        let n = fresh () in
        let kb = build body n in
        set n (Branch (g, kb, k));
        n
  in
  let term = fresh () in
  set term Terminal;
  let entry = build c term in
  let arr = Array.create ~len:!next Terminal in
  List.iter !nodes ~f:(fun (n, v) -> arr.(n) <- v);
  { nodes = arr; entry }

(* [str_of_cfg g]: one line per node, [n: step], the entry marked; a
   diagnostic and the textual form of the control graph *)
let str_of_cfg (g : cfg) =
  let step = function
    | Skip k -> sprintf "skip -> %d" k
    | Assign (x, e, k) ->
        sprintf "%s := %s -> %d" (Ident.name_of_tvar x) (Term.str_of e) k
    | Uniform (x, a, b, k) ->
        sprintf "%s := unif_c(%s, %s) -> %d" (Ident.name_of_tvar x)
          (Term.str_of a) (Term.str_of b) k
    | Sample (x, dist, params, _, k) ->
        sprintf "%s := %s(%s) -> %d" (Ident.name_of_tvar x) dist
          (String.concat_map_list ~sep:", " params ~f:Term.str_of)
          k
    | Event (a, k) -> sprintf "event(%s) -> %d" a k
    | Choice (p, k1, k2) -> sprintf "[%s] -> %d | %d" (Term.str_of p) k1 k2
    | Branch (c, k1, k2) -> sprintf "if %s -> %d | %d" (Formula.str_of c) k1 k2
    | Terminal -> "terminal"
  in
  String.concat_mapi_list (Array.to_list g.nodes) ~sep:"\n" ~f:(fun n v ->
      sprintf "%s%d: %s" (if n = g.entry then "> " else "  ") n (step v))

let translate ~(vars : sort_env_list) (dpa : OmegaAutomata.Dpa.t) (g : cfg) :
    OmegaTrans.t =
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
  let name (n, q, e) =
    Ident.Tvar (sprintf "Y_n%d_q%d_e%d" n q (if e then 1 else 0))
  in
  let app s = Term.mk_fvar_app (name s) sorts T_real.SReal args in
  let subst x e t = Term.subst (Map.Poly.singleton x e) t in
  let seen = Hashtbl.Poly.create () in
  let equations = ref [] in
  let queue = Queue.create () in
  let visit s =
    if not (Hashtbl.mem seen s) then (
      Hashtbl.set seen ~key:s ~data:();
      Queue.enqueue queue s);
    app s
  in
  let body (n, q, _) =
    match g.nodes.(n) with
    | Terminal -> T_real.rzero ()
    | Skip k -> visit (k, q, false)
    | Assign (x, e, k) -> subst x e (visit (k, q, false))
    | Uniform (x, a, b, k) ->
        let r = Ident.mk_fresh_tvar_avoiding ~prefix:"r" ~taken () in
        let at =
          T_real.mk_radd a
            (T_real.mk_rmul (T_real.mk_rsub b a) (Term.mk_var r T_real.SReal))
        in
        Unif.mk r (subst x at (visit (k, q, false)))
    | Sample (x, dist, params, sort, k) ->
        Moments.mk ~sort dist params x (visit (k, q, false))
    | Event (a, k) -> visit (k, OmegaAutomata.Dpa.step dpa q a, true)
    | Choice (p, k1, k2) ->
        T_real.mk_radd
          (T_real.mk_rmul p (visit (k1, q, false)))
          (T_real.mk_rmul
             (T_real.mk_rsub (T_real.rone ()) p)
             (visit (k2, q, false)))
    | Branch (c, k1, k2) ->
        T_bool.ifte c (visit (k1, q, false)) (visit (k2, q, false))
  in
  let init = (g.entry, dpa.initial, false) in
  ignore (visit init : Term.t);
  while not (Queue.is_empty queue) do
    let ((_, q, e) as s) = Queue.dequeue_exn queue in
    let prio = if e then dpa.priority.(q) else d in
    let kind = if prio % 2 = 1 then Predicate.Mu else Predicate.Nu in
    equations := (prio, Pred.make kind (name s) vars (body s)) :: !equations
  done;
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
  let main = Ident.Tvar "Main" in
  {
    OmegaTrans.preds =
      Pred.make Predicate.Mu main vars (app init) :: List.map by_priority ~f:snd;
    main;
    vars;
    equations_by_priority = counts;
  }
