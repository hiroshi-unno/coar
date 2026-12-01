(* The finite-table route of the exponential-template stage: a bound query of
   a least-fixpoint system whose states reachable from the query close in a
   finite set is decided from the exact least solution on that set.

   The procedure.  At a fixed state [s] of an equation [f], every guard of
   the body is decided by evaluation, and what is left is a finite sum
   [b(s) + sum_j w_j X_{g_j}(s_j)] with [b(s) >= 0], [w_j > 0] rational and
   the successors [s_j] states.  The states reachable from the query state
   [s0] are enumerated breadth first; when they form a finite set [R], the
   least fixpoint restricted to [R] is the least solution of the finite
   system [x = b + P x] over [[0, oo]^R], because a set closed under
   successors only ever reads itself.  That least solution is computed
   exactly:
   - the states from which no path of positive weights reaches a state with
     [b > 0] have value 0 (every Kleene approximant is 0 there);
   - the other states are split into strongly connected components, solved
     one at a time from the bottom up against the values already found
     below, each by rational Gaussian elimination of [(I - P_C) x_C =
     beta_C].  For an irreducible non-negative block with [beta_C <> 0]
     (which holds here: every state of the block reaches [b > 0]) the least
     solution is finite iff the spectral radius of [P_C] is below 1 (Perron
     and Frobenius), iff [I - P_C] is nonsingular with a non-negative
     solution, and then it is that solution.  A singular block or a negative
     solution means an infinite value at [s0], which this route declines
     rather than answers.
   Elimination gives the value itself, so a threshold equal to the value is
   decided as well as any other, and both kinds of query are answered both
   ways by one comparison of rationals.

   Bounds, never a clock: whether [R] is finite is undecidable for guarded
   affine integer updates (two-counter machines), so the route declines once
   more than [max_states] states are found ([max_states_ranked] where the
   ranking-shape gate below has proved [R] finite from the equations, so that
   the larger bound is not spent enumerating an infinite set), and declines
   a component larger than [max_component] (the elimination is cubic in it).
   The same input is always decided the same way.

   Query parameters.  A query [forall p. left(p) => X(s(p)) R c] names a
   start state per instance.  An argument that is a parameter itself is
   carried as the symbol [Sym j]; a symbol moves to a successor only as a
   variable that holds it (a copy), and any other reading of it (a guard, a
   constant term, a coefficient, an arithmetic successor argument, the
   bound) declines the route.  When the enumeration ends without declining,
   no step read a symbol except to copy it, so for every instance [sigma]
   with [left(sigma)] the reachable states are the symbolic ones with
   [sigma] substituted, with the same guards, constants, weights and
   successors, and the value at the query state is the value of the
   symbolic start state (induction on the length of a path).  A [valid]
   needs no witness; an [invalid] needs an instance satisfying [left], which
   is looked for exactly among the points with coordinates in {0, 1, -1}.

   A [requires] declared by an equation is checked at every reached state:
   a conjunct that evaluates to false declines (a call outside the declared
   domain is not given a meaning here); a conjunct that reads a symbol must
   mention only symbol positions and, with each position renamed to its
   query parameter, be a conjunct of [left] (an entailment, checked
   syntactically; anything else declines).

   Projection lumping ([lumping] below): before enumerating, a space of
   linear forms per equation, closed under what the equation's evaluation
   reads, is computed from the equations; every state is replaced by its
   canonical representative on that space before it is keyed, which changes
   no value, so a state space whose coordinates the guards never read apart
   (a noise and a position read only through their difference) is enumerated
   once per value of the forms read.

   The certificate ([~certificate]): the table of every symbolic state with
   its value, the start state, the zero set's size, the lumping spaces (or
   null) and, for an [invalid] with parameters, the witness, as one JSON line
   on stderr (mode ["finite_table"]); a separate checker re-derives every
   equation and the zero set from the input system, checks the listed
   lumping spaces closed rather than trusting them, reads every successor
   through its representative, and accepts the table only when it is a
   fixed point that is non-negative and 0 exactly where no positive path
   reaches a positive constant, which by the argument above makes it the
   least solution.

   Contract of [prove]: [Ok (`Valid, _)] only when the bound holds at every
   instance of the query, [Ok (`Invalid, _)] only when it fails at the
   returned witness (or at the query state when there are no parameters);
   [Error why] changes nothing.  Reads the problem only; no state is kept
   between calls.  Exceptions other than its own refusals (a timeout) pass
   through. *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld

exception Decline of string

let decline fmt = Printf.ksprintf (fun s -> raise (Decline s)) fmt

(* raised when an evaluation reads a query parameter other than by copying
   it into a successor argument *)
exception Reads_symbol

let max_states = 20000
let max_component = 400

(* a coordinate of a state: a rational, or query parameter [j] carried
   unread *)
type value = Num of Q.t | Sym of int

type env = (Ident.tvar * value) list

let lookup (env : env) x =
  match List.find env ~f:(fun (y, _) -> Ident.tvar_equal x y) with
  | Some (_, v) -> v
  | None -> decline "a free variable %s" (Ident.name_of_tvar x)

let num = function Num q -> q | Sym _ -> raise Reads_symbol

(* [eval_num env t]: the value of an argument, a constant or a coefficient
   at a state; a variable holding a symbol evaluates to it (a copy), every
   operation on a symbol raises [Reads_symbol] *)
let rec eval_num (env : env) (t : Term.t) : value =
  let bin f a b = Num (f (num (eval_num env a)) (num (eval_num env b))) in
  match t with
  | Term.Var (x, _, _) -> lookup env x
  | Term.FunApp (T_int.Int z, [], _) -> Num (Q.of_bigint z)
  | Term.FunApp (T_real.Real q, [], _) -> Num q
  | Term.FunApp ((T_int.Add | T_real.RAdd), [ a; b ], _) -> bin Q.add a b
  | Term.FunApp ((T_int.Sub | T_real.RSub), [ a; b ], _) -> bin Q.sub a b
  | Term.FunApp ((T_int.Mul | T_real.RMul), [ a; b ], _) -> bin Q.mul a b
  | Term.FunApp ((T_int.Neg | T_real.RNeg), [ a ], _) -> Num (Q.neg (num (eval_num env a)))
  | Term.FunApp (T_real.RDiv, [ a; b ], _) ->
      let a = num (eval_num env a) and b = num (eval_num env b) in
      if Q.equal b Q.zero then decline "a division by zero %s" (Term.str_of t) else Num (Q.div a b)
  | Term.FunApp (T_irb.IntToReal, [ a ], _) -> eval_num env a
  | Term.FunApp (T_bool.IfThenElse, [ c; a; b ], _) ->
      if eval_bool env (cond_of c) then eval_num env a else eval_num env b
  | _ -> decline "a term the route does not evaluate: %s" (Term.str_of t)

and cond_of (c : Term.t) : Formula.t =
  match c with Term.FunApp (T_bool.Formula phi, [], _) -> phi | _ -> Formula.of_bool_term c

(* [eval_bool env phi]: the truth value of a quantifier-free guard at a
   state; [and]/[or]/[=>] decide from their first operand when it suffices,
   so a symbol under an operand that is not needed is not read *)
and eval_bool (env : env) (phi : Formula.t) : bool =
  let cmp f a b = f (Q.compare (num (eval_num env a)) (num (eval_num env b))) 0 in
  match phi with
  | Formula.Atom (Atom.True _, _) -> true
  | Formula.Atom (Atom.False _, _) -> false
  | Formula.Atom (Atom.App (Predicate.Psym sym, [ a; b ], _), _) -> (
      match sym with
      | T_int.Leq | T_real.RLeq -> cmp ( <= ) a b
      | T_int.Lt | T_real.RLt -> cmp ( < ) a b
      | T_int.Geq | T_real.RGeq -> cmp ( >= ) a b
      | T_int.Gt | T_real.RGt -> cmp ( > ) a b
      | T_bool.Eq -> cmp ( = ) a b
      | T_bool.Neq -> cmp ( <> ) a b
      | _ -> decline "a guard the route does not evaluate: %s" (Formula.str_of phi))
  | Formula.UnaryOp (Formula.Not, a, _) -> not (eval_bool env a)
  | Formula.BinaryOp (Formula.And, a, b, _) -> eval_bool env a && eval_bool env b
  | Formula.BinaryOp (Formula.Or, a, b, _) -> eval_bool env a || eval_bool env b
  | Formula.BinaryOp (Formula.Imply, a, b, _) -> (not (eval_bool env a)) || eval_bool env b
  | Formula.BinaryOp (Formula.Iff, a, b, _) -> Bool.equal (eval_bool env a) (eval_bool env b)
  | Formula.BinaryOp (Formula.Xor, a, b, _) -> not (Bool.equal (eval_bool env a) (eval_bool env b))
  | _ -> decline "a guard the route does not evaluate: %s" (Formula.str_of phi)

(* a body at a state: [c + sum w * X_pred(vals)] *)
type lin = { c : Q.t; terms : (Q.t * (int * value array)) list }

let lin_const q = { c = q; terms = [] }

let scale q l =
  if Q.equal q Q.zero then lin_const Q.zero
  else { c = Q.mul q l.c; terms = List.map l.terms ~f:(fun (w, s) -> (Q.mul q w, s)) }

(* [eval_body ~pred_index env t]: the body [t] at a state as a [lin] with
   non-negative weights; an operator that is not monotone in the unknowns
   (a subtracted or negated application, a negative coefficient, a product
   of two applications) or a term the evaluator does not read declines *)
let rec eval_body ~pred_index (env : env) (t : Term.t) : lin =
  let eval_body = eval_body ~pred_index in
  match t with
  | Term.FunApp (FVar (f, _, _), args, _) when Option.is_some (pred_index f) ->
      let vals = Array.of_list (List.map args ~f:(eval_num env)) in
      { c = Q.zero; terms = [ (Q.one, (Option.value_exn (pred_index f), vals)) ] }
  | Term.FunApp (T_bool.IfThenElse, [ c; a; b ], _) ->
      if eval_bool env (cond_of c) then eval_body env a else eval_body env b
  | Term.FunApp ((T_real.RAdd | T_int.Add), [ a; b ], _) ->
      let la = eval_body env a and lb = eval_body env b in
      { c = Q.add la.c lb.c; terms = la.terms @ lb.terms }
  | Term.FunApp ((T_real.RSub | T_int.Sub), [ a; b ], _) ->
      let la = eval_body env a and lb = eval_body env b in
      if not (List.is_empty lb.terms) then decline "a subtracted unknown %s" (Term.str_of t);
      { la with c = Q.sub la.c lb.c }
  | Term.FunApp ((T_real.RMul | T_int.Mul), [ a; b ], _) -> (
      let la = eval_body env a and lb = eval_body env b in
      let by q l =
        if Q.lt q Q.zero && not (List.is_empty l.terms) then
          decline "a negative coefficient %s" (Term.str_of t);
        scale q l
      in
      match (la.terms, lb.terms) with
      | [], _ -> by la.c lb
      | _, [] -> by lb.c la
      | _ -> decline "a product of unknowns %s" (Term.str_of t))
  | Term.FunApp (T_real.RDiv, [ a; b ], _) ->
      let la = eval_body env a and lb = eval_body env b in
      if not (List.is_empty lb.terms) then decline "a division by an unknown %s" (Term.str_of t);
      if Q.equal lb.c Q.zero then decline "a division by zero %s" (Term.str_of t);
      if Q.lt lb.c Q.zero && not (List.is_empty la.terms) then
        decline "a negative coefficient %s" (Term.str_of t);
      scale (Q.inv lb.c) la
  | Term.FunApp ((T_real.RNeg | T_int.Neg), [ a ], _) ->
      let la = eval_body env a in
      if not (List.is_empty la.terms) then decline "a negated unknown %s" (Term.str_of t);
      lin_const (Q.neg la.c)
  | Term.FunApp (T_irb.IntToReal, [ a ], _) -> eval_body env a
  | _ -> lin_const (num (eval_num env t))

(* [solve a rhs]: the solution of the square rational system [a x = rhs] by
   Gaussian elimination, or [None] when [a] is singular *)
let solve (a : Q.t array array) (rhs : Q.t array) : Q.t array option =
  let n = Array.length rhs in
  let m = Array.init n ~f:(fun i -> Array.append (Array.copy a.(i)) [| rhs.(i) |]) in
  try
    for col = 0 to n - 1 do
      let piv =
        match Array.findi (Array.sub m ~pos:col ~len:(n - col)) ~f:(fun _ row -> not (Q.equal row.(col) Q.zero)) with
        | Some (k, _) -> col + k
        | None -> raise Exit
      in
      let tmp = m.(col) in
      m.(col) <- m.(piv);
      m.(piv) <- tmp;
      let p = m.(col).(col) in
      for j = col to n do
        m.(col).(j) <- Q.div m.(col).(j) p
      done;
      for i = 0 to n - 1 do
        if i <> col && not (Q.equal m.(i).(col) Q.zero) then (
          let f = m.(i).(col) in
          for j = col to n do
            m.(i).(j) <- Q.sub m.(i).(j) (Q.mul f m.(col).(j))
          done)
      done
    done;
    Some (Array.init n ~f:(fun i -> m.(i).(n)))
  with Exit -> None

(* The ranking-shape gate: whether the reachable set is finite, decided from
   the equations before any state is enumerated, so that the larger state
   bound [max_states_ranked] is spent only where the enumeration ends.

   The call graph has an edge [e : f -> g] per application of [g] in [f]'s
   body, found exactly where [eval_body] finds applications (under the
   branches of [if], sums, products, quotients and negations), with the
   conditions of the branches leading to it.  On an edge inside a strongly
   connected component of the graph the successor arguments must be affine
   in [f]'s arguments, [v |-> A_e v + d_e].  A component has a ranking shape
   when linear forms [l_f] (one per equation of the component) satisfy
   (R1) [l_g . A_e = l_f] and [a_e = l_g(d_e) >= 0] on every edge of the
   component, (R2) the edges with [a_e = 0] are acyclic, and (R3) the edges
   that are not bounding are acyclic, where an edge is bounding when its
   branch conditions entail an atom [lambda l_f(v) <= h] with [lambda > 0].
   Then along any path inside the component [l] never decreases, grows by the
   least positive [a_e] at least once per [K] edges ([K] the component's
   size) and is bounded where a bounding edge is taken, so the paths inside
   it are of bounded length; over the components in topological order every
   one is entered at finitely many states, so the reachable set is finite and
   its graph acyclic (a ranking with a bounded guard; the shape is searched
   only with every constant offset 0, and [l_f] taken from a guard atom of
   the component and propagated backwards along its edges, which is a
   restricted but sound search).  The argument needs every coordinate of the
   query state to be a number: a query parameter carried as a symbol leaves
   [l] unknown at the start, and the gate is not applied.

   Contract of [ranked_shape]: [true] only when every component of the call
   graph reachable from [q0] that contains a cycle has a ranking shape as
   above, every argument being of sort int or real; [false] whenever the
   search finds none or meets anything it does not read.  It decides a bound
   only, so a wrong [false] costs a larger instance its answer and never
   changes an answer given. *)
let max_states_ranked = 250000

exception Not_affine

(* [affine_of args t]: [t] as [(L, c)] with [t = L . v + c] over the
   coordinates [v] of [args], in the arithmetic [eval_num] evaluates *)
let affine_of (args : sort_env_list) (t : Term.t) : Q.t array * Q.t =
  let n = List.length args in
  let const_part (a, c) = if Array.for_all a ~f:(Q.equal Q.zero) then Some c else None in
  let scale q (a, c) = (Array.map a ~f:(Q.mul q), Q.mul q c) in
  let rec go (t : Term.t) =
    match t with
    | Term.Var (x, _, _) -> (
        match List.findi args ~f:(fun _ (y, _) -> Ident.tvar_equal x y) with
        | Some (j, _) -> (Array.init n ~f:(fun k -> if k = j then Q.one else Q.zero), Q.zero)
        | None -> raise Not_affine)
    | Term.FunApp (T_int.Int z, [], _) -> (Array.create ~len:n Q.zero, Q.of_bigint z)
    | Term.FunApp (T_real.Real q, [], _) -> (Array.create ~len:n Q.zero, q)
    | Term.FunApp ((T_int.Add | T_real.RAdd), [ a; b ], _) ->
        let la, ca = go a and lb, cb = go b in
        (Array.map2_exn la lb ~f:Q.add, Q.add ca cb)
    | Term.FunApp ((T_int.Sub | T_real.RSub), [ a; b ], _) ->
        let la, ca = go a and lb, cb = go b in
        (Array.map2_exn la lb ~f:Q.sub, Q.sub ca cb)
    | Term.FunApp ((T_int.Neg | T_real.RNeg), [ a ], _) -> scale Q.minus_one (go a)
    | Term.FunApp ((T_int.Mul | T_real.RMul), [ a; b ], _) -> (
        let la = go a and lb = go b in
        match (const_part la, const_part lb) with
        | Some q, _ -> scale q lb
        | _, Some q -> scale q la
        | None, None -> raise Not_affine)
    | Term.FunApp (T_real.RDiv, [ a; b ], _) -> (
        match const_part (go b) with
        | Some q when not (Q.equal q Q.zero) -> scale (Q.inv q) (go a)
        | _ -> raise Not_affine)
    | Term.FunApp (T_irb.IntToReal, [ a ], _) -> go a
    | _ -> raise Not_affine
  in
  go t

(* [upper_atoms args ~pos phi]: atoms [(L, h)], each meaning [L . v <= h],
   that hold at every state where [phi] evaluates (by [eval_bool]) to [pos];
   a subformula it does not read contributes none, which is sound *)
let rec upper_atoms (args : sort_env_list) ~pos (phi : Formula.t) : (Q.t array * Q.t) list =
  (* [a <= b] as [(La - Lb) . v <= cb - ca] *)
  let le a b =
    match (affine_of args a, affine_of args b) with
    | (la, ca), (lb, cb) -> [ (Array.map2_exn la lb ~f:Q.sub, Q.sub cb ca) ]
    | exception Not_affine -> []
  in
  match phi with
  | Formula.Atom (Atom.App (Predicate.Psym sym, [ a; b ], _), _) -> (
      match (sym, pos) with
      | (T_int.Leq | T_real.RLeq | T_int.Lt | T_real.RLt), true -> le a b
      | (T_int.Leq | T_real.RLeq | T_int.Lt | T_real.RLt), false -> le b a
      | (T_int.Geq | T_real.RGeq | T_int.Gt | T_real.RGt), true -> le b a
      | (T_int.Geq | T_real.RGeq | T_int.Gt | T_real.RGt), false -> le a b
      | T_bool.Eq, true | T_bool.Neq, false -> le a b @ le b a
      | _ -> [])
  | Formula.UnaryOp (Formula.Not, a, _) -> upper_atoms args ~pos:(not pos) a
  | Formula.BinaryOp (Formula.And, a, b, _) when pos -> upper_atoms args ~pos a @ upper_atoms args ~pos b
  | Formula.BinaryOp (Formula.Or, a, b, _) when not pos -> upper_atoms args ~pos a @ upper_atoms args ~pos b
  | Formula.BinaryOp (Formula.Imply, a, b, _) when not pos ->
      upper_atoms args ~pos:true a @ upper_atoms args ~pos:false b
  | _ -> []

(* [edges_of ~pred_index t]: the applications [eval_body] can meet in the
   body [t], each with the branch conditions above it ([(phi, taken)]) *)
let edges_of ~pred_index (t : Term.t) : (int * Term.t list * (Formula.t * bool) list) list =
  let rec go guard (t : Term.t) acc =
    match t with
    | Term.FunApp (FVar (f, _, _), args, _) when Option.is_some (pred_index f) ->
        (Option.value_exn (pred_index f), args, guard) :: acc
    | Term.FunApp (T_bool.IfThenElse, [ c; a; b ], _) ->
        let phi = cond_of c in
        go ((phi, true) :: guard) a (go ((phi, false) :: guard) b acc)
    | Term.FunApp
        ( ( T_real.RAdd | T_int.Add | T_real.RSub | T_int.Sub | T_real.RMul | T_int.Mul
          | T_real.RDiv ),
          [ a; b ],
          _ ) ->
        go guard a (go guard b acc)
    | Term.FunApp ((T_real.RNeg | T_int.Neg | T_irb.IntToReal), [ a ], _) -> go guard a acc
    | _ -> acc
  in
  go [] t []

(* [acyclic nodes edges]: whether the multigraph on [nodes] with [edges]
   (pairs of nodes; a self-loop is a cycle) has no cycle (Kahn) *)
let acyclic (nodes : int list) (edges : (int * int) list) =
  let indeg = Hashtbl.create (module Int) in
  List.iter nodes ~f:(fun i -> Hashtbl.set indeg ~key:i ~data:0);
  List.iter edges ~f:(fun (_, j) -> Hashtbl.update indeg j ~f:(function None -> 1 | Some k -> k + 1));
  let ready = ref (List.filter nodes ~f:(fun i -> Hashtbl.find_exn indeg i = 0)) and removed = ref 0 in
  while not (List.is_empty !ready) do
    let i = List.hd_exn !ready in
    ready := List.tl_exn !ready;
    incr removed;
    List.iter edges ~f:(fun (a, j) ->
        if a = i then (
          let k = Hashtbl.find_exn indeg j - 1 in
          Hashtbl.set indeg ~key:j ~data:k;
          if k = 0 then ready := j :: !ready))
  done;
  !removed = List.length nodes

let ranked_shape (preds : QFL.Pred.t array) ~pred_index (q0 : int) : bool =
  let k = Array.length preds in
  try
    Array.iter preds ~f:(fun (p : QFL.Pred.t) ->
        List.iter p.args ~f:(fun (_, s) ->
            if not (Term.is_int_sort s || Term.is_real_sort s) then raise Not_affine));
    let edges = Array.map preds ~f:(fun (p : QFL.Pred.t) -> edges_of ~pred_index p.body) in
    let reach_from i =
      let seen = Array.create ~len:k false in
      let rec dfs i =
        List.iter edges.(i) ~f:(fun (j, _, _) ->
            if not seen.(j) then (
              seen.(j) <- true;
              dfs j))
      in
      dfs i;
      seen
    in
    let reach = Array.init k ~f:reach_from in
    let live = Array.copy reach.(q0) in
    live.(q0) <- true;
    (* the components with a cycle among the equations reachable from [q0] *)
    let comps =
      List.filter_map (List.init k ~f:Fn.id) ~f:(fun i ->
          let comp = List.filter (List.init k ~f:Fn.id) ~f:(fun j -> reach.(i).(j) && reach.(j).(i)) in
          if live.(i) && reach.(i).(i) && List.hd_exn comp = i then Some comp else None)
    in
    List.for_all comps ~f:(fun comp ->
        let inside j = List.mem comp j ~equal:Int.equal in
        (* the edges inside the component: source, target, A rows (one per
           target argument), d, and the atoms of its branch *)
        let internal =
          List.concat_map comp ~f:(fun f ->
              let fargs = preds.(f).args in
              List.filter_map edges.(f) ~f:(fun (g, args, guard) ->
                  if not (inside g) then None
                  else (
                    if List.length args <> List.length preds.(g).args then raise Not_affine;
                    let rows = Array.of_list (List.map args ~f:(affine_of fargs)) in
                    let atoms =
                      List.concat_map guard ~f:(fun (phi, pos) -> upper_atoms fargs ~pos phi)
                      |> List.filter ~f:(fun (l, _) -> Array.exists l ~f:(fun q -> not (Q.equal q Q.zero)))
                    in
                    Some (f, g, rows, atoms))))
        in
        (* [l_g . A_e] as a form over [f]'s arguments, and [l_g(d_e)] *)
        let pull f lg rows =
          ( Array.init (List.length preds.(f).args) ~f:(fun c ->
                Array.foldi rows ~init:Q.zero ~f:(fun m acc (row, _) -> Q.add acc (Q.mul lg.(m) row.(c)))),
            Array.foldi rows ~init:Q.zero ~f:(fun m acc (_, d) -> Q.add acc (Q.mul lg.(m) d)) )
        in
        let proportional l l' =
          (* [l' = lambda l] with [lambda > 0] *)
          match Array.findi l ~f:(fun _ q -> not (Q.equal q Q.zero)) with
          | None -> false
          | Some (c, q) ->
              let lambda = Q.div l'.(c) q in
              Q.gt lambda Q.zero && Array.for_all2_exn l l' ~f:(fun a b -> Q.equal (Q.mul lambda a) b)
        in
        let try_candidate (f0, l0) =
          let ell = Hashtbl.create (module Int) in
          Hashtbl.set ell ~key:f0 ~data:l0;
          let changed = ref true in
          while !changed do
            changed := false;
            List.iter internal ~f:(fun (f, g, rows, _) ->
                match (Hashtbl.find ell g, Hashtbl.mem ell f) with
                | Some lg, false ->
                    Hashtbl.set ell ~key:f ~data:(fst (pull f lg rows));
                    changed := true
                | _ -> ())
          done;
          List.for_all comp ~f:(Hashtbl.mem ell)
          &&
          let checked =
            List.map internal ~f:(fun (f, g, rows, atoms) ->
                let lf = Hashtbl.find_exn ell f in
                let lin, a = pull f (Hashtbl.find_exn ell g) rows in
                let r1 = Array.for_all2_exn lin lf ~f:Q.equal && Q.geq a Q.zero in
                let bounding = List.exists atoms ~f:(fun (l, _) -> proportional lf l) in
                (r1, (f, g), Q.equal a Q.zero, bounding))
          in
          List.for_all checked ~f:(fun (r1, _, _, _) -> r1)
          && acyclic comp (List.filter_map checked ~f:(fun (_, e, z, _) -> Option.some_if z e))
          && acyclic comp (List.filter_map checked ~f:(fun (_, e, _, b) -> Option.some_if (not b) e))
        in
        let candidates =
          List.concat_map internal ~f:(fun (f, _, _, atoms) -> List.map atoms ~f:(fun (l, _) -> (f, l)))
          |> List.dedup_and_sort ~compare:(fun (f, l) (f', l') ->
                 match Int.compare f f' with 0 -> Array.compare Q.compare l l' | c -> c)
        in
        List.exists candidates ~f:try_candidate)
  with
  | Not_affine -> false
  (* a body the walk cannot read (a condition that is not a formula) is no
     evidence of a shape; a timeout passes through *)
  | exn when not (Common.Timer.is_async exn) -> false

(* Projection lumping: states of an equation that agree on every linear form
   the equation's evaluation can read are merged before they are keyed.

   For an equation [f] of arity [n], [W_f] is a space of linear forms on
   [Q^n] such that (1) the linear part of every comparison of affine terms in
   a branch condition of [f]'s body or in its [requires], and of every
   constant or coefficient of the body that reads the state, is in [W_f], and
   the coordinate form of every variable of such a reading that is not
   affine; (2) for every application [g(t_1, ..., t_m)] in the body, under
   any branch, and every [phi] in [W_g], the form [v |-> sum_k phi_k t_k(v)]
   is in [W_f] when every [t_k] with [phi_k <> 0] is affine (the constant
   offsets drop out), and otherwise its affine part is, together with the
   coordinate forms of the variables of the others.  Then [X_f(v) =
   X_f(v')] in the least fixpoint whenever [psi(v) = psi(v')] for every
   [psi] in [W_f]: by induction on the Kleene approximants from 0, the two
   states take the same branch with the same constant and weights, and their
   successors agree on [W_g], so on the approximant; the least fixpoint is the
   supremum of the approximants (the bodies are finite sums with non-negative
   weights).  With [W_f] in reduced row echelon form [psi_1 ... psi_k] with
   pivots [p_1 ... p_k], the canonical representative [c_f(v)] has
   [psi_r(v)] at [p_r] and 0 elsewhere; [psi_r(c_f(v)) = psi_r(v)] because
   each [psi_r] has 1 at its pivot and 0 at the others, so [X_f(v) =
   X_f(c_f(v))], and the states reached from [c(s0)] with every successor
   replaced by its representative form a closed set of the same system on
   which the table is the least solution, its value at [c(s0)] being the
   value at [s0].

   [W] is the least solution of (1)-(2), from (1) by iterating (2) with exact
   rational elimination (at most the sum of the arities rounds).  The
   evaluation is over the rationals, so the representatives are rational
   points; it is applied only when every argument of every equation is of
   sort real (an int argument would receive a rational representative where
   the input gives no meaning), and only to a query without parameters (a
   representative combining a parameter's coordinate with another would read
   it).

   Contract of [lumping]: [None] (no lumping) when a condition above fails or
   the walk meets anything it does not read; otherwise per equation [Some
   rows] the RREF basis of a space satisfying (1)-(2) (the whole space gives
   [c_f] the identity).  It reads the equations only. *)

(* [rref n rows]: the reduced row echelon basis of the span of [rows] in
   [Q^n] with its pivot columns *)
let rref n (rows : Q.t array list) : Q.t array array * int array =
  let m = Array.of_list (List.map rows ~f:Array.copy) in
  let r = ref 0 and piv = ref [] in
  for c = 0 to n - 1 do
    match
      Array.findi (Array.sub m ~pos:!r ~len:(Array.length m - !r)) ~f:(fun _ row -> not (Q.equal row.(c) Q.zero))
    with
    | None -> ()
    | Some (k, _) ->
        let p = !r + k in
        let tmp = m.(!r) in
        m.(!r) <- m.(p);
        m.(p) <- tmp;
        let pv = m.(!r).(c) in
        m.(!r) <- Array.map m.(!r) ~f:(fun x -> Q.div x pv);
        Array.iteri m ~f:(fun i row ->
            if i <> !r && not (Q.equal row.(c) Q.zero) then
              let f = row.(c) in
              m.(i) <- Array.map2_exn row m.(!r) ~f:(fun x y -> Q.sub x (Q.mul f y)));
        piv := c :: !piv;
        incr r
  done;
  (Array.sub m ~pos:0 ~len:!r, Array.of_list (List.rev !piv))

let lumping (preds : QFL.Pred.t array) ~pred_index : (Q.t array array * int array) array option =
  let k = Array.length preds in
  try
    Array.iter preds ~f:(fun (p : QFL.Pred.t) ->
        List.iter p.args ~f:(fun (_, s) -> if not (Term.is_real_sort s) then raise Not_affine));
    (* per equation: the forms (1) asks for, and its applications with each
       argument as [Ok (affine row, offset)] or [Error coordinates read] *)
    let walk (p : QFL.Pred.t) =
      let fargs = p.args in
      let n = List.length fargs in
      let coord j = Array.init n ~f:(fun c -> if c = j then Q.one else Q.zero) in
      let coords_of vars =
        List.filter_map (Set.to_list vars) ~f:(fun x ->
            List.findi fargs ~f:(fun _ (y, _) -> Ident.tvar_equal x y) |> Option.map ~f:(fun (j, _) -> coord j))
      in
      let needs = ref [] and apps = ref [] in
      let rec has_app (t : Term.t) =
        match t with
        | Term.FunApp (FVar (f, _, _), _, _) when Option.is_some (pred_index f) -> true
        | Term.FunApp (_, args, _) -> List.exists args ~f:has_app
        | _ -> false
      in
      let is_affine t = match affine_of fargs t with _l, _c -> true | exception Not_affine -> false in
      let leaf (t : Term.t) =
        match affine_of fargs t with
        | l, _ -> needs := l :: !needs
        | exception Not_affine -> needs := coords_of (Term.tvs_of t) @ !needs
      in
      let rec cond (phi : Formula.t) =
        match phi with
        | Formula.Atom ((Atom.True _ | Atom.False _), _) -> ()
        | Formula.Atom (Atom.App (Predicate.Psym _, [ a; b ], _), _) -> (
            match (affine_of fargs a, affine_of fargs b) with
            | (la, _), (lb, _) -> needs := Array.map2_exn la lb ~f:Q.sub :: !needs
            | exception Not_affine -> needs := coords_of (Formula.tvs_of phi) @ !needs)
        | Formula.UnaryOp (Formula.Not, a, _) -> cond a
        | Formula.BinaryOp ((Formula.And | Formula.Or | Formula.Imply | Formula.Iff | Formula.Xor), a, b, _) ->
            cond a;
            cond b
        | _ -> needs := coords_of (Formula.tvs_of phi) @ !needs
      in
      let rec body (t : Term.t) =
        match t with
        | Term.FunApp (FVar (f, _, _), args, _) when Option.is_some (pred_index f) ->
            let g = Option.value_exn (pred_index f) in
            if List.length args <> List.length preds.(g).args then raise Not_affine;
            apps :=
              ( g,
                Array.of_list
                  (List.map args ~f:(fun a ->
                       match affine_of fargs a with
                       | l, _ -> Ok l
                       | exception Not_affine -> Error (coords_of (Term.tvs_of a)))) )
              :: !apps
        | Term.FunApp (T_bool.IfThenElse, [ c; a; b ], _) ->
            cond (cond_of c);
            body a;
            body b
        (* an arithmetic reading of the state with no application: its
           linear part when it is affine (a coefficient [x - y] reads one
           form, not two coordinates), else its parts *)
        | Term.FunApp (_, _, _) when (not (has_app t)) && is_affine t -> leaf t
        | Term.FunApp
            ( ( T_real.RAdd | T_int.Add | T_real.RSub | T_int.Sub | T_real.RMul | T_int.Mul
              | T_real.RDiv ),
              [ a; b ],
              _ ) ->
            body a;
            body b
        | Term.FunApp ((T_real.RNeg | T_int.Neg | T_irb.IntToReal), [ a ], _) -> body a
        | _ when not (has_app t) -> leaf t
        | _ -> raise Not_affine
      in
      body p.body;
      List.iter (List.concat_map p.arg_constrs ~f:Formula.conjuncts_list_of) ~f:cond;
      (!needs, !apps)
    in
    let walked = Array.map preds ~f:walk in
    let arity i = List.length preds.(i).args in
    let w = Array.init k ~f:(fun i -> rref (arity i) (fst walked.(i))) in
    let changed = ref true in
    while !changed do
      changed := false;
      for f = 0 to k - 1 do
        let n = arity f in
        let extra =
          List.concat_map (snd walked.(f)) ~f:(fun (g, args) ->
              List.concat_map (Array.to_list (fst w.(g))) ~f:(fun phi ->
                  let aff = Array.create ~len:n Q.zero and others = ref [] in
                  Array.iteri args ~f:(fun m arg ->
                      if not (Q.equal phi.(m) Q.zero) then
                        match arg with
                        | Ok l -> Array.iteri l ~f:(fun c q -> aff.(c) <- Q.add aff.(c) (Q.mul phi.(m) q))
                        | Error cs -> others := cs @ !others);
                  aff :: !others))
        in
        let rows, piv = rref n (Array.to_list (fst w.(f)) @ extra) in
        if Array.length rows > Array.length (fst w.(f)) then (
          w.(f) <- (rows, piv);
          changed := true)
      done
    done;
    Some w
  with
  | Not_affine -> None
  | exn when not (Common.Timer.is_async exn) -> None

(* [canonical (rows, piv) vals]: [c_f(vals)], the representative with
   [psi_r(vals)] at pivot [p_r] and 0 elsewhere *)
let canonical ((rows, piv) : Q.t array array * int array) (vals : value array) : value array =
  if Array.length piv = Array.length vals then vals
  else
    let out = Array.create ~len:(Array.length vals) (Num Q.zero) in
    Array.iteri rows ~f:(fun r psi ->
        out.(piv.(r)) <-
          Num (Array.foldi psi ~init:Q.zero ~f:(fun c acc q -> if Q.equal q Q.zero then acc else Q.add acc (Q.mul q (num vals.(c))))));
    out

let prove ~(log : string Lazy.t -> unit) ?(certificate = false) (qfl : QFL.Problem.t) (query : QFL.Problem.check)
    : ([ `Valid | `Invalid ] * string, string) Result.t =
  Common.PhaseTime.with_phase "finite-table" @@ fun () ->
  Common.ActCensus.note "qfl.finite_table.entered";
  try
    if QFL.Problem.has_eparams query then decline "a query with existential parameters";
    let preds = Array.of_list qfl.preds in
    Array.iter preds ~f:(fun (p : QFL.Pred.t) ->
        (match p.kind with Predicate.Mu -> () | _ -> decline "a greatest fixpoint");
        if not (List.is_empty p.annots) then decline "an annotation");
    let pred_index f = Array.findi preds ~f:(fun _ (p : QFL.Pred.t) -> Ident.tvar_equal p.name f) |> Option.map ~f:fst in
    let params = query.params in
    let qenv : env = List.mapi params ~f:(fun j (x, _) -> (x, Sym j)) in
    let read what f = try f () with Reads_symbol -> decline "the %s reads a query parameter" what in
    let q0 =
      match pred_index query.name with
      | Some i -> i
      | None -> decline "an undefined function %s" (Ident.name_of_tvar query.name)
    in
    let s0 = read "query state" (fun () -> Array.of_list (List.map query.args ~f:(eval_num qenv))) in
    let bound = read "bound" (fun () -> num (eval_num qenv query.bound)) in
    (* the state bound: [max_states_ranked] where the ranking-shape gate
       proves the reachable set finite before enumerating it, [max_states]
       elsewhere *)
    let ranked =
      Array.for_all s0 ~f:(function Num _ -> true | Sym _ -> false) && ranked_shape preds ~pred_index q0
    in
    let state_bound = if ranked then max_states_ranked else max_states in
    Common.ActCensus.note (if ranked then "qfl.finite_table.ranked" else "qfl.finite_table.unranked");
    (* projection lumping (see [lumping]): [None] or the identity on every
       equation leaves the enumeration as it was *)
    let lump =
      if not (List.is_empty params) then None
      else
        match lumping preds ~pred_index with
        | Some w when Array.existsi w ~f:(fun i (_, piv) -> Array.length piv < List.length preds.(i).args) -> Some w
        | _ -> None
    in
    if Option.is_some lump then Common.ActCensus.note "qfl.finite_table.lumped";
    let canon (i, vals) =
      match lump with
      | Some w when Array.length vals = List.length preds.(i).args -> (i, canonical w.(i) vals)
      | _ -> (i, vals)
    in
    let left_conjuncts =
      match query.left with
      | None -> []
      | Some phi -> List.map (Formula.conjuncts_list_of phi) ~f:(fun c -> Formula.str_of c)
    in
    (* the declared domain at a state ([requires]): see the header *)
    let check_requires (p : QFL.Pred.t) (env : env) =
      List.iter (List.concat_map p.arg_constrs ~f:Formula.conjuncts_list_of) ~f:(fun conj ->
          match eval_bool env conj with
          | true -> ()
          | false -> decline "a reached state of %s is outside its requires %s" (Ident.name_of_tvar p.name) (Formula.str_of conj)
          | exception Reads_symbol ->
              let sub =
                Set.to_list (Formula.tvs_of conj)
                |> List.map ~f:(fun x ->
                       match lookup env x with
                       | Sym j ->
                           let y, s = List.nth_exn params j in
                           (x, Term.mk_var y s)
                       | Num _ -> decline "a requires mixing a query parameter with a state value: %s" (Formula.str_of conj))
              in
              let renamed = Formula.str_of (Formula.subst (Map.Poly.of_alist_exn sub) conj) in
              if not (List.mem left_conjuncts renamed ~equal:String.equal) then
                decline "a requires on a query parameter that the precondition does not state: %s" renamed)
    in
    (* the enumeration *)
    let key (i, vals) =
      String.concat ~sep:","
        (Int.to_string i :: Array.to_list (Array.map vals ~f:(function Num q -> Q.to_string q | Sym j -> "$" ^ Int.to_string j)))
    in
    let index = Hashtbl.create (module String) in
    let states = ref [] and count = ref 0 in
    let queue = Queue.create () in
    let add s =
      let s = canon s in
      let k = key s in
      match Hashtbl.find index k with
      | Some i -> i
      | None ->
          if !count >= state_bound then decline "more than %d reachable states" state_bound;
          if !count = max_states then Common.ActCensus.note "qfl.finite_table.ranked_beyond_unranked_bound";
          let i = !count in
          incr count;
          Hashtbl.set index ~key:k ~data:i;
          states := s :: !states;
          Queue.enqueue queue (i, s);
          i
    in
    let start = add (q0, s0) in
    (* per state: constant term and merged successors (index, weight) *)
    let bodies = Hashtbl.create (module Int) in
    while not (Queue.is_empty queue) do
      let i, (pi, vals) = Queue.dequeue_exn queue in
      let p = preds.(pi) in
      if List.length p.args <> Array.length vals then decline "an application of %s with a wrong arity" (Ident.name_of_tvar p.name);
      let env = List.mapi p.args ~f:(fun j (x, _) -> (x, vals.(j))) in
      check_requires p env;
      let l = read "body" (fun () -> eval_body ~pred_index env p.body) in
      if Q.lt l.c Q.zero then decline "a negative constant term at a reached state of %s" (Ident.name_of_tvar p.name);
      let succs = Hashtbl.create (module Int) in
      List.iter l.terms ~f:(fun (w, s) ->
          if Q.gt w Q.zero then
            let j = add s in
            Hashtbl.update succs j ~f:(function None -> w | Some w' -> Q.add w w'));
      Hashtbl.set bodies ~key:i ~data:(l.c, Hashtbl.to_alist succs |> List.sort ~compare:(fun (a, _) (b, _) -> Int.compare a b))
    done;
    let n = !count in
    let states = Array.of_list (List.rev !states) in
    let body i = Hashtbl.find_exn bodies i in
    (* the states reaching a positive constant along positive weights *)
    let preds_of = Array.create ~len:n [] in
    for i = 0 to n - 1 do
      List.iter (snd (body i)) ~f:(fun (j, _) -> preds_of.(j) <- i :: preds_of.(j))
    done;
    let good = Array.create ~len:n false in
    let stack = ref [] in
    for i = 0 to n - 1 do
      if Q.gt (fst (body i)) Q.zero then (good.(i) <- true; stack := i :: !stack)
    done;
    while not (List.is_empty !stack) do
      let i = List.hd_exn !stack in
      stack := List.tl_exn !stack;
      List.iter preds_of.(i) ~f:(fun k -> if not good.(k) then (good.(k) <- true; stack := k :: !stack))
    done;
    let zero_count = Array.count good ~f:not in
    (* Tarjan's components over the good states, emitted bottom up *)
    let x = Array.create ~len:n Q.zero in
    let idx = Array.create ~len:n (-1) and low = Array.create ~len:n 0 and on = Array.create ~len:n false in
    let counter = ref 0 and tstack = ref [] in
    let solve_component comp =
      let k = List.length comp in
      if k > max_component then decline "a strongly connected component of %d states (more than %d)" k max_component;
      let comp = Array.of_list comp in
      let pos = Hashtbl.create (module Int) in
      Array.iteri comp ~f:(fun a i -> Hashtbl.set pos ~key:i ~data:a);
      let a = Array.init k ~f:(fun r -> Array.init k ~f:(fun c -> if r = c then Q.one else Q.zero)) in
      let rhs = Array.init k ~f:(fun r -> fst (body comp.(r))) in
      Array.iteri comp ~f:(fun r i ->
          List.iter (snd (body i)) ~f:(fun (j, w) ->
              match Hashtbl.find pos j with
              | Some c -> a.(r).(c) <- Q.sub a.(r).(c) w
              | None -> rhs.(r) <- Q.add rhs.(r) (Q.mul w x.(j))));
      match solve a rhs with
      | None -> decline "an infinite value (a singular system on a component of %d states)" k
      | Some sol ->
          if Array.exists sol ~f:(fun v -> Q.lt v Q.zero) then
            decline "an infinite value (a negative solution on a component of %d states)" k;
          Array.iteri comp ~f:(fun r i -> x.(i) <- sol.(r))
    in
    let rec visit i =
      idx.(i) <- !counter;
      low.(i) <- !counter;
      incr counter;
      tstack := i :: !tstack;
      on.(i) <- true;
      List.iter (snd (body i)) ~f:(fun (j, _) ->
          if good.(j) then
            if idx.(j) < 0 then (visit j; low.(i) <- Int.min low.(i) low.(j))
            else if on.(j) then low.(i) <- Int.min low.(i) idx.(j));
      if low.(i) = idx.(i) then (
        let rec pop acc =
          match !tstack with
          | j :: rest ->
              tstack := rest;
              on.(j) <- false;
              if j = i then j :: acc else pop (j :: acc)
          | [] -> assert false
        in
        solve_component (pop []))
    in
    for i = 0 to n - 1 do
      if good.(i) && idx.(i) < 0 then visit i
    done;
    (* self-check of the table: an exact fixed point, non-negative, 0 off the
       good states *)
    for i = 0 to n - 1 do
      let c, succ = body i in
      let rhs = List.fold succ ~init:c ~f:(fun acc (j, w) -> Q.add acc (Q.mul w x.(j))) in
      if (not (Q.equal rhs x.(i))) || Q.lt x.(i) Q.zero || ((not good.(i)) && not (Q.equal x.(i) Q.zero)) then
        decline "the table failed its own check at a state (a defect of this route)"
    done;
    let v = x.(start) in
    let holds =
      match (query.kind, query.strict) with
      | QFL.Problem.UB, false -> Q.leq v bound
      | QFL.Problem.UB, true -> Q.lt v bound
      | QFL.Problem.LB, false -> Q.geq v bound
      | QFL.Problem.LB, true -> Q.gt v bound
    in
    (* an instance of the parameters satisfying the precondition, for an
       [invalid] *)
    let witness =
      if holds || List.is_empty params then None
      else
        let m = List.length params in
        if m > 8 then decline "an invalid bound over more than 8 parameters (no witness searched)";
        let rec points k = if k = 0 then [ [] ] else List.concat_map (points (k - 1)) ~f:(fun p -> [ Q.zero :: p; Q.one :: p; Q.minus_one :: p ]) in
        let sat pt =
          match query.left with
          | None -> true
          | Some phi -> (
              try eval_bool (List.map2_exn params pt ~f:(fun (x, _) q -> (x, Num q))) phi
              with Decline _ -> false)
        in
        match List.find (points m) ~f:sat with
        | Some pt -> Some (List.map2_exn params pt ~f:(fun (x, _) q -> (x, q)))
        | None -> decline "no instance of the precondition in {0, 1, -1}^%d for an invalid bound" m
    in
    let verdict = if holds then `Valid else `Invalid in
    let vstr = function `Valid -> "valid" | `Invalid -> "invalid" in
    log
      (lazy
        (sprintf "[finite-table] %s: value %s at the query state, bound %s, %d states (%d of value 0)%s\n" (vstr verdict)
           (Q.to_string v) (Q.to_string bound) n zero_count
           (if Option.is_some lump then ", lumped by projection" else "")));
    (if certificate then
       let open QflExpCert in
       let jval = function Num q' -> S (Q.to_string q') | Sym j -> O [ ("sym", S (Ident.name_of_tvar (fst (List.nth_exn params j)))) ] in
       emit
         (O
            [
              ("mode", S "finite_table");
              ("system", S (QFL.Problem.str_of qfl));
              ( "query",
                O
                  [
                    ("pred", S (Ident.name_of_tvar query.name));
                    ("args", L (Array.to_list (Array.map s0 ~f:jval)));
                    ("bound", q bound);
                    ("strict", B query.strict);
                    ("kind", S (match query.kind with QFL.Problem.UB -> "ub" | QFL.Problem.LB -> "lb"));
                    ("params", L (List.map params ~f:(fun (x, _) -> S (Ident.name_of_tvar x))));
                  ] );
              ( "states",
                L
                  (Array.to_list
                     (Array.mapi states ~f:(fun i (pi, vals) ->
                          L [ S (Ident.name_of_tvar preds.(pi).name); L (Array.to_list (Array.map vals ~f:jval)); q x.(i) ]))) );
              ( "lumping",
                match lump with
                | None -> Null
                | Some w ->
                    O
                      (Array.to_list
                         (Array.mapi w ~f:(fun i (rows, _) ->
                              ( Ident.name_of_tvar preds.(i).name,
                                L (Array.to_list (Array.map rows ~f:(fun psi -> L (Array.to_list (Array.map psi ~f:q))))) ))))
              );
              ("start", S (Int.to_string start));
              ("zero_count", S (Int.to_string zero_count));
              ("value", q v);
              ("verdict", S (vstr verdict));
              ( "witness",
                match witness with
                | None -> Null
                | Some w -> O (List.map w ~f:(fun (y, q') -> (Ident.name_of_tvar y, q q'))) );
            ]));
    let desc =
      sprintf "the exact least solution on the %d states reachable from the query state (finite table%s): %s there, %s %s"
        n (if Option.is_some lump then ", lumped by projection" else "") (Q.to_string v)
        (if holds then "within the bound" else "beyond the bound")
        (Q.to_string bound)
      ^
      match witness with
      | None -> ""
      | Some w ->
          sprintf "; at %s"
            (String.concat ~sep:", " (List.map w ~f:(fun (y, q') -> sprintf "%s = %s" (Ident.name_of_tvar y) (Q.to_string q'))))
    in
    Ok (verdict, desc)
  with Decline why -> Error why
