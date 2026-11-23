(* Reachable-point evaluation of a stochastic Horn system: the value of the
   least model at one point, bounded from below and from above by value
   iteration on the finitely many points the clauses reach from it.

   Setting.  The system is the one [StochasticHornSearch] reads: per
   predicate P a body built from top, bot, max, min, a case split on a
   quantifier-free real condition, a supremum over a real, an expectation
   over a draw, and applications P(t) with t polynomials over Q; its least
   model mu is the least fixed point of the operator F the bodies define on
   functions into [0, 1].  The query asks about mu_init(s0) against a
   rational threshold.

   Where it applies.  At a rational point x the value of a body depends
   only on the values of the predicates at the points its applications
   name there: a case split is decided by evaluating its condition at x, a
   max or a min combines two such dependencies, and an expectation over a
   draw z ~ pi on [lo, hi] is a finite weighted sum when every condition
   below it is linear in z (its sign is then constant between the rational
   roots, so the draw's interval splits into finitely many pieces, each
   weighted by the integral of the density over it) and no application
   below it mentions z.  That is how a discrete choice is written (a
   uniform draw with threshold conditions), so on a finite Markov chain or
   decision process (the probabilistic model checking benchmarks) the
   points reachable from s0 are its reachable states.  A supremum over a
   real, a condition of degree 2 or more in a drawn variable, an
   application whose argument mentions a drawn variable, a draw below a
   draw, and more reachable points than the configured cap are declined:
   then this module answers nothing and the symbolic search runs alone.

   What it computes, and why it is sound.  Let R be the set of points
   reachable from s0 (closed under the dependencies above) and F_R the
   operator F restricted to R: a function on R is mapped through the
   bodies, each body evaluated at its point with the dependencies read from
   the function.  Since the value at a point of R depends only on values at
   points of R, mu restricted to R is the least fixed point of F_R.
   - Lower: L_0 = 0 and each sweep replaces L(s), for s in R in a fixed
     order, by F_R(L)(s) rounded down to a multiple of 2^-grid (in place,
     Gauss-Seidel).  By induction every value stays at or below mu(s): F_R is
     monotone, the values it reads are at or below mu, and mu is a fixed
     point; rounding down keeps it below.  So L(s0) is a lower bound on
     mu(s0) (the Kleene iterates of the paper's lower iteration, evaluated at
     the reachable points only and rounded downwards).
   - Upper: U_0(s) = 1 where mu(s) > 0 and 0 where mu(s) = 0 (decided by the
     least fixed point of the Boolean abstraction: a body is positive when a
     positive constant is reached through max, both sides of a min, or a
     summand of positive weight), and each sweep replaces U(s) by F_R(U)(s)
     rounded up.  U_0 is a pre-fixed point (F_R(U_0) <= U_0); when U is one
     and on the grid, F_R(U)(s) <= U(s) rounded up stays <= U(s), and
     lowering one value keeps U a pre-fixed point by monotonicity, so every
     U reached is a pre-fixed point and mu <= U on R by Park's induction
     (the least fixed point lies below every pre-fixed point).  The answer
     "below" is given only after one more full exact check that the final
     U is a pre-fixed point, so it does not rest on this argument alone.
     The function equal to U on R and to 1 elsewhere is then an inductive
     upper bound of the whole system in the paper's sense (off R every value
     is at most 1, and on R the body reads only points of R).
   Value iteration from above converges to the greatest fixed point of F_R
   on the positive part, which can lie above mu where a maximum can choose
   to stay forever in a cycle (an end component).  So candidates are also
   proposed from below -- the iterate from below raised by a small eps,
   capped by the current upper bound -- and one is taken only when the exact
   check says it is a pre-fixed point.  Where the system has no maximum or
   minimum (a Markov chain) and value iteration is slow or stalls on the
   grid, its least fixed point is computed exactly by elimination
   ([solve_linear]) and taken after an exact fixed-point check.  When neither side answers, the
   upper side stalls above the threshold and this module answers nothing,
   which costs completeness only.

   Which systems are read.  The caller passes two readings of the problem's
   argument domains: [top] reads a point off its domain as 1 (above the
   problem's model, used for the upper side) and [bot] as 0 (below it, used
   for the lower side), so each side stays sound whatever the problem's
   values off the domains are.

   Budget.  The work is bounded by a count of point evaluations
   ([max_updates]) and of reachable points ([max_points]), both fixed by the
   configuration, never by the clock; an exhausted budget answers nothing. *)

open StochasticHornSearch

exception Decline of string

(* a body evaluated at one point: its value as a function of the values of
   the points it depends on *)
type lterm =
  | LC of Q.t
  | LMax of lterm * lterm
  | LMin of lterm * lterm
  | LSum of (Q.t * lterm) list
  | LRef of int

(* the reachable points of one reading, numbered in the order found *)
type table = {
  index : (string, int) Hashtbl.t;
  mutable terms : lterm array;  (** per point, its body there *)
  mutable count : int;
}

let key j (pt : Q.t array) =
  String.concat "," (string_of_int j :: Array.to_list (Array.map Q.to_string pt))

(* [univariate ~env ~var p]: [p] with every variable below [var] replaced
   by its value in [env]; a polynomial in [var] alone *)
let univariate ~(env : Q.t array) ~var p =
  let p = ref p in
  for w = var - 1 downto 0 do
    p := Cad.Poly.eval_var w env.(w) !p
  done;
  !p

(* the atoms' polynomials of every case-split condition in a body *)
let rec condition_polys acc = function
  | BTop | BBot | BCall _ -> acc
  | BOr (a, b) | BAnd (a, b) -> condition_polys (condition_polys acc a) b
  | BIte (c, a, b) ->
      condition_polys (condition_polys (Cad.Formula.polys c @ acc) a) b
  | BExists _ -> raise (Decline "a supremum over a real")
  | BRnd _ -> raise (Decline "a draw below a draw")

(* [integral p ~lo ~hi]: the integral of the univariate polynomial [p] (in
   variable [var]) over [lo, hi], exactly *)
let integral ~var p ~lo ~hi =
  let cs = Cad.Poly.coeffs_in var p in
  let prim x =
    let acc = ref Q.zero and xp = ref x in
    Array.iteri
      (fun i c ->
        let xi = !xp in
        xp := Q.mul !xp x;
        match c with
        | Cad.Poly.C c ->
            acc := Q.add !acc (Q.div (Q.mul c xi) (Q.of_int (i + 1)))
        | Cad.Poly.P _ ->
            raise (Decline "a density that mentions a state variable"))
      cs;
    !acc
  in
  Q.sub (prim hi) (prim lo)

(* [compile ?on_new sys tbl queue j pt]: the body of predicate [j] at the
   point [pt] as an [lterm]; a point it depends on that is new gets the next
   number, is passed to [on_new] (number, predicate, point) and is pushed on
   [queue] *)
let compile ?(on_new = fun _ _ _ -> ()) (sys : system) tbl queue ~max_points j
    (pt : Q.t array) =
  let point_id j' args =
    let k = key j' args in
    match Hashtbl.find_opt tbl.index k with
    | Some i -> i
    | None ->
        if tbl.count >= max_points then
          raise
            (Decline (Printf.sprintf "more than %d reachable points" max_points));
        let i = tbl.count in
        Hashtbl.replace tbl.index k i;
        tbl.count <- i + 1;
        on_new i j' args;
        Queue.push (i, j', args) queue;
        i
  in
  let rec go ~dom (env : Q.t array) = function
    | BTop -> LC Q.one
    | BBot -> LC Q.zero
    | BOr (a, b) -> LMax (go ~dom env a, go ~dom env b)
    | BAnd (a, b) -> LMin (go ~dom env a, go ~dom env b)
    | BIte (c, a, b) ->
        if Cad.Formula.eval_q (fun w -> env.(w)) c then go ~dom env a
        else go ~dom env b
    | BCall (j', ts) ->
        let args =
          Array.map
            (fun t ->
              if
                dom > Array.length pt && Cad.Poly.degree (Array.length pt) t > 0
              then
                raise
                  (Decline
                     "an application whose argument mentions a drawn variable");
              Cad.Poly.eval (fun w -> env.(w)) t)
            ts
        in
        LRef (point_id j' args)
    | BExists _ -> raise (Decline "a supremum over a real")
    | BRnd (r, a) ->
        if dom > Array.length pt then raise (Decline "a draw below a draw");
        let z = dom in
        let roots =
          List.filter_map
            (fun p ->
              let u = univariate ~env ~var:z p in
              match Cad.Poly.degree z u with
              | d when d <= 0 -> None
              | 1 -> (
                  let cs = Cad.Poly.coeffs_in z u in
                  match (cs.(0), cs.(1)) with
                  | Cad.Poly.C b, Cad.Poly.C a -> Some (Q.neg (Q.div b a))
                  | _ ->
                      raise
                        (Decline "a condition not linear in a drawn variable"))
              | _ ->
                  raise (Decline "a condition not linear in a drawn variable"))
            (condition_polys [] a)
        in
        let cuts =
          List.sort_uniq Q.compare
            (r.lo :: r.hi
            :: List.filter
                 (fun q -> Q.compare q r.lo > 0 && Q.compare q r.hi < 0)
                 roots)
        in
        let density = univariate ~env ~var:z r.density in
        let rec pieces acc = function
          | a1 :: (b1 :: _ as rest) ->
              let w = integral ~var:z density ~lo:a1 ~hi:b1 in
              let mid = Q.div (Q.add a1 b1) (Q.of_int 2) in
              let env' = Array.append env [| mid |] in
              let t = go ~dom:(dom + 1) env' a in
              pieces (if Q.sign w = 0 then acc else (w, t) :: acc) rest
          | _ -> List.rev acc
        in
        LSum (pieces [] cuts)
  in
  go ~dom:(Array.length pt) pt sys.bodies.(j)

(* ---------- an infinite reachable set, read from the shape ---------- *)

(* Counters.  A pair (j, k) -- argument k of predicate j -- is a counter
   when x_k enters body j only as x_k + c (c a rational constant) in the
   matching argument of a call whose own argument is a counter, and nowhere
   else that decides which points are reached: not in another argument of a
   call, not in a draw's density, not in a case-split condition with a call
   in either branch, and not in a condition that also mentions a drawn
   variable (its roots cut the draw's interval into pieces).  It may appear
   in a condition that only chooses between call-free values (a scored
   event).  [counter_classes sys] is the greatest such set, with its
   arguments grouped into classes: two counters are in one class when one is
   passed to the other by some call (union-find).
   Guarantees (translation invariance): for a vector d with one rational per
   class, write p + d for the point p of predicate j with each counter
   argument k raised by d(class(j, k)).  Then the points [compile] names from
   (j, p + d) are exactly those it names from (j, p), each raised by d (the
   successor's counters are the caller's plus constants; its other arguments
   and every condition and piece that decides which calls are reached, and
   their weights, do not read a counter), and [compile] declines at one iff
   it declines at the other (its declines read only the body's structure and
   the drawn-variable conditions).  So the reachable set of (j, p + d) is
   that of (j, p) raised by d. *)
let counter_classes (sys : system) =
  let module Pl = Cad.Poly in
  let np = Array.length sys.arity in
  let cand = Array.map (fun a -> Array.make a true) sys.arity in
  let changed = ref true in
  let drop j k =
    if k < sys.arity.(j) && cand.(j).(k) then (
      cand.(j).(k) <- false;
      changed := true)
  in
  let rec has_call = function
    | BCall _ -> true
    | BTop | BBot -> false
    | BOr (a, b) | BAnd (a, b) | BIte (_, a, b) -> has_call a || has_call b
    | BExists a | BRnd (_, a) -> has_call a
  in
  let shift k p =
    match Pl.sub p (Pl.var k) with Pl.C c -> Some c | Pl.P _ -> None
  in
  let rec scan j ~dom = function
    | BTop | BBot -> ()
    | BOr (a, b) | BAnd (a, b) ->
        scan j ~dom a;
        scan j ~dom b
    | BIte (c, a, b) ->
        let n = sys.arity.(j) in
        let ps = Cad.Formula.polys c in
        let call_below = has_call a || has_call b in
        List.iter
          (fun p ->
            let vs = Pl.vars p in
            let drawn = List.exists (fun w -> w >= n) vs in
            if call_below || drawn then List.iter (fun w -> drop j w) vs)
          ps;
        scan j ~dom a;
        scan j ~dom b
    | BExists a -> scan j ~dom:(dom + 1) a
    | BRnd (r, a) ->
        List.iter (fun w -> drop j w) (Pl.vars r.density);
        scan j ~dom:(dom + 1) a
    | BCall (j', ts) ->
        Array.iteri
          (fun k' t ->
            let vs = Pl.vars t in
            if k' < sys.arity.(j') && cand.(j').(k') then (
              (* a counter argument: exactly a counter of the caller plus a
                 constant *)
              match
                List.find_opt
                  (fun m ->
                    m < sys.arity.(j) && cand.(j).(m) && shift m t <> None)
                  vs
              with
              | Some _ -> ()
              | None ->
                  drop j' k';
                  List.iter (fun w -> drop j w) vs)
            else
              (* any other argument reads no counter *)
              List.iter (fun w -> drop j w) vs)
          ts
  in
  while !changed do
    changed := false;
    Array.iteri (fun j b -> scan j ~dom:sys.arity.(j) b) sys.bodies
  done;
  (* classes by union-find over the counters, numbered j * stride + k *)
  let stride = Array.fold_left max 1 sys.arity in
  let parent = Array.init (np * stride) Fun.id in
  let rec find x = if parent.(x) = x then x else find parent.(x) in
  let union a b =
    let ra = find a and rb = find b in
    if ra <> rb then parent.(ra) <- rb
  in
  let rec link j = function
    | BTop | BBot -> ()
    | BOr (a, b) | BAnd (a, b) | BIte (_, a, b) ->
        link j a;
        link j b
    | BExists a | BRnd (_, a) -> link j a
    | BCall (j', ts) ->
        Array.iteri
          (fun k' t ->
            if k' < sys.arity.(j') && cand.(j').(k') then
              List.iter
                (fun m ->
                  if m < sys.arity.(j) && cand.(j).(m) && shift m t <> None then
                    union ((j' * stride) + k') ((j * stride) + m))
                (Pl.vars t))
          ts
  in
  Array.iteri link sys.bodies;
  let any = Array.exists (Array.exists Fun.id) cand in
  (any, fun j k -> if cand.(j).(k) then Some (find ((j * stride) + k)) else None)

(* [pumped ~cls j p q]: whether q = p + d for a class vector d that is not
   zero (see [counter_classes]): every non-counter argument equal, counters
   of one class raised by one amount, and some counter raised *)
let pumped ~cls j (p : Q.t array) (q : Q.t array) =
  let by_class = Hashtbl.create 4 in
  let moved = ref false in
  let ok = ref true in
  Array.iteri
    (fun k pk ->
      if !ok then
        match cls j k with
        | None -> if not (Q.equal pk q.(k)) then ok := false
        | Some c -> (
            let d = Q.sub q.(k) pk in
            if not (Q.equal d Q.zero) then moved := true;
            match Hashtbl.find_opt by_class c with
            | Some d' -> if not (Q.equal d d') then ok := false
            | None -> Hashtbl.replace by_class c d))
    p;
  !ok && !moved

(* How many ancestors (in the order of discovery) a new point is compared
   with: the pumping cycles of the benchmarks are one call long; a longer one
   is still caught by the point cap. *)
let pump_ancestors = 64

(* [explore ?shape sys ~init ~s0 ~max_points]: the reachable points of [sys]
   from (init, s0) with their bodies; point 0 is (init, s0).
   With [shape], a new point is also compared with the chain
   of points through which it was first reached (up to [pump_ancestors] of
   them): when it is an ancestor raised by a nonzero class vector d of
   [counter_classes], the ancestor a reaches a + d, so by translation
   invariance a + d reaches a + 2d, and so on: the reachable set is
   infinite, so exploring it would end at the point cap whatever the cap.
   Then it declines at once, with the answer the cap would have given (this
   module answers nothing), without exploring up to the cap; the test reads
   only the points and the bodies, never the clock.  Without counters
   (every argument read by a guard, as in the finite models) the test is
   never run. *)
let explore ?(shape = false) (sys : system) ~init ~s0 ~max_points =
  let tbl = { index = Hashtbl.create 1024; terms = [||]; count = 0 } in
  let queue = Queue.create () in
  Hashtbl.replace tbl.index (key init s0) 0;
  tbl.count <- 1;
  Queue.push (0, init, s0) queue;
  let has_counters, cls =
    if shape then counter_classes sys else (false, fun _ _ -> None)
  in
  (* per point found: its predicate, its point and the point it was first
     reached from (-1 for the root) *)
  let origin : (int, int * Q.t array * int) Hashtbl.t = Hashtbl.create 1024 in
  Hashtbl.replace origin 0 (init, s0, -1);
  let on_new parent i j' args =
    if has_counters then (
      Hashtbl.replace origin i (j', args, parent);
      let rec up a n =
        if a >= 0 && n > 0 then
          match Hashtbl.find_opt origin a with
          | None -> ()
          | Some (ja, pa, pp) ->
              if ja = j' && pumped ~cls j' pa args then
                raise
                  (Decline
                     (Printf.sprintf
                        "infinitely many reachable points (%s: a counter \
                         argument grows along a cycle no guard reads)"
                        sys.names.(j')))
              else up pp (n - 1)
      in
      up parent pump_ancestors)
  in
  let terms = ref [] in
  while not (Queue.is_empty queue) do
    let i, j, pt = Queue.pop queue in
    terms :=
      (i, compile ~on_new:(on_new i) sys tbl queue ~max_points j pt) :: !terms
  done;
  let a = Array.make tbl.count (LC Q.zero) in
  List.iter (fun (i, t) -> a.(i) <- t) !terms;
  tbl.terms <- a;
  tbl

let rec eval (vals : Q.t array) = function
  | LC q -> q
  | LMax (a, b) -> Q.max (eval vals a) (eval vals b)
  | LMin (a, b) -> Q.min (eval vals a) (eval vals b)
  | LSum ws ->
      List.fold_left
        (fun acc (w, t) -> Q.add acc (Q.mul w (eval vals t)))
        Q.zero ws
  | LRef i -> vals.(i)

(* whether the least model is positive at each point: the least fixed point
   of the Boolean abstraction, by sweeps until nothing changes *)
let positive (terms : lterm array) =
  let pos = Array.make (Array.length terms) false in
  let rec b = function
    | LC q -> Q.sign q > 0
    | LMax (x, y) -> b x || b y
    | LMin (x, y) -> b x && b y
    | LSum ws -> List.exists (fun (w, t) -> Q.sign w > 0 && b t) ws
    | LRef i -> pos.(i)
  in
  let changed = ref true in
  while !changed do
    changed := false;
    for i = Array.length terms - 1 downto 0 do
      if (not pos.(i)) && b terms.(i) then (
        pos.(i) <- true;
        changed := true)
    done
  done;
  pos

(* [linear t]: [t] as c + sum a_j x_j when it has no maximum or minimum *)
let rec linear = function
  | LC q -> Some (q, [])
  | LRef j -> Some (Q.zero, [ (j, Q.one) ])
  | LMax _ | LMin _ -> None
  | LSum ws ->
      List.fold_left
        (fun acc (w, t) ->
          match (acc, linear t) with
          | Some (c, l), Some (c', l') ->
              Some
                ( Q.add c (Q.mul w c'),
                  List.map (fun (j, a) -> (j, Q.mul w a)) l' @ l )
          | _ -> None)
        (Some (Q.zero, []))
        ws

exception Too_large

(* [solve_linear terms pos ~max_entries]: the least fixed point of a system
   without maximum or minimum (a finite Markov chain), exactly, or [None]
   when some body has one.  At a point where the least fixed point is 0
   ([pos] false) the value is 0; on the others the equations
   x_i = c_i + sum_j a_ij x_j (j positive) have exactly one solution, because
   every positive point reaches a positive constant through summands of
   positive weight, so the chain restricted to the positive points leaves
   them with positive probability from everywhere, is transient, and
   I - A is invertible; the least fixed point satisfies these equations, so
   it is that solution.  Gaussian elimination in the order of the points,
   without pivoting: I - A is a nonsingular M-matrix, whose Schur complements
   keep positive diagonals.  Raises [Too_large] when the rows' nonzeros pass
   [max_entries] (fill-in). *)
let solve_linear (terms : lterm array) (pos : bool array) ~max_entries =
  let n = Array.length terms in
  let rows = Array.init n (fun _ -> Hashtbl.create 4) in
  let rhs = Array.make n Q.zero in
  let cols = Array.init n (fun _ -> Hashtbl.create 4) in
  let entries = ref 0 in
  let set r j a =
    if Q.sign a = 0 then (
      Hashtbl.remove rows.(r) j;
      Hashtbl.remove cols.(j) r)
    else (
      if not (Hashtbl.mem rows.(r) j) then (
        incr entries;
        if !entries > max_entries then raise Too_large);
      Hashtbl.replace rows.(r) j a;
      Hashtbl.replace cols.(j) r ())
  in
  let get r j = Option.value (Hashtbl.find_opt rows.(r) j) ~default:Q.zero in
  let ok =
    Array.for_all
      (fun x -> x)
      (Array.mapi
         (fun i t ->
           if not pos.(i) then (
             set i i Q.one;
             true)
           else
             match linear t with
             | None -> false
             | Some (c, l) ->
                 rhs.(i) <- c;
                 set i i Q.one;
                 List.iter
                   (fun (j, a) -> if pos.(j) then set i j (Q.sub (get i j) a))
                   l;
                 true)
         terms)
  in
  if not ok then None
  else (
    for k = 0 to n - 1 do
      let pk = get k k in
      if Q.sign pk = 0 then raise Too_large;
      let below =
        Hashtbl.fold
          (fun r () acc -> if r > k then r :: acc else acc)
          cols.(k) []
      in
      List.iter
        (fun r ->
          let f = Q.div (get r k) pk in
          Hashtbl.iter
            (fun j a -> if j <> k then set r j (Q.sub (get r j) (Q.mul f a)))
            (Hashtbl.copy rows.(k));
          set r k Q.zero;
          rhs.(r) <- Q.sub rhs.(r) (Q.mul f rhs.(k)))
        below
    done;
    let x = Array.make n Q.zero in
    for k = n - 1 downto 0 do
      let acc =
        Hashtbl.fold
          (fun j a acc -> if j > k then Q.sub acc (Q.mul a x.(j)) else acc)
          rows.(k) rhs.(k)
      in
      x.(k) <- Q.div acc (get k k)
    done;
    Some x)

let round ~grid ~up q =
  let scale = Z.shift_left Z.one grid in
  let n = Z.mul (Q.num q) scale in
  let z = if up then Z.cdiv n (Q.den q) else Z.fdiv n (Q.den q) in
  Q.make z scale

(* [solve ~top ~bot ~init ~s0 ~lower_ok ~at_least ~at_most]: bounds on
   mu_init(s0), iterated until [at_least l] accepts the lower bound l or
   [at_most u] the upper bound u (each says whether that bound answers the
   query), both sides stall, or the budget runs out.  Returns
   [`At_least l] (mu(s0) >= l), [`At_most u] (mu(s0) <= u) or [`Undecided].
   [lower_ok] is false where a lower bound may not be used (the caller's
   soundness conditions); then only the upper side runs.  Values are kept
   on the grid of multiples of 2^-64, so that their size stays bounded
   whatever the number of sweeps (2^-64 is far below any threshold written
   in decimals in the benchmarks, and a coarser grid only stalls earlier). *)
let solve ?(shape = false) ~max_points ~max_updates ~(top : system)
    ~(bot : system) ~init ~(s0 : Q.t array) ~lower_ok ~at_least ~at_most () =
  let note s = prerr_endline ("note: reachable points: " ^ s) in
  let grid = 64 in
  match
    let t_up = explore ~shape top ~init ~s0 ~max_points in
    let t_lo =
      if not lower_ok then None
      else if bot == top then Some t_up
      else Some (explore ~shape bot ~init ~s0 ~max_points)
    in
    (t_up, t_lo)
  with
  | exception Decline r ->
      note ("declined: " ^ r);
      `Undecided
  | exception e when not (Common.Timer.is_async e) ->
      (* an evaluation this module did not foresee (it only reads the
         system) costs the answer, never the run *)
      note ("declined: " ^ Printexc.to_string e);
      `Undecided
  | t_up, t_lo ->
      let n_up = t_up.count in
      note
        (Printf.sprintf "%d points (upper reading)%s" n_up
           (match t_lo with
           | Some t -> Printf.sprintf ", %d (lower reading)" t.count
           | None -> ""));
      let pos_up = positive t_up.terms in
      let up = Array.map (fun b -> if b then Q.one else Q.zero) pos_up in
      let lo = Option.map (fun t -> Array.make t.count Q.zero) t_lo in
      (* [guess]: the iteration from below on the upper reading's points,
         used only to propose candidate upper bounds (each checked exactly
         below), so it needs none of the lower side's conditions; it is the
         lower side itself when both readings are one system *)
      let guess =
        match (t_lo, lo) with
        | Some t, Some lo when t == t_up -> lo
        | _ -> Array.make n_up Q.zero
      in
      let guess_separate =
        match lo with Some lo -> lo != guess | None -> true
      in
      let updates = ref 0 and sweeps = ref 0 in
      (* points are numbered in the order found from s0, so a sweep from the
         last to the first visits a point's successors before it on an
         acyclic part and one sweep there is exact *)
      let sweep_up () =
        let changed = ref false in
        for i = n_up - 1 downto 0 do
          let x = round ~grid ~up:true (eval up t_up.terms.(i)) in
          if Q.compare x up.(i) < 0 then (
            up.(i) <- x;
            changed := true)
        done;
        updates := !updates + n_up;
        !changed
      in
      let sweep_lo () =
        match (t_lo, lo) with
        | Some t, Some lo ->
            let changed = ref false in
            for i = t.count - 1 downto 0 do
              let x = round ~grid ~up:false (eval lo t.terms.(i)) in
              if Q.compare x lo.(i) > 0 then (
                lo.(i) <- x;
                changed := true)
            done;
            updates := !updates + t.count;
            !changed
        | _ -> false
      in
      let sweep_guess () =
        if guess_separate then (
          let changed = ref false in
          for i = n_up - 1 downto 0 do
            let x = round ~grid ~up:false (eval guess t_up.terms.(i)) in
            if Q.compare x guess.(i) > 0 then (
              guess.(i) <- x;
              changed := true)
          done;
          updates := !updates + n_up;
          !changed)
        else false
      in
      (* the exact check that [f] is a pre-fixed point *)
      let prefixed_at f =
        let ok = ref true in
        Array.iteri
          (fun i t -> if !ok && Q.compare (eval f t) f.(i) > 0 then ok := false)
          t_up.terms;
        updates := !updates + n_up;
        !ok
      in
      let prefixed () = prefixed_at up in
      (* Optimistic candidates (the idea of Hartmanns and Kaminski's optimistic
         value iteration, CAV 2020, from memory, unverified): the iterate from
         below raised by eps, capped by the current upper bound, is checked
         exactly to be a pre-fixed point; if it is, it replaces the upper
         bound.  Why: iteration from above alone converges to the greatest
         fixed point, which lies above the least one where a maximum can stay
         in a cycle forever (M = max(M, 1/2): least 1/2, greatest 1), and the
         raised lower iterate is a pre-fixed point there.  An eps is tried
         only when the candidate's value at s0 would answer the query. *)
      let optimistic () =
        List.exists
          (fun k ->
            let eps = Q.make Z.one (Z.shift_left Z.one k) in
            let cand =
              Array.mapi
                (fun i g -> Q.min up.(i) (round ~grid ~up:true (Q.add g eps)))
                guess
            in
            at_most cand.(0)
            && prefixed_at cand
            &&
            (Array.blit cand 0 up 0 n_up;
             true))
          [ 4; 8; 16; 32 ]
      in
      (* the exact least fixed point of a Markov chain (no maximum or
         minimum), by [solve_linear]; taken only after the exact check that
         it is a fixed point of the evaluated system, and then it is the
         least one (see [solve_linear]).  Why: value iteration converges
         geometrically at the chain's rate, which can be 1 - 2^-N (the
         Haddad-Monmege chain is built so), and values below the grid round
         to 0 or stay at 1; the elimination needs no iteration. *)
      let exact_tried = ref false in
      let exact_on (t : table) =
        match
          solve_linear t.terms (positive t.terms) ~max_entries:2_000_000
        with
        | exception Too_large -> None
        | None -> None
        | Some x ->
            updates := !updates + (2 * t.count);
            if
              Array.for_all2 (fun term xi -> Q.equal (eval x term) xi) t.terms x
            then Some x
            else None
      in
      let exact () =
        exact_tried := true;
        match exact_on t_up with
        | None -> None
        | Some x -> (
            let l =
              match (t_lo, lo) with
              | Some t, Some _ when t == t_up -> Some x.(0)
              | Some t, Some _ -> Option.map (fun y -> y.(0)) (exact_on t)
              | _ -> None
            in
            match l with
            | Some l when lower_ok && at_least l -> Some (`At_least l)
            | _ -> if at_most x.(0) then Some (`At_most x.(0)) else None)
      in
      let rec loop () =
        incr sweeps;
        let cu = sweep_up () in
        let cl = sweep_lo () in
        let cg = sweep_guess () in
        let power_of_two = !sweeps land (!sweeps - 1) = 0 in
        let l = match lo with Some lo -> lo.(0) | None -> Q.zero in
        let u = up.(0) in
        let report what =
          note
            (Printf.sprintf
               "%s after %d sweeps (%d evaluations): mu(s0) in [%s, %s]" what
               !sweeps !updates (Q.to_string l) (Q.to_string u))
        in
        if lower_ok && at_least l then (
          report "decided";
          `At_least l)
        else if at_most u && prefixed () then (
          report "decided";
          `At_most u)
        else if
          (power_of_two || ((not cu) && (not cl) && not cg)) && optimistic ()
        then (
          let u = up.(0) in
          note
            (Printf.sprintf
               "decided by an optimistic candidate after %d sweeps (%d \
                evaluations): mu(s0) in [%s, %s]"
               !sweeps !updates (Q.to_string l) (Q.to_string u));
          `At_most u)
        else
          let stalled = (not cu) && (not cl) && not cg in
          let over = !updates >= max_updates in
          match
            if (not !exact_tried) && (stalled || over || !sweeps = 64) then
              exact ()
            else None
          with
          | Some a ->
              note
                (Printf.sprintf
                   "decided by the exact solution of the chain after %d sweeps \
                    (%d evaluations): mu(s0) = %s"
                   !sweeps !updates
                   (match a with `At_least v | `At_most v -> Q.to_string v));
              a
          | None ->
              if stalled then (
                report "stalled";
                `Undecided)
              else if over then (
                report "budget exhausted";
                `Undecided)
              else loop ()
      in
      loop ()
