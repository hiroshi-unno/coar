(* The faces of an arrangement of affine hyperplanes in Q^n, each with a
   rational point in it.

   An affine form is a.x + k with a in Q^n, k in Q.  For a list of
   nonconstant forms h_1 .. h_m (the planes), a face is a non-empty set
   { x : sign h_i(x) = s_i for every i } for a sign vector s in {-1, 0, 1}^m.
   The faces are relatively open convex sets and partition Q^n (and R^n).

   [faces ~n planes] returns every face, as its sign vector and a rational
   point of it, by adding the planes one at a time.  Each face F of the
   planes so far carries a point p in F; for the next plane h:
   - if h(p) <> 0, F splits iff h vanishes somewhere on F: a relatively open
     convex set on which h takes a value of each sign also contains a zero of
     h, and conversely if h(q) = 0 at q in F then the point q + eps (q - p),
     which lies in F for eps > 0 small enough because F is relatively open,
     has the sign opposite to h(p).  Whether h vanishes on F is decided
     exactly by Fourier-Motzkin elimination on F's sign conditions plus
     h = 0, which also gives q; the opposite face's point is
     q + eps (q - p) with eps computed exactly from F's strict conditions;
   - if h(p) = 0, F splits iff h is not constant on the affine hull of F
     (the solution set of F's equations): then for a direction d of that
     hull with h(d) <> 0 (a null-space vector of the equations' linear parts),
     p + eps d and p - eps d lie in F for eps small enough (computed exactly)
     and have the two strict signs, while p keeps sign 0; otherwise h is 0 on
     all of F.
   Every face so obtained is again relatively open and convex, and every
   non-empty sign class of the new plane list is one of them (each point of
   F has one of the three signs), so the result is complete.  Every point
   returned is re-checked against its face's sign vector; a failed check
   raises [Failure] (never seen; it would mean an arithmetic defect).

   Fourier-Motzkin here (as in [LinearCell], strict conditions only after
   the equations are solved): the equations are used to substitute one
   variable each; the strict inequalities are then projected variable by
   variable, a lower and an upper bound of the eliminated variable combining
   into one strict inequality of the others (both multipliers positive, so
   strictness is kept), duplicates by direction kept at their tightest; the
   system is feasible iff no constant inequality 0 < k with k <= 0 arises,
   and a point is read back variable by variable, each strictly inside the
   interval its bounds leave.

   Costs are bounded: more than [max_faces] faces, or a projection with more
   than [max_rows] inequalities, raises [Too_large]; a caller treats that as
   a refusal and uses another method. *)

type aff = { a : Q.t array; k : Q.t }

exception Too_large

let eval (h : aff) (x : Q.t array) =
  let s = ref h.k in
  (* global-ok: local to one call *)
  Array.iteri (fun i c -> if Q.sign c <> 0 then s := Q.add !s (Q.mul c x.(i))) h.a;
  !s

let lin_zero (h : aff) = Array.for_all (fun c -> Q.sign c = 0) h.a

let dot (a : Q.t array) (d : Q.t array) =
  let s = ref Q.zero in
  (* global-ok: local to one call *)
  Array.iteri (fun i c -> if Q.sign c <> 0 then s := Q.add !s (Q.mul c d.(i))) a;
  !s

let scale c (h : aff) = { a = Array.map (Q.mul c) h.a; k = Q.mul c h.k }

let add (g : aff) (h : aff) =
  { a = Array.mapi (fun i c -> Q.add c h.a.(i)) g.a; k = Q.add g.k h.k }

(* [of_poly n p]: the affine form of [p] when [p] has total degree at most
   one and mentions only variables below [n]; [None] otherwise. *)
let of_poly n (p : Poly.t) =
  if (not (LinearCell.is_linear_poly p)) || Poly.level p >= n then None
  else
    let a = Array.make n Q.zero in
    let rest = ref p in
    (* global-ok: local to one call *)
    for v = n - 1 downto 0 do
      let c, r = LinearCell.split v !rest in
      a.(v) <- c;
      rest := r
    done;
    match !rest with Poly.C k -> Some { a; k } | Poly.P _ -> None

let to_poly (h : aff) =
  let p = ref (Poly.const h.k) in
  (* global-ok: local to one call *)
  Array.iteri
    (fun i c -> if Q.sign c <> 0 then p := Poly.add !p (Poly.scale c (Poly.var i)))
    h.a;
  !p

(* [normalize h]: h scaled so that its first nonzero coefficient is 1; the
   same plane and, up to the sign of the scale, the same sign conditions.
   [None] for a constant form. *)
let normalize (h : aff) =
  match Array.find_opt (fun c -> Q.sign c <> 0) h.a with
  | None -> None
  | Some c -> Some (scale (Q.inv c) h)

let equal (g : aff) (h : aff) =
  Q.equal g.k h.k && Array.for_all2 Q.equal g.a h.a

let compare_lin (a : Q.t array) (b : Q.t array) =
  let n = Array.length a in
  let rec go i =
    if i >= n then 0
    else
      let c = Q.compare a.(i) b.(i) in
      if c <> 0 then c else go (i + 1)
  in
  go 0

module LinMap = Map.Make (struct
  type t = Q.t array

  let compare = compare_lin
end)

(* [project ~max_rows v rows]: strict inequalities g > 0 (each [aff]) with
   variable [v] eliminated; [None] when a constant one is false. *)
let project ~max_rows v (rows : aff list) =
  let pos, neg, zero =
    List.fold_left
      (fun (p, n, z) (g : aff) ->
        let c = Q.sign g.a.(v) in
        if c > 0 then (g :: p, n, z) else if c < 0 then (p, g :: n, z) else (p, n, g :: z))
      ([], [], []) rows
  in
  if List.length pos * List.length neg > max_rows then raise Too_large;
  let combined =
    List.concat_map
      (fun (gp : aff) ->
        List.map
          (fun (gn : aff) -> add (scale (Q.neg gn.a.(v)) gp) (scale gp.a.(v) gn))
          neg)
      pos
  in
  (* deduplicate by direction (scaled by the largest absolute coefficient),
     keeping the tightest constant; a constant inequality is decided *)
  let exception False in
  try
    let m =
      List.fold_left
        (fun m (g : aff) ->
          let mx = Array.fold_left (fun acc c -> Q.max acc (Q.abs c)) Q.zero g.a in
          if Q.sign mx = 0 then if Q.sign g.k > 0 then m else raise False
          else
            let g = scale (Q.inv mx) g in
            match LinMap.find_opt g.a m with
            | Some k when Q.leq k g.k -> m
            | _ -> LinMap.add g.a g.k m)
        LinMap.empty (zero @ combined)
    in
    Some (LinMap.fold (fun a k acc -> { a; k } :: acc) m [])
  with False -> None

(* [point ~max_rows n eqs strict]: a rational x with g(x) = 0 for every g in
   [eqs] and g(x) > 0 for every g in [strict], or [None] when there is none. *)
let point ~max_rows n (eqs : aff list) (strict : aff list) =
  let exception Infeasible in
  try
    (* solve the equations: each fixes one variable as an affine form of the
       others; later forms never mention an earlier pivot *)
    let subst_in (v, (e : aff)) (g : aff) =
      let c = g.a.(v) in
      if Q.sign c = 0 then g
      else
        let g' = add g (scale c e) in
        g'.a.(v) <- Q.zero;
        g'
    in
    let rec solve subs = function
      | [] -> subs
      | (g : aff) :: rest -> (
          let g = List.fold_left (fun g s -> subst_in s g) g (List.rev subs) in
          match
            List.find_opt (fun v -> Q.sign g.a.(v) <> 0) (List.init n (fun i -> n - 1 - i))
          with
          | None -> if Q.sign g.k = 0 then solve subs rest else raise Infeasible
          | Some v ->
              (* x_v = -(g - a_v x_v) / a_v *)
              let c = g.a.(v) in
              let e = scale (Q.neg (Q.inv c)) g in
              e.a.(v) <- Q.zero;
              solve ((v, e) :: subs) rest)
    in
    let subs = solve [] eqs in
    let pivots = List.map fst subs in
    let rows =
      List.filter_map
        (fun g ->
          let g = List.fold_left (fun g s -> subst_in s g) g (List.rev subs) in
          if lin_zero g then if Q.sign g.k > 0 then None else raise Infeasible
          else Some g)
        strict
    in
    (* project the free variables from the highest down, keeping each level *)
    let free = List.filter (fun v -> not (List.mem v pivots)) (List.init n (fun i -> n - 1 - i)) in
    let levels, _ =
      List.fold_left
        (fun (levels, rows) v ->
          match project ~max_rows v rows with
          | None -> raise Infeasible
          | Some rows' -> ((v, rows) :: levels, rows'))
        ([], rows) free
    in
    (* read the point back from the lowest free variable up *)
    let x = Array.make n Q.zero in
    List.iter
      (fun (v, rows) ->
        let lo = ref None and hi = ref None in
        (* global-ok: local to one call *)
        List.iter
          (fun (g : aff) ->
            let c = g.a.(v) in
            if Q.sign c <> 0 then (
              (* c x_v + rest > 0 *)
              let rest = Q.sub (eval g x) (Q.mul c x.(v)) in
              let b = Q.div (Q.neg rest) c in
              if Q.sign c > 0 then
                lo := Some (match !lo with Some l -> Q.max l b | None -> b)
              else hi := Some (match !hi with Some u -> Q.min u b | None -> b)))
          rows;
        x.(v) <-
          (match (!lo, !hi) with
          | None, None -> Q.zero
          | Some l, None -> Q.add (Q.of_bigint (Z.fdiv (Q.num l) (Q.den l))) Q.one
          | None, Some u -> Q.sub (Q.of_bigint (Z.cdiv (Q.num u) (Q.den u))) Q.one
          | Some l, Some u ->
              if Q.geq l u then raise Infeasible (* excluded by the projection *)
              else
                (* an integer strictly inside when there is one, else the midpoint *)
                let i = Q.add (Q.of_bigint (Z.fdiv (Q.num l) (Q.den l))) Q.one in
                if Q.lt i u then i else Q.div (Q.add l u) (Q.of_int 2)))
      levels;
    List.iter (fun (v, (e : aff)) -> x.(v) <- eval e x) subs;
    Some x
  with Infeasible -> None

(* [hull_direction n eqs h]: a vector d with g.a . d = 0 for every g in
   [eqs] and h.a . d <> 0, or [None] when h's linear part is a combination of
   the equations' (h constant on their solution set). *)
let hull_direction n (eqs : aff list) (h : aff) =
  (* reduced row echelon form of the equations' linear parts *)
  let m = Array.of_list (List.map (fun (g : aff) -> Array.copy g.a) eqs) in
  let nrows = Array.length m in
  let pivots = ref [] (* (row, column) *) and r = ref 0 in
  (* global-ok: local to one call *)
  for col = 0 to n - 1 do
    if !r < nrows then
      match List.find_opt (fun i -> Q.sign m.(i).(col) <> 0) (List.init (nrows - !r) (fun i -> !r + i)) with
      | None -> ()
      | Some i ->
          let t = m.(i) in
          m.(i) <- m.(!r);
          m.(!r) <- Array.map (fun c -> Q.div c t.(col)) t;
          for j = 0 to nrows - 1 do
            if j <> !r && Q.sign m.(j).(col) <> 0 then (
              let c = m.(j).(col) in
              m.(j) <- Array.mapi (fun l x -> Q.sub x (Q.mul c m.(!r).(l))) m.(j))
          done;
          pivots := (!r, col) :: !pivots;
          incr r
  done;
  let pivot_cols = List.map snd !pivots in
  let basis =
    List.filter_map
      (fun f ->
        if List.mem f pivot_cols then None
        else
          let d = Array.make n Q.zero in
          d.(f) <- Q.one;
          List.iter (fun (pr, pc) -> d.(pc) <- Q.neg m.(pr).(f)) !pivots;
          Some d)
      (List.init n Fun.id)
  in
  List.find_opt (fun d -> Q.sign (dot h.a d) <> 0) basis

type face = { sample : Q.t array; signs : int list (* reversed *); cons : (aff * int) list }

let check_face (f : face) =
  if not (List.for_all (fun (g, s) -> Q.sign (eval g f.sample) = s) f.cons) then
    failwith "Arrangement: a face's point violates its sign conditions"

(* [step] for one face and one plane: the faces it splits into *)
let step ~max_rows n (f : face) (h : aff) =
  let eqs = List.filter_map (fun (g, s) -> if s = 0 then Some g else None) f.cons in
  let strict =
    List.filter_map (fun (g, s) -> if s > 0 then Some g else if s < 0 then Some (scale Q.minus_one g) else None) f.cons
  in
  let ext s x = { sample = x; signs = s :: f.signs; cons = (h, s) :: f.cons } in
  let v = Q.sign (eval h f.sample) in
  if v <> 0 then
    match point ~max_rows n (h :: eqs) strict with
    | None -> [ ext v f.sample ]
    | Some q ->
        (* q + eps (q - p): every strict condition g of F stays positive when
           eps < g(q) / (g(p) - g(q)) wherever g(p) > g(q) *)
        let eps =
          List.fold_left
            (fun e g ->
              let gq = eval g q and gp = eval g f.sample in
              if Q.gt gp gq then Q.min e (Q.div gq (Q.sub gp gq)) else e)
            Q.one strict
        in
        let eps = Q.div eps (Q.of_int 2) in
        let x = Array.mapi (fun i qi -> Q.add qi (Q.mul eps (Q.sub qi f.sample.(i)))) q in
        [ ext v f.sample; ext 0 q; ext (-v) x ]
  else
    match hull_direction n eqs h with
    | None -> [ ext 0 f.sample ]
    | Some d ->
        (* p +- eps d: every strict condition g stays positive when
           eps |g.a . d| < g(p) *)
        let eps =
          List.fold_left
            (fun e g ->
              let gd = Q.abs (dot g.a d) in
              if Q.sign gd > 0 then Q.min e (Q.div (eval g f.sample) gd) else e)
            Q.one strict
        in
        let eps = Q.div eps (Q.of_int 2) in
        let at c = Array.mapi (fun i pi -> Q.add pi (Q.mul c d.(i))) f.sample in
        let s = Q.sign (dot h.a d) in
        [ ext 0 f.sample; ext s (at eps); ext (-s) (at (Q.neg eps)) ]

let faces ?(max_faces = 50_000) ?(max_rows = 50_000) ~n (planes : aff list) =
  let all =
    List.fold_left
      (fun faces h ->
        let next = List.concat_map (fun f -> step ~max_rows n f h) faces in
        if List.length next > max_faces then raise Too_large;
        next)
      [ { sample = Array.make n Q.zero; signs = []; cons = [] } ]
      planes
  in
  List.map
    (fun f ->
      check_face f;
      (Array.of_list (List.rev f.signs), f.sample))
    all
