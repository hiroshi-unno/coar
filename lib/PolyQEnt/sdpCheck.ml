(* An exact positivity check of polynomial entailments at fixed values of the
   unknowns, by a semidefinite programme solved in floating point and an
   exact rational check of its answer.

   The question.  With every unknown fixed to a rational value, a
   constraint of the native encoder ([Native]) is a closed formula over its
   universals.  It is brought to clauses; a clause [l_1 \/ ... \/ l_n] is
   certified when, for some literal [l_t] taken as the conclusion and the
   others negated onto the premise, every resulting case
   [f_1 >< 0 /\ ... /\ f_k >< 0 => g >< 0] ([><] is [>=] or [>]) has a
   certificate

     g = sum_a l_a m_a + z^T Q_0 z + sum_i (z^T Q_i z) f_i,
         l_a >= 0, Q_0 and every Q_i positive semidefinite              (C)

   ([m_a] the products of at most [d] premise atoms, Handelman's form; [z]
   the monomials of degree at most [P/2] in the case's universals, Putinar's
   form, "Positive polynomials on compact semi-algebraic sets", Indiana Univ.
   Math. J. 42(3), 1993), with a strict product of positive weight for a
   strict conclusion; or, failing that, a certificate that the premise is
   empty: (C) with [g = 0] and the weights of the strict products summing
   to 1.  Every literal is tried as the conclusion, a superset of the
   encoder's choice (its first).

   With the unknowns fixed, (C) is linear in [(l, Q)]: a semidefinite
   feasibility problem.  It is written in SDPA sparse format and solved by
   CSDP (Borchers, "CSDP, a C library for semidefinite programming", Optim.
   Methods Softw. 11(1-4):613-623, 1999, https://doi.org/10.1080/10556789908805765),
   run as a separate program on a file, never linked; with a zero objective
   its interior-point method approaches the analytic centre of the feasible
   set.  The floating answer decides nothing by itself.  It is turned into a
   certificate by the method of Peyrl and Parrilo ("Computing sum of squares
   decompositions with rational coefficients", Theoret. Comput. Sci.
   409(2):269-281, 2008, https://doi.org/10.1016/j.tcs.2008.09.025): round
   every entry to a rational of denominator [2^k], fix to 0 the Handelman
   weights below a tolerance, project the point orthogonally onto the affine
   space of the coefficient identities in exact rational arithmetic
   ([w + A^T (A A^T)^+ (b - A w)]), and check the result.  Where the solver's
   point lies on a face of the cone (a Gram block forced singular, which
   plain rounding leaves), each block is restricted to [Q = V R V^T], [V] the
   rounded eigenvectors of the floating block above a relative threshold, and
   [R] is found by the same projection.

   Contract.  [check_formula] returns [Certified] only when every clause of
   the formula, at the given values, has been given a certificate that
   passed this exact check: every Handelman weight [>= 0], every Gram block
   ([Q], or [R] with [Q = V R V^T]) positive semidefinite by an exact
   [L D L^T] factorisation over the rationals with diagonal pivoting (a zero
   pivot requires its whole remaining row to be zero), a strict product of
   positive weight for a strict conclusion (and for the emptiness form), and
   the right-hand side of (C) re-expanded as a polynomial and found equal to
   [g].  Then the formula holds at every real point of its universals, so at
   every integer point too: at a point of the premise every product [m_a] is
   [>= 0] (and [> 0] when its factors are strict), [z^T Q z >= 0] for [Q]
   semidefinite, and [f_i >= 0], so [g >= 0], [> 0] with the strict weight;
   and an emptiness certificate reads [0 >= (a positive number)] at any
   point of its premise, so there is none.  The trusted base is the rational
   arithmetic and the polynomial re-expansion here; neither CSDP nor its
   tolerances are trusted.  A premise [is_int x] is left out of the premise,
   which only weakens it.  Any failure -- an unreadable formula, no CSDP,
   CSDP's failure or time-out, a rounding that does not pass -- is
   [Not_certified]: it says nothing about the formula (the degree-bounded
   certificate space is incomplete), never that it is false. *)
open Core
open Common
open Ast.LogicOld

let ( let* ) r f = Result.bind r ~f

module P = Native.P
module Mono = Native.Mono

(* ---------------------------------------------------------------- *)
(* exact linear algebra over the rationals *)

(* [psd q]: whether the symmetric rational matrix [q] is positive
   semidefinite, by [L D L^T] with the largest remaining diagonal entry as
   pivot; a zero pivot (so every remaining diagonal entry [<= 0]) requires
   the whole remaining submatrix to be zero.  Exact: a negative diagonal
   entry of a Schur complement, or a non-zero entry beside a zero diagonal
   one, is a witness that the matrix is not semidefinite. *)
let psd (q : Q.t array array) : (unit, string) Result.t =
  let n = Array.length q in
  let a = Array.map q ~f:Array.copy in
  let rec loop rem =
    match rem with
    | [] -> Ok ()
    | r0 :: _ ->
        let piv =
          List.fold rem ~init:r0 ~f:(fun b i ->
              if Q.gt a.(i).(i) a.(b).(b) then i else b)
        in
        let d = a.(piv).(piv) in
        if Q.lt d Q.zero then Error "negative diagonal"
        else if Q.equal d Q.zero then
          if
            List.for_all rem ~f:(fun i ->
                List.for_all rem ~f:(fun j -> Q.equal a.(i).(j) Q.zero))
          then Ok ()
          else Error "zero pivot with a non-zero entry"
        else
          let rem = List.filter rem ~f:(fun i -> i <> piv) in
          List.iter rem ~f:(fun i ->
              if not (Q.equal a.(i).(piv) Q.zero) then
                let f = Q.div a.(i).(piv) d in
                List.iter rem ~f:(fun j ->
                    a.(i).(j) <- Q.sub a.(i).(j) (Q.mul f a.(piv).(j))));
          loop rem
  in
  loop (List.range 0 n)

(* [solve_consistent m r]: some solution of [m w = r] by Gauss-Jordan
   elimination (free variables 0), or [None] when the system is
   inconsistent *)
let solve_consistent (m : Q.t array array) (r : Q.t array) : Q.t array option
    =
  let n = Array.length m in
  let cols = if n = 0 then 0 else Array.length m.(0) in
  let a = Array.init n ~f:(fun i -> Array.append m.(i) [| r.(i) |]) in
  let pivots = ref [] in
  let row = ref 0 in
  let col = ref 0 in
  while !row < n && !col < cols do
    (match
       List.find (List.range !row n) ~f:(fun i ->
           not (Q.equal a.(i).(!col) Q.zero))
     with
    | None -> ()
    | Some p ->
        let tmp = a.(!row) in
        a.(!row) <- a.(p);
        a.(p) <- tmp;
        let pv = a.(!row).(!col) in
        a.(!row) <- Array.map a.(!row) ~f:(fun x -> Q.div x pv);
        for i = 0 to n - 1 do
          if i <> !row && not (Q.equal a.(i).(!col) Q.zero) then (
            let f = a.(i).(!col) in
            let pr = a.(!row) in
            a.(i) <- Array.mapi a.(i) ~f:(fun j x -> Q.sub x (Q.mul f pr.(j))))
        done;
        pivots := (!row, !col) :: !pivots;
        incr row);
    incr col
  done;
  if
    List.exists (List.range !row n) ~f:(fun i ->
        not (Q.equal a.(i).(cols) Q.zero))
  then None
  else
    let w = Array.create ~len:cols Q.zero in
    List.iter !pivots ~f:(fun (i, c) -> w.(c) <- a.(i).(cols));
    Some w

(* [x] rounded to the nearest multiple of [2^-k]; [None] for a value that is
   not finite *)
let rationalise x k =
  if not (Float.is_finite x) then None
  else
    Some
      (Q.make
         (Z.of_float (Float.round_nearest (Float.ldexp x k)))
         (Z.shift_left Z.one k))

(* [project a b w]: [w] moved orthogonally onto [{w | a w = b}] in exact
   arithmetic, [w + a^T y] for any [y] with [(a a^T) y = b - a w] (every such
   [y] gives the same [a^T y]); [None] when the identities are inconsistent *)
let project (a : Q.t array array) (b : Q.t array) (w : Q.t array) =
  let m = Array.length a in
  let nv = Array.length w in
  let dot row =
    let s = ref Q.zero in
    for t = 0 to nv - 1 do
      if not (Q.equal row.(t) Q.zero) then s := Q.add !s (Q.mul row.(t) w.(t))
    done;
    !s
  in
  let res = Array.init m ~f:(fun i -> Q.sub b.(i) (dot a.(i))) in
  if Array.for_all res ~f:(fun x -> Q.equal x Q.zero) then Some w
  else
    let nz =
      Array.map a ~f:(fun row ->
          List.filter (List.range 0 nv) ~f:(fun t ->
              not (Q.equal row.(t) Q.zero)))
    in
    let aat =
      Array.init m ~f:(fun i ->
          Array.init m ~f:(fun j ->
              List.fold nz.(i) ~init:Q.zero ~f:(fun s t ->
                  Q.add s (Q.mul a.(i).(t) a.(j).(t)))))
    in
    match solve_consistent aat res with
    | None -> None
    | Some y ->
        let w = Array.copy w in
        for i = 0 to m - 1 do
          if not (Q.equal y.(i) Q.zero) then
            List.iter nz.(i) ~f:(fun t ->
                w.(t) <- Q.add w.(t) (Q.mul a.(i).(t) y.(i)))
        done;
        Some w

(* eigenvalues and eigenvectors (the columns of the second result) of a
   small symmetric float matrix, by cyclic Jacobi rotations; used only to
   choose the face [V] of a block, which the exact check does not trust *)
let jacobi_eig (x : float array array) =
  let n = Array.length x in
  let a = Array.map x ~f:Array.copy in
  let v =
    Array.init n ~f:(fun i -> Array.init n ~f:(fun j -> if i = j then 1. else 0.))
  in
  let off () =
    let s = ref 0. in
    for i = 0 to n - 1 do
      for j = 0 to n - 1 do
        if i <> j then s := !s +. (a.(i).(j) *. a.(i).(j))
      done
    done;
    !s
  in
  let sweep = ref 0 in
  while !sweep < 60 && Float.(off () >= 1e-30) do
    incr sweep;
    for p = 0 to n - 1 do
      for q = p + 1 to n - 1 do
        if Float.(abs a.(p).(q) >= 1e-300) then (
          let th = (a.(q).(q) -. a.(p).(p)) /. (2. *. a.(p).(q)) in
          let t =
            (if Float.(th >= 0.) then 1. else -1.)
            /. (Float.abs th +. Float.sqrt ((th *. th) +. 1.))
          in
          let c = 1. /. Float.sqrt ((t *. t) +. 1.) in
          let s = t *. c in
          for k = 0 to n - 1 do
            let akp = a.(k).(p) and akq = a.(k).(q) in
            a.(k).(p) <- (c *. akp) -. (s *. akq);
            a.(k).(q) <- (s *. akp) +. (c *. akq)
          done;
          for k = 0 to n - 1 do
            let apk = a.(p).(k) and aqk = a.(q).(k) in
            a.(p).(k) <- (c *. apk) -. (s *. aqk);
            a.(q).(k) <- (s *. apk) +. (c *. aqk)
          done;
          for k = 0 to n - 1 do
            let vkp = v.(k).(p) and vkq = v.(k).(q) in
            v.(k).(p) <- (c *. vkp) -. (s *. vkq);
            v.(k).(q) <- (s *. vkp) +. (c *. vkq)
          done)
      done
    done
  done;
  (Array.init n ~f:(fun i -> a.(i).(i)), v)

(* ---------------------------------------------------------------- *)
(* the certificate system of one case *)

(* a Gram block: [z^T Q z] times [mult], [z] the monomials [basis] *)
type block = { basis : Mono.t array; mult : P.t; label : string }

(* a coefficient identity: the weights' and the Gram entries' coefficients
   (an entry [(b, j, k)] with [j <= k] of block [b], read as the symmetric
   pair) must sum to [rhs] *)
type row = {
  lpc : (int * Q.t) list;
  blc : ((int * int * int) * Q.t) list;
  rhs : Q.t;
}

type system = {
  lp : (P.t * bool) array;
      (** the Handelman products and whether all their factors are strict *)
  blocks : block array;
  goal : P.t;
  strict : bool;
  rows : row array;
}

let total_degree = P.degree_in (fun _ -> true)

let vars_of (ps : P.t list) =
  List.dedup_and_sort ~compare:String.compare
  @@ List.concat_map ps ~f:(fun p ->
         List.concat_map (Map.Poly.keys p) ~f:(List.map ~f:fst))

(* the monomials of degree at most [d] over [vars] *)
let rec monos vars d =
  match vars with
  | [] -> [ Mono.one ]
  | x :: rest ->
      List.concat_map (List.range 0 (d + 1)) ~f:(fun e ->
          List.map (monos rest (d - e)) ~f:(fun m ->
              if e = 0 then m else Mono.mul [ (x, e) ] m))

(* a key no polynomial has: the row of the emptiness normalisation *)
let norm_key : Mono.t = [ (" norm", 0) ]

(* [rows_of lp blocks goal ~normalise]: the identities of (C); with
   [normalise], also the strict weights summing to 1 (a row that is no
   coefficient of a polynomial).  [Error] when a monomial of the goal is
   reached by no multiplier *)
let rows_of lp blocks goal ~normalise =
  let tbl = ref Map.Poly.empty in
  let upd m f =
    tbl :=
      Map.Poly.update !tbl m ~f:(fun o ->
          f (Option.value o ~default:(Map.Poly.empty, Map.Poly.empty, Q.zero)))
  in
  let addq q = function None -> q | Some p -> Q.add p q in
  Map.Poly.iteri goal ~f:(fun ~key ~data ->
      upd key (fun (l, b, r) -> (l, b, Q.add r data)));
  Array.iteri lp ~f:(fun k (p, _) ->
      Map.Poly.iteri p ~f:(fun ~key ~data ->
          upd key (fun (l, b, r) -> (Map.Poly.update l k ~f:(addq data), b, r))));
  Array.iteri blocks ~f:(fun bi { basis; mult; _ } ->
      let n = Array.length basis in
      for j = 0 to n - 1 do
        for k = j to n - 1 do
          let bb = Mono.mul basis.(j) basis.(k) in
          Map.Poly.iteri mult ~f:(fun ~key:mm ~data:c ->
              upd (Mono.mul bb mm) (fun (l, b, r) ->
                  (l, Map.Poly.update b (bi, j, k) ~f:(addq c), r)))
        done
      done);
  if normalise then
    upd norm_key (fun (l, b, _) ->
        ( Array.foldi lp ~init:l ~f:(fun k l (_, s) ->
              if s then Map.Poly.update l k ~f:(addq Q.one) else l),
          b,
          Q.one ));
  let nonzero m =
    List.filter (Map.Poly.to_alist m) ~f:(fun (_, q) -> not (Q.equal q Q.zero))
  in
  Map.Poly.fold !tbl ~init:(Ok []) ~f:(fun ~key:_ ~data:(l, b, r) acc ->
      match acc with
      | Error _ -> acc
      | Ok rows -> (
          match (nonzero l, nonzero b) with
          | [], [] ->
              if Q.equal r Q.zero then acc
              else Error "a monomial of the conclusion that no multiplier reaches"
          | lpc, blc -> Ok ({ lpc; blc; rhs = r } :: rows)))
  |> Result.map ~f:(fun rows -> Array.of_list (List.rev rows))

(* [build ~degree ~sos ~putinar atoms target]: the system (C) of one case;
   [target = None] asks the emptiness certificate (products of degree 1, the
   strict weights normalised).  The shape is the native encoder's
   ([Native.encode]): products of at most [max degree (deg g)] atoms
   ([Native.products]), with [sos] a sum-of-squares addend over the
   conclusion's universals at half its degree, with [putinar >= 2] a Gram
   multiplier of degree [putinar] for 1 and for each premise atom, each
   block left out above 12 monomials *)
let build ~degree ~sos ~putinar (atoms : Native.patom list) target =
  match target with
  | None ->
      let lp = Array.of_list (Native.products ~xdeg:total_degree 1 atoms) in
      Result.map (rows_of lp [||] P.zero ~normalise:true) ~f:(fun rows ->
          { lp; blocks = [||]; goal = P.zero; strict = true; rows })
  | Some (g, strict) ->
      let gdeg = total_degree g in
      let d = Int.max degree gdeg in
      let lp = Array.of_list (Native.products ~xdeg:total_degree d atoms) in
      let addend =
        if sos && gdeg >= 2 then
          let b = Array.of_list (monos (vars_of [ g ]) (gdeg / 2)) in
          if Array.length b <= 12 then [ { basis = b; mult = P.one; label = "sos" } ]
          else []
        else []
      in
      let putinar_blocks =
        if putinar < 2 then []
        else
          let b =
            Array.of_list
              (monos
                 (vars_of (g :: List.map atoms ~f:(fun a -> a.Native.p)))
                 (putinar / 2))
          in
          if Array.length b > 12 then []
          else
            (if List.is_empty addend then
               [ { basis = b; mult = P.one; label = "h0" } ]
             else [])
            @ List.mapi atoms ~f:(fun i a ->
                  { basis = b; mult = a.Native.p; label = sprintf "h%d" (i + 1) })
      in
      let blocks = Array.of_list (addend @ putinar_blocks) in
      Result.map (rows_of lp blocks g ~normalise:false) ~f:(fun rows ->
          { lp; blocks; goal = g; strict; rows })

(* ---------------------------------------------------------------- *)
(* SDPA output, CSDP, and its solution *)

let float_str q = sprintf "%.17g" (Q.to_float q)

(* the system in SDPA sparse format: one constraint per row, the Gram
   blocks first and the Handelman weights as one diagonal block last, a zero
   objective *)
let sdpa_of s =
  let nb = Array.length s.blocks in
  let nlp = Array.length s.lp in
  let buf = Buffer.create 4096 in
  let pr fmt = Printf.bprintf buf fmt in
  pr "%d\n%d\n" (Array.length s.rows) (nb + if nlp > 0 then 1 else 0);
  pr "%s\n"
    (String.concat ~sep:" "
       (Array.to_list
          (Array.map s.blocks ~f:(fun b -> Int.to_string (Array.length b.basis)))
       @ if nlp > 0 then [ Int.to_string (-nlp) ] else []));
  pr "%s\n"
    (String.concat ~sep:" "
       (Array.to_list (Array.map s.rows ~f:(fun r -> float_str r.rhs))));
  Array.iteri s.rows ~f:(fun ci r ->
      List.iter r.blc ~f:(fun ((bi, j, k), c) ->
          pr "%d %d %d %d %s\n" (ci + 1) (bi + 1) (j + 1) (k + 1) (float_str c));
      List.iter r.lpc ~f:(fun (k, c) ->
          pr "%d %d %d %d %s\n" (ci + 1) (nb + 1) (k + 1) (k + 1) (float_str c)));
  Buffer.contents buf

(* the primal matrix [X] of a CSDP solution file: per Gram block its
   symmetric entries, and the diagonal of the weights' block *)
let read_solution s text =
  let xs =
    Array.map s.blocks ~f:(fun b ->
        let n = Array.length b.basis in
        Array.make_matrix ~dimx:n ~dimy:n 0.)
  in
  let ls = Array.create ~len:(Array.length s.lp) 0. in
  let nb = Array.length s.blocks in
  List.iteri (String.split_lines text) ~f:(fun i line ->
      if i > 0 then
        match
          String.split line ~on:' '
          |> List.filter ~f:(fun t -> not (String.is_empty t))
        with
        | [ "2"; b; j; k; v ] -> (
            let num = String.tr ~target:'D' ~replacement:'E' v in
            match
              ( Int.of_string_opt b,
                Int.of_string_opt j,
                Int.of_string_opt k,
                Float.of_string_opt num )
            with
            | Some b, Some j, Some k, Some v ->
                let b = b - 1 and j = j - 1 and k = k - 1 in
                if b < nb then (
                  if j < Array.length xs.(b) && k < Array.length xs.(b) then (
                    xs.(b).(j).(k) <- v;
                    xs.(b).(k).(j) <- v))
                else if j < Array.length ls then ls.(j) <- v
            | _ -> ())
        | _ -> ());
  (xs, ls)

type stats = {
  mutable csdp_calls : int;
  mutable csdp_secs : float;
  mutable by_constant : int;  (** clauses true at the values, no SDP *)
  mutable by_lp : int;  (** cases certified by the Handelman weights alone *)
  mutable by_sdp : int;  (** cases certified with Gram blocks, plain rounding *)
  mutable by_face : int;  (** cases certified with face-restricted blocks *)
  mutable by_emptiness : int;  (** cases certified by an empty premise *)
  mutable failures : string list;  (** newest first, a few kept *)
}

let new_stats () =
  {
    csdp_calls = 0;
    csdp_secs = 0.;
    by_constant = 0;
    by_lp = 0;
    by_sdp = 0;
    by_face = 0;
    by_emptiness = 0;
    failures = [];
  }

(* every case's CSDP run is bounded: its problems are a few blocks of at most
   12 rows each, solved in milliseconds on the inputs measured, so a run
   that is still going after this long has met a numerical difficulty, and
   the case is left not certified *)
let csdp_wall_s = 60

(* [run_csdp ~csdp stats s]: CSDP's primal solution of [s], or why there is
   none; CSDP's exit status 0 (solved) and 3 (solved to reduced accuracy)
   are read, any other is a failure.  CSDP runs single-threaded, as a
   separate process ([ExternalSmt.ExtProcess.run_with_status]: an
   asynchronous exception kills it and is re-raised) *)
let run_csdp ~csdp stats s =
  let sol = Filename_unix.temp_file "coar_sdp" ".sol" in
  Timer.protect
    ~finally:(fun () -> try Core_unix.unlink sol with Core_unix.Unix_error _ -> ())
    (fun () ->
      let t = Core_unix.gettimeofday () in
      let _, status =
        ExternalSmt.ExtProcess.run_with_status ~bin:"/bin/sh"
          ~args:[ "-c"; "OMP_NUM_THREADS=1 exec \"$0\" \"$2\" \"$1\""; csdp; sol ]
          ~wall_s:csdp_wall_s ~suffix:".dat-s" ~prefix:"coar_sdp" (sdpa_of s)
      in
      stats.csdp_calls <- stats.csdp_calls + 1;
      stats.csdp_secs <- stats.csdp_secs +. (Core_unix.gettimeofday () -. t);
      match status with
      | Ok () | Error (`Exit_non_zero 3) -> (
          match In_channel.read_all sol with
          | text when not (String.is_empty text) -> Ok (read_solution s text)
          | _ -> Error "CSDP wrote no solution"
          | exception exn_ when not (Timer.is_async exn_) ->
              Error "CSDP wrote no solution")
      | Error (`Exit_non_zero n) -> Error (sprintf "CSDP exit status %d" n)
      | Error (`Signal _) -> Error "CSDP stopped by a signal")

(* ---------------------------------------------------------------- *)
(* the exact check of a floating answer *)

(* [verify s lpv qs]: the conditions of the contract on a rational
   candidate: weights [>= 0], blocks semidefinite, a strict weight for a
   strict goal, and (C) re-expanded equal to the goal.  The emptiness row
   is not a polynomial coefficient and is not re-expanded; it is needed
   only to steer the solver away from 0, and the strictness test is what
   the soundness argument uses. *)
let verify s (lpv : Q.t array) (qs : Q.t array array array) =
  let* () =
    if Array.exists lpv ~f:(fun q -> Q.lt q Q.zero) then
      Error "negative Handelman weight"
    else Ok ()
  in
  let* () =
    Array.foldi qs ~init:(Ok ()) ~f:(fun bi acc q ->
        let* () = acc in
        Result.map_error (psd q) ~f:(fun why ->
            sprintf "block %s not semidefinite (%s)" s.blocks.(bi).label why))
  in
  let* () =
    if
      s.strict
      && not
           (Array.existsi s.lp ~f:(fun k (_, st) -> st && Q.gt lpv.(k) Q.zero))
    then Error "strict conclusion with no positive strict weight"
    else Ok ()
  in
  let tot =
    Array.foldi s.lp ~init:P.zero ~f:(fun k acc (p, _) ->
        if Q.equal lpv.(k) Q.zero then acc else P.add acc (P.scale lpv.(k) p))
  in
  let tot =
    Array.foldi s.blocks ~init:tot ~f:(fun bi acc { basis; mult; _ } ->
        let q = qs.(bi) in
        let n = Array.length basis in
        let h = ref P.zero in
        for j = 0 to n - 1 do
          for k = 0 to n - 1 do
            if not (Q.equal q.(j).(k) Q.zero) then
              h :=
                P.add !h
                  (Map.Poly.singleton (Mono.mul basis.(j) basis.(k)) q.(j).(k))
          done
        done;
        P.add acc (P.mul !h mult))
  in
  if Map.Poly.equal Q.equal tot s.goal then Ok ()
  else Error "re-expansion differs from the conclusion"

(* plain rounding: every Gram entry and every weight above [ztol] rounded to
   denominator [2^den], the rest of the weights fixed to 0, projected onto
   the identities, verified *)
let check_plain s (xs, ls) ~den ~ztol =
  let vars = ref [] in
  let vals = ref [] in
  let push v x =
    match rationalise x den with
    | None -> false
    | Some q ->
        vars := v :: !vars;
        vals := q :: !vals;
        true
  in
  let finite =
    Array.for_alli ls ~f:(fun k l -> Float.(l <= ztol) || push (`Lp k) l)
    && Array.for_alli xs ~f:(fun bi x ->
           let n = Array.length x in
           List.for_all (List.range 0 n) ~f:(fun j ->
               List.for_all (List.range j n) ~f:(fun k ->
                   push (`B (bi, j, k)) x.(j).(k))))
  in
  let* () = if finite then Ok () else Error "CSDP gave a non-finite entry" in
  let vars = Array.of_list (List.rev !vars) in
  let w = Array.of_list (List.rev !vals) in
  let idx = Hashtbl.Poly.create () in
  Array.iteri vars ~f:(fun i v -> Hashtbl.set idx ~key:v ~data:i);
  let nv = Array.length vars in
  let a =
    Array.map s.rows ~f:(fun r ->
        let row = Array.create ~len:nv Q.zero in
        List.iter r.lpc ~f:(fun (k, c) ->
            Option.iter (Hashtbl.find idx (`Lp k)) ~f:(fun t ->
                row.(t) <- Q.add row.(t) c));
        List.iter r.blc ~f:(fun ((bi, j, k), c) ->
            Option.iter (Hashtbl.find idx (`B (bi, j, k))) ~f:(fun t ->
                row.(t) <-
                  Q.add row.(t) (if j = k then c else Q.mul (Q.of_int 2) c)));
        row)
  in
  let b = Array.map s.rows ~f:(fun r -> r.rhs) in
  let* w =
    Result.of_option (project a b w)
      ~error:"identities inconsistent with the weights fixed to 0"
  in
  let lpv = Array.create ~len:(Array.length s.lp) Q.zero in
  let qs =
    Array.map s.blocks ~f:(fun bl ->
        let n = Array.length bl.basis in
        Array.make_matrix ~dimx:n ~dimy:n Q.zero)
  in
  Array.iteri vars ~f:(fun t v ->
      match v with
      | `Lp k -> lpv.(k) <- w.(t)
      | `B (bi, j, k) ->
          qs.(bi).(j).(k) <- w.(t);
          qs.(bi).(k).(j) <- w.(t));
  verify s lpv qs

(* face-restricted rounding: each block [Q = V R V^T], [V] the eigenvectors
   of the floating block whose eigenvalue exceeds [etol] times the largest
   (at least 1), rounded to denominator [2^12]; [R] and the weights above
   [ztol] times the largest weight are projected onto the identities.  The
   blocks verified are [V R V^T], so whatever [V] is, a pass is a
   certificate of (C); [R] semidefinite makes [V R V^T] so, and [verify]
   checks the product itself again. *)
let check_face s (xs, ls) ~den ~ztol ~etol =
  let lmax = Array.fold ls ~init:1. ~f:(fun m l -> Float.max m (Float.abs l)) in
  let vars = ref [] in
  let vals = ref [] in
  let ok = ref true in
  let push v x =
    match rationalise x den with
    | None -> ok := false
    | Some q ->
        vars := v :: !vars;
        vals := q :: !vals
  in
  Array.iteri ls ~f:(fun k l -> if Float.(l > ztol * lmax) then push (`Lp k) l);
  let vs =
    Array.mapi xs ~f:(fun bi x ->
        let n = Array.length x in
        let ev, evec = jacobi_eig x in
        let top = Array.fold ev ~init:1. ~f:Float.max in
        let keep =
          List.filter (List.range 0 n) ~f:(fun i -> Float.(ev.(i) > etol * top))
        in
        let r = List.length keep in
        let keep = Array.of_list keep in
        let v =
          Array.init n ~f:(fun j ->
              Array.init r ~f:(fun c ->
                  match rationalise evec.(j).(keep.(c)) 12 with
                  | Some q -> q
                  | None ->
                      ok := false;
                      Q.zero))
        in
        for p = 0 to r - 1 do
          for q = p to r - 1 do
            push (`R (bi, p, q)) (if p = q then ev.(keep.(p)) else 0.)
          done
        done;
        v)
  in
  let* () = if !ok then Ok () else Error "face: a non-finite entry" in
  let vars = Array.of_list (List.rev !vars) in
  let w = Array.of_list (List.rev !vals) in
  let idx = Hashtbl.Poly.create () in
  Array.iteri vars ~f:(fun i v -> Hashtbl.set idx ~key:v ~data:i);
  let nv = Array.length vars in
  let two = Q.of_int 2 in
  let a =
    Array.map s.rows ~f:(fun r ->
        let row = Array.create ~len:nv Q.zero in
        List.iter r.lpc ~f:(fun (k, c) ->
            Option.iter (Hashtbl.find idx (`Lp k)) ~f:(fun t ->
                row.(t) <- Q.add row.(t) c));
        (* the row's value is [sum_{j <= k} c'_{jk} Q_jk] with [c' = c] on
           the diagonal and [2c] off it; with [Q_jk = sum_{p,q} V_jp R_pq
           V_kq] and [R] symmetric, the coefficient of [R_pq] ([p <= q]) is
           [t] for [p = q] and [2t] otherwise, [t] as below *)
        List.iter r.blc ~f:(fun ((bi, j, k), c) ->
            let v = vs.(bi) in
            let rk = if Array.length v = 0 then 0 else Array.length v.(0) in
            for p = 0 to rk - 1 do
              for q = p to rk - 1 do
                let t =
                  Q.mul c
                    (Q.add
                       (Q.mul v.(j).(p) v.(k).(q))
                       (if j <> k then Q.mul v.(k).(p) v.(j).(q) else Q.zero))
                in
                if not (Q.equal t Q.zero) then
                  let t' = Hashtbl.find_exn idx (`R (bi, p, q)) in
                  row.(t') <- Q.add row.(t') (if p = q then t else Q.mul two t)
              done
            done);
        row)
  in
  let b = Array.map s.rows ~f:(fun r -> r.rhs) in
  let* w =
    Result.of_option (project a b w)
      ~error:"face: identities inconsistent on the face"
  in
  let lpv = Array.create ~len:(Array.length s.lp) Q.zero in
  let rs =
    Array.map vs ~f:(fun v ->
        let rk = if Array.length v = 0 then 0 else Array.length v.(0) in
        Array.make_matrix ~dimx:rk ~dimy:rk Q.zero)
  in
  Array.iteri vars ~f:(fun t v ->
      match v with
      | `Lp k -> lpv.(k) <- w.(t)
      | `R (bi, p, q) ->
          rs.(bi).(p).(q) <- w.(t);
          rs.(bi).(q).(p) <- w.(t));
  let* () =
    Array.foldi rs ~init:(Ok ()) ~f:(fun bi acc r ->
        let* () = acc in
        Result.map_error (psd r) ~f:(fun why ->
            sprintf "face: block %s not semidefinite (%s)" s.blocks.(bi).label
              why))
  in
  let qs =
    Array.mapi vs ~f:(fun bi v ->
        let n = Array.length v in
        let r = rs.(bi) in
        let rk = Array.length r in
        Array.init n ~f:(fun j ->
            Array.init n ~f:(fun k ->
                let s = ref Q.zero in
                for p = 0 to rk - 1 do
                  for q = 0 to rk - 1 do
                    if not (Q.equal r.(p).(q) Q.zero) then
                      s := Q.add !s (Q.mul v.(j).(p) (Q.mul r.(p).(q) v.(k).(q)))
                  done
                done;
                !s)))
  in
  Result.map_error (verify s lpv qs) ~f:(fun why -> "face: " ^ why)

(* the rounding schedule of the offline checker this ports: plain rounding
   at growing denominators and three weight tolerances, then the
   face-restricted rounding *)
let plain_schedule =
  List.concat_map [ 8; 12; 16; 20; 24; 30; 36; 44; 52 ] ~f:(fun den ->
      List.map [ 1e-7; 1e-9; 1e-5 ] ~f:(fun ztol -> (den, ztol)))

let face_schedule =
  List.concat_map [ 12; 16; 20; 24; 30; 36 ] ~f:(fun den ->
      List.concat_map [ 1e-6; 1e-8; 1e-4; 1e-3 ] ~f:(fun ztol ->
          List.map [ 1e-6; 1e-4; 1e-8 ] ~f:(fun etol -> (den, ztol, etol))))

(* [certify_system ~csdp stats s]: [`Plain] or [`Face] when a rounding of
   CSDP's answer passes [verify], else why not *)
let certify_system ~csdp stats s =
  match run_csdp ~csdp stats s with
  | Error why -> Error why
  | Ok sol -> (
      let rec plain last = function
        | [] -> Error last
        | (den, ztol) :: rest -> (
            match check_plain s sol ~den ~ztol with
            | Ok () -> Ok `Plain
            | Error why -> plain why rest)
      in
      match plain "no rounding tried" plain_schedule with
      | Ok r -> Ok r
      | Error last_plain ->
          if Array.is_empty s.blocks then Error last_plain
          else
            let rec face last = function
              | [] -> Error (last_plain ^ "; " ^ last)
              | (den, ztol, etol) :: rest -> (
                  match check_face s sol ~den ~ztol ~etol with
                  | Ok () -> Ok `Face
                  | Error why -> face why rest)
            in
            face "no face rounding tried" face_schedule)

(* [certify_case]: one case, by the native encoder's own order -- the
   Handelman weights alone first (no Gram block, so no face forced by the
   cancelling top-degree terms of the Gram multipliers), then the system
   with the sum-of-squares blocks, then the emptiness of the premise *)
let certify_case ~csdp ~degree ~sos ~putinar stats atoms target =
  let note how = function
    | `Lp -> stats.by_lp <- stats.by_lp + 1; Ok how
    | `Sdp -> stats.by_sdp <- stats.by_sdp + 1; Ok how
    | `Face -> stats.by_face <- stats.by_face + 1; Ok how
    | `Empty -> stats.by_emptiness <- stats.by_emptiness + 1; Ok how
  in
  let attempt ~sos ~putinar target =
    match build ~degree ~sos ~putinar atoms target with
    | Error why -> Error why
    | Ok s -> Result.map (certify_system ~csdp stats s) ~f:(fun r -> (r, s))
  in
  let lp = attempt ~sos:false ~putinar:0 (Some target) in
  match lp with
  | Ok _ -> note "Handelman" `Lp
  | Error why_lp -> (
      let full =
        match build ~degree ~sos ~putinar atoms (Some target) with
        | Ok s when not (Array.is_empty s.blocks) -> (
            match certify_system ~csdp stats s with
            | Ok `Plain -> note "SDP" `Sdp
            | Ok `Face -> note "SDP on a face" `Face
            | Error why -> Error why)
        | Ok _ -> Error why_lp
        | Error why -> Error why
      in
      match full with
      | Ok how -> Ok how
      | Error why_full ->
          if List.is_empty atoms then Error why_full
          else (
            match attempt ~sos:false ~putinar:0 None with
            | Ok _ -> note "emptiness" `Empty
            | Error why_e ->
                Error (sprintf "%s; emptiness: %s" why_full why_e)))

(* ---------------------------------------------------------------- *)
(* formulas *)

(* [subst value p]: [p] with every variable [value] gives a rational
   replaced by it *)
let subst value (p : P.t) : P.t =
  Map.Poly.fold p ~init:P.zero ~f:(fun ~key ~data acc ->
      let c, m =
        List.fold key ~init:(data, []) ~f:(fun (c, m) (x, e) ->
            match value x with
            | Some q ->
                (Q.mul c (Q.make (Z.pow (Q.num q) e) (Z.pow (Q.den q) e)), m)
            | None -> (c, (x, e) :: m))
      in
      if Q.equal c Q.zero then acc
      else P.add acc (Map.Poly.singleton (List.rev m) c))

let constant_of (p : P.t) =
  match Map.Poly.to_alist p with
  | [] -> Some Q.zero
  | [ ([], q) ] -> Some q
  | _ -> None

(* a literal at the values: decided ([`True], [`False]) or left over the
   universals *)
let eval_lit value = function
  | Native.Ge (p, s) -> (
      let p = subst value p in
      match constant_of p with
      | Some c -> if (if s then Q.gt c Q.zero else Q.geq c Q.zero) then `True else `False
      | None -> `Lit (Native.Ge (p, s)))
  | Native.Eq p -> (
      let p = subst value p in
      match constant_of p with
      | Some c -> if Q.equal c Q.zero then `True else `False
      | None -> `Lit (Native.Eq p))
  | Native.Bool b -> if b then `True else `False
  | Native.Int (x, b) -> (
      match value x with
      | Some q -> if Bool.equal b (Z.equal (Q.den q) Z.one) then `True else `False
      | None -> `Lit (Native.Int (x, b)))

type outcome = Certified | Not_certified of string

(* [certify_clause]: some literal as the conclusion with every case of the
   others negated onto the premise certified *)
let certify_clause ~csdp ~degree ~sos ~putinar stats (lits : Native.lit list) =
  (* the premise alternatives of the negations of [others]: a negated
     equation is a disjunction (two alternatives), a negated [is_int] is left
     out (a weaker premise) *)
  let premises others =
    List.fold others ~init:[ [] ] ~f:(fun acc l ->
        let alts : Native.patom list list =
          match l with
          | Native.Ge (p, s) -> [ [ { Native.p = P.neg p; strict = not s } ] ]
          | Native.Eq p ->
              [ [ { Native.p; strict = true } ]; [ { Native.p = P.neg p; strict = true } ] ]
          | Native.Int _ | Native.Bool _ -> [ [] ]
        in
        List.concat_map acc ~f:(fun x -> List.map alts ~f:(fun y -> y @ x)))
  in
  let targets = function
    | Native.Ge (p, s) -> Some [ (p, s) ]
    | Native.Eq p -> Some [ (p, false); (P.neg p, false) ]
    | Native.Int _ | Native.Bool _ -> None
  in
  let choices =
    List.filter_mapi lits ~f:(fun i l ->
        Option.map (targets l) ~f:(fun ts ->
            (ts, List.filteri lits ~f:(fun j _ -> j <> i))))
  in
  let attempt (ts, others) =
    List.fold_until (premises others) ~init:() ~finish:(fun () -> Ok ())
      ~f:(fun () prem ->
        match
          List.find_map ts ~f:(fun t ->
              match certify_case ~csdp ~degree ~sos ~putinar stats prem t with
              | Ok _ -> None
              | Error why -> Some why)
        with
        | None -> Continue ()
        | Some why -> Stop (Error why))
  in
  if List.is_empty choices then
    (* only integrality literals: the premise (their negations, left out)
       is empty only if trivially so *)
    Error "a clause of integrality literals only"
  else
    List.fold_until choices ~init:"" ~finish:(fun why -> Error why)
      ~f:(fun _ c ->
        match attempt c with Ok () -> Stop (Ok ()) | Error why -> Continue why)

(* [check_formula ~csdp ~degree ~sos ~putinar ~value stats phi]: [Certified]
   when every clause of [phi] (its universals: the variables [value] gives
   no value) is certified at the values [value] gives, as the header says.
   [phi] is read by [Native.dnf]; anything it refuses is [Not_certified]. *)
let check_formula ~csdp ~degree ~sos ~putinar ~value stats phi =
  match
    Native.dnf ~read_is_int:true ~max:4096 (Formula.mk_neg phi)
    |> List.map ~f:(List.concat_map ~f:Native.negate_lit)
  with
  | exception Native.Unreadable why -> Not_certified ("unreadable: " ^ why)
  | clauses -> (
      let rec go = function
        | [] -> Certified
        | clause :: rest -> (
            let evaluated = List.map clause ~f:(eval_lit value) in
            if List.exists evaluated ~f:(function `True -> true | _ -> false)
            then (
              stats.by_constant <- stats.by_constant + 1;
              go rest)
            else
              let lits =
                List.filter_map evaluated ~f:(function
                  | `Lit l -> Some l
                  | `True | `False -> None)
              in
              if List.is_empty lits then
                Not_certified "a clause false at these values"
              else
                match certify_clause ~csdp ~degree ~sos ~putinar stats lits with
                | Ok () -> go rest
                | Error why -> Not_certified why)
      in
      try go clauses
      with exn_ when not (Timer.is_async exn_) ->
        Not_certified (Exn.to_string exn_))

let str_of_stats st =
  sprintf
    "%d clauses true at the values; cases: %d by Handelman weights, %d by \
     SDP, %d by SDP on a face, %d by an empty premise; %d CSDP calls, %.2f s"
    st.by_constant st.by_lp st.by_sdp st.by_face st.by_emptiness st.csdp_calls
    st.csdp_secs
