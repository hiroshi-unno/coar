(* Properties of the native PQE back end's candidate checker: the reading of
   a proposed value, the rounding schedule, and the fixed system's
   completeness on affine cases.

   (1) [Candidate.parse_value] reads a decimal or a quotient exactly: random
       rationals with a terminating decimal expansion, printed in three
       notations, read back equal; malformed strings read as [None].
   (2) [Candidate.schedule]: non-empty, every vector naming the same names in
       the same order, last vector the input exactly, first vector integral,
       no two consecutive vectors equal, each coordinate's error never
       increasing, and at most two vectors more than the decimal digits of
       the largest denominator.
   (3) Fixing the unknowns of an encoding leaves a system that, for a case
       affine in its universals encoded with its emptiness certificate, has a
       solution iff the case holds at the values (Farkas' lemma).  Two
       entailments with known answers: [forall x. x >= 0 => c x + d >= 0]
       (holds iff c >= 0 and d >= 0) and [forall x y. x >= 0 /\ y >= 0 /\
       x + y <= 1 => c0 + c1 x + c2 y >= 0] (holds iff it holds at the three
       vertices); random small rational values, the fixed system asked of Z3.
   (4) The oracle is shown to be able to fail: a schedule that truncates
       decimals instead of taking convergents and drops the exact vector, and
       an oracle for (3) that forgets [d >= 0], must each be caught at least
       once; so must a [complete] that leaves the missing names out.
   (5) [Candidate.canonical_key] (below).
   (6) [Candidate.complete]: every name of the set gets exactly one value,
       given values are kept, added values are 0, the count is the number of
       names added, and names outside the set are dropped.

   Prints one line per property and [ok=N bad=K mutants_caught=M/3]; exits 1
   when a property fails or a mutant goes uncaught. *)
open Core
open Ast
open Ast.LogicOld
module C = PolyQEnt.Candidate
module N = PolyQEnt.Native

let bad = ref 0
let ok = ref 0

let check name b =
  if b then incr ok
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

let rand_q_decimal () =
  (* p / (2^a 5^b): a terminating decimal *)
  let p = Z.of_int (Random.int 2_000_001 - 1_000_000) in
  let den = Z.mul (Z.pow (Z.of_int 2) (Random.int 12)) (Z.pow (Z.of_int 5) (Random.int 12)) in
  Q.make p den

(* the decimal expansion of a rational whose denominator divides a power of
   ten *)
let decimal_of q =
  let rec digits k = if Z.divisible (Z.pow (Z.of_int 10) k) (Q.den q) then k else digits (k + 1) in
  let k = digits 0 in
  let n = Z.abs (Z.div (Z.mul (Q.num q) (Z.pow (Z.of_int 10) k)) (Q.den q)) in
  let s = Z.to_string n in
  let s = String.make (Int.max 0 (k + 1 - String.length s)) '0' ^ s in
  let whole = String.drop_suffix s k and frac = String.suffix s k in
  (if Q.sign q < 0 then "-" else "") ^ whole ^ if k = 0 then "" else "." ^ frac

let prop_parse () =
  for _ = 1 to 2000 do
    let q = rand_q_decimal () in
    let d = decimal_of q in
    check ("decimal " ^ d) (Option.equal Q.equal (C.parse_value d) (Some q));
    (* the same value with its point moved three places and an exponent *)
    let sci = Q.to_string q in
    check ("quotient " ^ sci) (Option.equal Q.equal (C.parse_value sci) (Some q));
    let shifted = decimal_of (Q.mul q (Q.of_int 1000)) ^ "e-3" in
    check ("exponent " ^ shifted)
      (Option.equal Q.equal (C.parse_value shifted) (Some q))
  done;
  List.iter [ ""; "-"; "."; "1/0"; "1.2.3"; "abc"; "1e"; "e5"; "1/2/3"; "0x10" ]
    ~f:(fun s -> check ("malformed " ^ s) (Option.is_none (C.parse_value s)))

let schedule_ok ?(sched = C.schedule) values =
  let s = sched values in
  let names v = List.map v ~f:fst in
  let max_den = List.fold values ~init:Z.one ~f:(fun m (_, q) -> Z.max m (Q.den q)) in
  let digits = String.length (Z.to_string max_den) in
  let err v = List.map2_exn v values ~f:(fun (_, a) (_, b) -> Q.abs (Q.sub a b)) in
  (not (List.is_empty s))
  && List.for_all s ~f:(fun v -> List.equal String.equal (names v) (names values))
  && List.equal
       (fun (n1, q1) (n2, q2) -> String.equal n1 n2 && Q.equal q1 q2)
       (List.last_exn s) values
  && List.for_all (List.hd_exn s) ~f:(fun (_, q) -> Z.equal (Q.den q) Z.one)
  && List.length s <= digits + 2
  && (let rec mono = function
        | a :: (b :: _ as rest) ->
            (not (List.equal (fun (_, x) (_, y) -> Q.equal x y) a b))
            && List.for_all2_exn (err a) (err b) ~f:(fun ea eb -> Q.geq ea eb)
            && mono rest
        | _ -> true
      in
      mono s)

let rand_values () =
  List.init (1 + Random.int 4) ~f:(fun i ->
      ( sprintf "c%d" i,
        match Random.int 3 with
        | 0 -> rand_q_decimal ()
        | 1 -> Q.make (Z.of_int (Random.int 2001 - 1000)) (Z.of_int (1 + Random.int 999))
        | _ -> Q.of_float (Random.float 20. -. 10.) ))

let prop_schedule () =
  for _ = 1 to 2000 do
    let values = rand_values () in
    check "schedule" (schedule_ok values)
  done

(* mutant: decimal truncation instead of convergents, and no exact vector *)
let truncating_schedule values =
  List.init 4 ~f:(fun k ->
      let t = Z.pow (Z.of_int 10) k in
      List.map values ~f:(fun (n, q) ->
          (n, Q.make (Z.div (Z.mul (Q.num q) t) (Q.den q)) t)))

let mutant_schedule_caught () =
  List.exists (List.init 200 ~f:(fun _ -> rand_values ())) ~f:(fun v ->
      not (schedule_ok ~sched:truncating_schedule v))

(* ---- (3) the fixed system on affine cases ---- *)

let tv x = Ident.Tvar x
let rv x = Term.mk_var (tv x) T_real.SReal
let num q = T_real.mk_real q
let geq a b = Formula.mk_atom (T_real.mk_rgeq a b)
let leq a b = Formula.mk_atom (T_real.mk_rleq a b)
let zero = num Q.zero

let ent1 =
  ( Set.Poly.of_list [ tv "x" ],
    Set.Poly.empty,
    [ geq (rv "x") zero ],
    [ geq (T_real.mk_radd (T_real.mk_rmul (rv "c") (rv "x")) (rv "d")) zero ] )

let ent2 =
  ( Set.Poly.of_list [ tv "x"; tv "y" ],
    Set.Poly.empty,
    [ geq (rv "x") zero; geq (rv "y") zero; leq (T_real.mk_radd (rv "x") (rv "y")) (num Q.one) ],
    [
      geq
        (T_real.mk_rsum (rv "c0")
           [ T_real.mk_rmul (rv "c1") (rv "x"); T_real.mk_rmul (rv "c2") (rv "y") ])
        zero;
    ] )

let fixed_sat ent unknowns values =
  let system, _ =
    N.encode ~degree:1 ~infeasibility:true
      ~unknowns:(Set.Poly.of_list unknowns)
      [ ent ]
  in
  match
    N.solve ~timeout:(Some 60_000) ~unknowns:Set.Poly.empty
      (N.smtlib_of (N.fix_unknowns values system))
  with
  | `Sat _ -> Some true
  | `Unsat -> Some false
  | `Unknown _ -> None

let small_q () = Q.make (Z.of_int (Random.int 13 - 6)) (Z.of_int (1 + Random.int 4))
let qge0 q = Q.sign q >= 0

let prop_fixed ?(oracle1 = fun c d -> qge0 c && qge0 d) () =
  let disagreements = ref 0 in
  for _ = 1 to 60 do
    let c = small_q () and d = small_q () in
    match fixed_sat ent1 [ "c"; "d" ] [ ("c", c); ("d", d) ] with
    | Some b -> if Bool.(b <> oracle1 c d) then incr disagreements
    | None -> incr disagreements
  done;
  for _ = 1 to 60 do
    let c0 = small_q () and c1 = small_q () and c2 = small_q () in
    let expected = qge0 c0 && qge0 (Q.add c0 c1) && qge0 (Q.add c0 c2) in
    match fixed_sat ent2 [ "c0"; "c1"; "c2" ] [ ("c0", c0); ("c1", c1); ("c2", c2) ] with
    | Some b -> if Bool.(b <> expected) then incr disagreements
    | None -> incr disagreements
  done;
  !disagreements

(* (5) [Candidate.canonical_key]: a text and its image under a random
   bijective renaming of its variable names get the same key and canonical
   names in the same order; changing one numeral gives another key *)
let prop_key () =
  for _ = 1 to 500 do
    let k = 1 + Random.int 6 in
    let names = List.init k ~f:(fun i -> sprintf "eps%d" (1000 + i)) in
    let fresh = List.init k ~f:(fun i -> sprintf "eps%d" (5000 + Random.int 1000 + (i * 1000))) in
    let ren = List.zip_exn names fresh in
    let text names =
      String.concat ~sep:" "
        (List.init 12 ~f:(fun j ->
             sprintf "(>= (+ %s %d) x%d)" (List.nth_exn names (j % k)) j (j % 3)))
    in
    let is_in l t = List.mem l t ~equal:String.equal in
    let k1, r1 = C.canonical_key ~names:(is_in names) (text names) in
    let k2, r2 = C.canonical_key ~names:(is_in fresh) (text fresh) in
    check "key invariant under renaming" (String.equal k1 k2);
    check "canonical names line up"
      (List.equal
         (fun (c1, n1) (c2, n2) ->
           String.equal c1 c2
           && String.equal (List.Assoc.find_exn ren ~equal:String.equal n1) n2)
         r1 r2);
    let k3, _ =
      C.canonical_key ~names:(is_in names)
        (String.substr_replace_first (text names) ~pattern:" 0)" ~with_:" 7)")
    in
    check "key sees a changed numeral" (not (String.equal k1 k3))
  done

(* (6) [Candidate.complete] *)
let complete_ok ?(complete = C.complete) values names =
  let got, filled = complete values names in
  let given n = List.Assoc.find values ~equal:String.equal n in
  Set.for_all names ~f:(fun n ->
      List.count got ~f:(fun (m, _) -> String.equal m n) = 1)
  && List.for_all got ~f:(fun (n, q) ->
         Set.mem names n
         && match given n with Some g -> Q.equal g q | None -> Q.equal q Q.zero)
  && filled = Set.count names ~f:(fun n -> Option.is_none (given n))

let rand_complete_case () =
  let values = rand_values () in
  let names =
    Set.Poly.of_list
      (List.filter_map values ~f:(fun (n, _) ->
           if Random.bool () then Some n else None)
      @ List.init (Random.int 4) ~f:(fun i -> sprintf "m%d" i))
  in
  (values, names)

let prop_complete () =
  for _ = 1 to 2000 do
    let values, names = rand_complete_case () in
    check "complete" (complete_ok values names)
  done

(* mutant: the given values only, nothing filled *)
let mutant_complete_caught () =
  let dropping values names =
    (List.filter values ~f:(fun (n, _) -> Set.mem names n), 0)
  in
  List.exists (List.init 200 ~f:(fun _ -> rand_complete_case ()))
    ~f:(fun (v, n) -> not (complete_ok ~complete:dropping v n))

let () =
  Random.init 20261122;
  prop_complete ();
  printf "complete: done\n%!";
  prop_key ();
  printf "key: done\n%!";
  prop_parse ();
  printf "parse: done\n%!";
  prop_schedule ();
  printf "schedule: done\n%!";
  let d = prop_fixed () in
  check (sprintf "fixed system (%d disagreements)" d) (d = 0);
  printf "fixed system: %d disagreements\n%!" d;
  let caught =
    (if mutant_schedule_caught () then 1 else 0)
    + (if prop_fixed ~oracle1:(fun c _ -> qge0 c) () > 0 then 1 else 0)
    + if mutant_complete_caught () then 1 else 0
  in
  printf "ok=%d bad=%d mutants_caught=%d/3\n" !ok !bad caught;
  if !bad > 0 || caught < 3 then exit 1
