(* Quantifier-free formulas of nonlinear real arithmetic over the variables
   0, 1, 2, ... of [Poly]: Boolean combinations of sign conditions
   [p rel 0] with [p] a polynomial over Q.  The type carries no invariant
   beyond that of [Poly.t]; constructors [and_], [or_] and [not_] simplify
   the trivial cases only. *)

type rel = Lt | Le | Eq | Ne | Ge | Gt

type t =
  | True
  | False
  | Atom of Poly.t * rel
  | And of t list
  | Or of t list
  | Not of t

(* [holds rel s]: whether a value of sign [s] (-1, 0, 1) satisfies [rel 0]. *)
let holds rel s =
  match rel with
  | Lt -> s < 0
  | Le -> s <= 0
  | Eq -> s = 0
  | Ne -> s <> 0
  | Ge -> s >= 0
  | Gt -> s > 0

(* The relation satisfied by exactly the values of sign [s]. *)
let rel_of_sign s = if s < 0 then Lt else if s = 0 then Eq else Gt

(* [atom p rel]: the sign condition; an atom over a constant polynomial is
   decided at once. *)
let atom p rel =
  match p with
  | Poly.C q -> if holds rel (Q.sign q) then True else False
  | Poly.P _ -> Atom (p, rel)

let and_ fs =
  if List.exists (function False -> true | _ -> false) fs then False
  else
    match List.filter (function True -> false | _ -> true) fs with
    | [] -> True
    | [ f ] -> f
    | fs -> And fs

let or_ fs =
  if List.exists (function True -> true | _ -> false) fs then True
  else
    match List.filter (function False -> false | _ -> true) fs with
    | [] -> False
    | [ f ] -> f
    | fs -> Or fs

let not_ = function True -> False | False -> True | Not f -> f | f -> Not f

(* syntactic equality: the same constructors, relations and polynomials
   ([Poly.equal]) in the same order *)
let equal_rel (a : rel) (b : rel) =
  match (a, b) with
  | Lt, Lt | Le, Le | Eq, Eq | Ne, Ne | Ge, Ge | Gt, Gt -> true
  | _ -> false

let rec equal a b =
  match (a, b) with
  | True, True | False, False -> true
  | Atom (p, r), Atom (q, s) -> equal_rel r s && Poly.equal p q
  | And l, And m | Or l, Or m ->
      List.length l = List.length m && List.for_all2 equal l m
  | Not f, Not g -> equal f g
  | _ -> false
let imply a b = or_ [ not_ a; b ]

(* [eval_with sign f]: the truth value of [f] when every atom's polynomial
   has the sign [sign p]; [sign] is called once per atom occurrence, so a
   caller with an expensive [sign] memoises it. *)
let rec eval_with sign = function
  | True -> true
  | False -> false
  | Atom (p, rel) -> holds rel (sign p)
  | And fs -> List.for_all (eval_with sign) fs
  | Or fs -> List.exists (eval_with sign) fs
  | Not f -> not (eval_with sign f)

(* [eval_q env f]: [f] at a rational point; [env v] must be defined for every
   variable of [f]. *)
let eval_q env f = eval_with (fun p -> Q.sign (Poly.eval env p)) f

(* [eval_at pt f]: [f] at the point whose coordinate for variable [i] is
   [pt.(i)] (real algebraic numbers); exact.  Every variable of [f] must be
   below [Array.length pt]. *)
let eval_at (pt : Ran.t array) f =
  let memo = (* global-ok: local to one call *) ref [] in
  let sign p =
    match List.find_opt (fun (q, _) -> Poly.equal p q) !memo with
    | Some (_, s) -> s
    | None ->
        let s = Ran.sign_at pt p in
        memo := (p, s) :: !memo;
        s
  in
  eval_with sign f

(* The distinct nonconstant polynomials of the atoms of [f], in first-
   occurrence order. *)
let polys f =
  let acc = (* global-ok: local to one call *) ref [] in
  let rec go = function
    | True | False -> ()
    | Atom (p, _) ->
        if not (List.exists (Poly.equal p) !acc) then acc := p :: !acc
    | And fs | Or fs -> List.iter go fs
    | Not f -> go f
  in
  go f;
  List.rev !acc

let str_of_rel = function
  | Lt -> "<"
  | Le -> "<="
  | Eq -> "="
  | Ne -> "<>"
  | Ge -> ">="
  | Gt -> ">"

let rec to_string = function
  | True -> "true"
  | False -> "false"
  | Atom (p, rel) ->
      Printf.sprintf "%s %s 0" (Poly.to_string p) (str_of_rel rel)
  | And fs -> "(" ^ String.concat " /\\ " (List.map to_string fs) ^ ")"
  | Or fs -> "(" ^ String.concat " \\/ " (List.map to_string fs) ^ ")"
  | Not f -> "~" ^ to_string f
