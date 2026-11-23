(* The quantifier-free formulas of nonlinear real arithmetic of the CAD
   library ([Cad.Formula], over the variables 0, 1, 2, ... of [Cad.Poly]) as
   SMT-LIB 2 text, and SMT-LIB answers read back, for asking an external
   solver run as a separate process (cvc5's Craig interpolation here).

   Contract.  [formula f] prints [f] over the constants [x0], [x1], ...;
   [read s] reads a Boolean SMT-LIB term over those constants built from
   true, false, not, and, or, =>, =, distinct, <, <=, >, >=, let, +, -, *,
   /, integer and decimal numerals, and returns [Error] with the reason on
   anything else (a division by a non-constant term included), so a formula
   read back denotes exactly the printed term.  Nothing here trusts the
   solver: callers check what they read. *)

module P = Cad.Poly
module F = Cad.Formula

let rat (q : Q.t) =
  let lit z = Z.to_string (Z.abs z) ^ ".0" in
  let pos =
    if Z.equal (Q.den q) Z.one then lit (Q.num q)
    else Printf.sprintf "(/ %s %s)" (lit (Q.num q)) (lit (Q.den q))
  in
  if Q.sign q < 0 then Printf.sprintf "(- %s)" pos else pos

let var i = Printf.sprintf "x%d" i

let rec poly (p : P.t) =
  match p with
  | P.C q -> rat q
  | P.P (v, cs) -> (
      let terms =
        List.filter_map
          (fun i ->
            let c = cs.(i) in
            if P.is_zero c then None
            else
              let pw =
                if i = 0 then None
                else Some (String.concat " " (List.init i (fun _ -> var v)))
              in
              match pw with
              | None -> Some (poly c)
              | Some m -> Some (Printf.sprintf "(* %s %s)" (poly c) m))
          (List.init (Array.length cs) Fun.id)
      in
      match terms with [ t ] -> t | ts -> "(+ " ^ String.concat " " ts ^ ")")

let rec formula (f : F.t) =
  match f with
  | F.True -> "true"
  | F.False -> "false"
  | F.Atom (p, rel) -> (
      let p = poly p in
      match rel with
      | F.Lt -> Printf.sprintf "(< %s 0.0)" p
      | F.Le -> Printf.sprintf "(<= %s 0.0)" p
      | F.Eq -> Printf.sprintf "(= %s 0.0)" p
      | F.Ne -> Printf.sprintf "(not (= %s 0.0))" p
      | F.Ge -> Printf.sprintf "(>= %s 0.0)" p
      | F.Gt -> Printf.sprintf "(> %s 0.0)" p)
  | F.And [] -> "true"
  | F.Or [] -> "false"
  | F.And fs -> "(and " ^ String.concat " " (List.map formula fs) ^ ")"
  | F.Or fs -> "(or " ^ String.concat " " (List.map formula fs) ^ ")"
  | F.Not f -> "(not " ^ formula f ^ ")"

let declarations nvars =
  String.concat "\n"
    (List.init nvars (fun i ->
         Printf.sprintf "(declare-fun %s () Real)" (var i)))

exception Bad of string

let bad fmt = Printf.ksprintf (fun s -> raise (Bad s)) fmt

(* substitute let-bound names, innermost binding first *)
let rec subst env (s : Sexplib0.Sexp.t) : Sexplib0.Sexp.t =
  match s with
  | Atom a -> ( match List.assoc_opt a env with Some t -> t | None -> s)
  | List [ Atom "let"; List binds; body ] ->
      let env' =
        List.fold_left
          (fun acc b ->
            match b with
            | Sexplib0.Sexp.List [ Atom name; t ] -> (name, subst env t) :: acc
            | _ -> bad "malformed let")
          env binds
      in
      subst env' body
  | List l -> List (List.map (subst env) l)

let numeral a =
  match Q.of_string a with
  | q -> q
  | exception e when not (Common.Timer.is_async e) -> (
      match String.index_opt a '.' with
      | Some i ->
          let ip = String.sub a 0 i
          and fp = String.sub a (i + 1) (String.length a - i - 1) in
          Q.add
            (Q.of_string (if ip = "" then "0" else ip))
            (Q.make
               (Z.of_string (if fp = "" then "0" else fp))
               (Z.pow (Z.of_int 10) (String.length fp)))
      | None -> raise Not_found)

let rec term (s : Sexplib0.Sexp.t) : P.t =
  match s with
  | Atom a -> (
      if String.length a > 1 && a.[0] = 'x' then
        match int_of_string_opt (String.sub a 1 (String.length a - 1)) with
        | Some i -> P.var i
        | None -> bad "unknown symbol %s" a
      else
        match numeral a with
        | q -> P.const q
        | exception Not_found -> bad "unknown symbol %s" a)
  | List (Atom "+" :: args) ->
      List.fold_left (fun acc t -> P.add acc (term t)) P.zero args
  | List [ Atom "-"; a ] -> P.neg (term a)
  | List (Atom "-" :: a :: rest) ->
      List.fold_left (fun acc t -> P.sub acc (term t)) (term a) rest
  | List (Atom "*" :: args) ->
      List.fold_left (fun acc t -> P.mul acc (term t)) P.one args
  | List [ Atom "/"; a; b ] -> (
      match term b with
      | P.C q when not (Q.equal q Q.zero) -> P.scale (Q.inv q) (term a)
      | _ -> bad "division by a non-constant term")
  | List [ Atom "to_real"; a ] -> term a
  | _ -> bad "unsupported term %s" (Sexplib0.Sexp.to_string s)

let cmp a rel b = F.atom (P.sub (term a) (term b)) rel

let rec form (s : Sexplib0.Sexp.t) : F.t =
  match s with
  | Atom "true" -> F.True
  | Atom "false" -> F.False
  | List [ Atom "not"; a ] -> F.not_ (form a)
  | List (Atom "and" :: args) -> F.and_ (List.map form args)
  | List (Atom "or" :: args) -> F.or_ (List.map form args)
  | List [ Atom "=>"; a; b ] -> F.or_ [ F.not_ (form a); form b ]
  | List [ Atom "<"; a; b ] -> cmp a F.Lt b
  | List [ Atom "<="; a; b ] -> cmp a F.Le b
  | List [ Atom ">"; a; b ] -> cmp a F.Gt b
  | List [ Atom ">="; a; b ] -> cmp a F.Ge b
  | List [ Atom "="; a; b ] -> (
      (* a Boolean equality is an equivalence; otherwise arithmetic *)
      match form a with
      | fa -> (
          match form b with
          | fb -> F.or_ [ F.and_ [ fa; fb ]; F.and_ [ F.not_ fa; F.not_ fb ] ]
          | exception Bad _ -> cmp a F.Eq b)
      | exception Bad _ -> cmp a F.Eq b)
  | List [ Atom "distinct"; a; b ] -> cmp a F.Ne b
  | _ -> bad "unsupported formula %s" (Sexplib0.Sexp.to_string s)

let read (s : Sexplib0.Sexp.t) =
  match form (subst [] s) with f -> Ok f | exception Bad why -> Error why
