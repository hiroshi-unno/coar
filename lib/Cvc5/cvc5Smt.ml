(* cvc5 as an external SMT solver, driven through its SMT-LIB 2 front end as a
   process over a temporary file ([ExternalSmt.ExtProcess]); found as [./cvc5]
   in the working directory and otherwise on the PATH, never linked.

   Three questions are offered here; validity with the proof-oriented text
   adjustments is [Cvc5Validity.valid_within].
   - [check_sat]: satisfiability of a quantifier-free formula over Booleans,
     integers and reals, with the values of chosen variables.  cvc5 prints
     every value exactly: an integer, a quotient of integers, or for an
     irrational real [(_ real_algebraic_number <p, (l, u)>)], the unique root
     of the univariate polynomial [p] in the open interval [(l, u)] with
     rational ends (read [Algebraic]).
   - [interpolant]: a Craig interpolant of [phi1] and [phi2], i.e. a formula
     [i] over the given arguments with [phi1 => i] and [i => phi2] valid, by
     cvc5's [get-interpolant] (cvc5 answers for the asserted [phi1] and the
     conjecture [phi2]: its interpolant [I] satisfies [A => I] and
     [I => B] for the assertions [A] and the conjecture [B]).  cvc5 searches
     for the interpolant by syntax-guided synthesis over the symbols the two
     share, so its search can fail or not end; [`Fail] is its own answer
     that it found none, which does not say that none exists.  The answer is
     read back over the arguments only and is not re-checked here.

   The logic declared is chosen from the sorts of the variables: [QF_NRA]
   when every arithmetic variable is real, [QF_NIA] when every one is an
   integer, [QF_NIRA] when both occur, [QF_UF] for Booleans alone.  It
   matters: under [ALL], cvc5 1.4.2 did not decide [x * x * x = -3] within
   20 s, while under [QF_NRA] it answered at once (its cylindrical algebraic
   coverings are used for the nonlinear real logics).

   Every failure -- no binary, an unsupported sort, an error printed by cvc5,
   an unreadable answer, [unknown], the time limit -- is an [`Unknown] or
   [`Unavailable] outcome, never an exception, except an asynchronous one (a
   CoAR timeout), which kills the child process and is re-raised. *)
open Core
open Ast
open Ast.LogicOld
module T = ExternalSmt.SmtText

let binary () = ExternalSmt.ExtProcess.binary "cvc5"
let available () = Option.is_some (binary ())

(* [run ?ms script]: what cvc5 prints for [script]; [ms] is cvc5's own time
   limit ([--tlimit]) and, rounded up and plus one second, the wall-clock
   limit after which the process is killed.  Pre: [binary ()] is [Some _]. *)
let run ?ms script =
  ExternalSmt.ExtProcess.run
    ~bin:(Option.value_exn (binary ()))
    ~args:(match ms with None -> [] | Some ms -> [ sprintf "--tlimit=%d" ms ])
    ?wall_s:(Option.map ms ~f:(fun ms -> ((ms + 999) / 1000) + 1))
    ~prefix:"coar_cvc5" script

let logic_of sorts =
  let has s = List.exists sorts ~f:(fun s' -> Stdlib.( = ) s s') in
  match (has T_real.SReal, has T_int.SInt) with
  | true, true -> "QF_NIRA"
  | true, false -> "QF_NRA"
  | false, true -> "QF_NIA"
  | false, false -> "QF_UF"

(** {2 Values} *)

(* A value printed by [get-value].  [Algebraic { coeffs; lo; hi }]: the only
   real root in the open interval [(lo, hi)] of the polynomial whose
   coefficient of [x^k] is [coeffs.(k)]. *)
type value =
  | Bool of bool
  | Integer of Z.t
  | Rational of Q.t
  | Algebraic of { coeffs : Q.t array; lo : Q.t; hi : Q.t }

exception Bad_value of string

(* Split [s] at the occurrences of [sep] that are outside parentheses. *)
let split_top s ~sep =
  let n = String.length s and m = String.length sep in
  let parts = (* global-ok: local to one call *) ref []
  and depth = ref 0
  and start = ref 0
  and i = ref 0 in
  while !i < n do
    (match s.[!i] with '(' -> incr depth | ')' -> decr depth | _ -> ());
    if
      !depth = 0
      && !i + m <= n
      && String.equal (String.sub s ~pos:!i ~len:m) sep
    then (
      parts := String.sub s ~pos:!start ~len:(!i - !start) :: !parts;
      i := !i + m;
      start := !i)
    else incr i
  done;
  List.rev (String.sub s ~pos:!start ~len:(n - !start) :: !parts)

let strip_parens s =
  let s = String.strip s in
  if
    String.length s >= 2
    && Char.equal s.[0] '('
    && Char.equal s.[String.length s - 1] ')'
  then String.strip (String.sub s ~pos:1 ~len:(String.length s - 2))
  else s

let q_of s =
  match Q.of_string (String.strip s) with
  | q -> q
  | exception exn_ when not (Common.Timer.is_async exn_) ->
      raise (Bad_value ("number " ^ s))

(* [algebraic_of body]: [body] is the text between [<] and [>], e.g.
   [1*x^3 + (-1*x) + (-1), (5/4, 3/2)]: a sum of terms [c*x^k], [c*x], [c]
   (a term in parentheses when negative) in the variable [x], then the
   interval. *)
let algebraic_of body =
  match String.rsplit2 body ~on:'(' with
  | None -> raise (Bad_value body)
  | Some (poly, interval) -> (
      let poly = String.strip poly in
      let poly =
        match String.chop_suffix poly ~suffix:"," with
        | Some p -> p
        | None -> raise (Bad_value body)
      in
      let interval =
        match String.chop_suffix (String.strip interval) ~suffix:")" with
        | Some i -> i
        | None -> raise (Bad_value body)
      in
      match String.lsplit2 interval ~on:',' with
      | None -> raise (Bad_value body)
      | Some (lo, hi) ->
          let terms = split_top poly ~sep:" + " in
          let monos =
            List.map terms ~f:(fun t ->
                let t = strip_parens t in
                match String.lsplit2 t ~on:'x' with
                | None -> (q_of t, 0)
                | Some (c, e) ->
                    let c =
                      match c with
                      | "" -> Q.one
                      | "-" -> Q.minus_one
                      | _ -> (
                          match String.chop_suffix c ~suffix:"*" with
                          | Some c -> q_of c
                          | None -> raise (Bad_value t))
                    in
                    let e =
                      if String.is_empty e then 1
                      else
                        match String.chop_prefix e ~prefix:"^" with
                        | Some k -> (
                            try Int.of_string k
                            with exn_ when not (Common.Timer.is_async exn_) ->
                              raise (Bad_value t))
                        | None -> raise (Bad_value t)
                    in
                    (c, e))
          in
          let deg = List.fold monos ~init:0 ~f:(fun d (_, e) -> Int.max d e) in
          let coeffs = Array.create ~len:(deg + 1) Q.zero in
          List.iter monos ~f:(fun (c, e) -> coeffs.(e) <- Q.add coeffs.(e) c);
          Algebraic { coeffs; lo = q_of lo; hi = q_of hi })

(* [protect_algebraic text]: [text] with each [(_ real_algebraic_number <..>)]
   replaced by an atom [ALG<k>], and the values in order, so that the rest
   reads as S-expressions. *)
let protect_algebraic text =
  let marker = "(_ real_algebraic_number <" in
  let buf = Buffer.create (String.length text) in
  let found = (* global-ok: local to one call *) ref [] in
  let rec go pos =
    match String.substr_index text ~pos ~pattern:marker with
    | None -> Buffer.add_substring buf text ~pos ~len:(String.length text - pos)
    | Some i -> (
        Buffer.add_substring buf text ~pos ~len:(i - pos);
        let b = i + String.length marker in
        match String.substr_index text ~pos:b ~pattern:">)" with
        | None -> raise (Bad_value "unterminated algebraic number")
        | Some j ->
            Buffer.add_string buf (sprintf "ALG%d" (List.length !found));
            found :=
              algebraic_of (String.sub text ~pos:b ~len:(j - b)) :: !found;
            go (j + 2))
  in
  go 0;
  (Buffer.contents buf, Array.of_list (List.rev !found))

let rec value_of algs = function
  | Sexp.Atom "true" -> Some (Bool true)
  | Sexp.Atom "false" -> Some (Bool false)
  | Sexp.Atom a when String.is_prefix a ~prefix:"ALG" -> (
      match Int.of_string_opt (String.drop_prefix a 3) with
      | Some k when k < Array.length algs -> Some algs.(k)
      | _ -> None)
  | Sexp.Atom s -> (
      (* a decimal [d.ddd] is an exact rational in cvc5's output *)
      match String.lsplit2 s ~on:'.' with
      | Some (i, f) -> (
          let den = Z.pow (Z.of_int 10) (String.length f) in
          match
            Z.(
              add
                (mul (of_string (if String.is_empty i then "0" else i)) den)
                (of_string f))
          with
          | n -> Some (Rational (Q.make n den))
          | exception exn_ when not (Common.Timer.is_async exn_) -> None)
      | None -> (
          match Z.of_string s with
          | z -> Some (Integer z)
          | exception exn_ when not (Common.Timer.is_async exn_) -> None))
  | Sexp.List [ Sexp.Atom "-"; v ] -> (
      match value_of algs v with
      | Some (Integer z) -> Some (Integer (Z.neg z))
      | Some (Rational q) -> Some (Rational (Q.neg q))
      | _ -> None)
  | Sexp.List [ Sexp.Atom "/"; a; b ] -> (
      let num = function
        | Some (Integer z) -> Some (Q.of_bigint z)
        | Some (Rational q) -> Some q
        | _ -> None
      in
      match (num (value_of algs a), num (value_of algs b)) with
      | Some p, Some q when not (Q.equal q Q.zero) ->
          Some (Rational (Q.div p q))
      | _ -> None)
  | _ -> None

(** {2 Queries} *)

let script_of ~logic ~options ~decls lines =
  String.concat ~sep:"\n"
    (List.map options ~f:(sprintf "(set-option :%s true)")
    @ [ sprintf "(set-logic %s)" logic ]
    @ decls @ lines @ [ "(exit)" ])

(* [check_sat ?ms ~report phi]: whether the quantifier-free [phi] is
   satisfiable; on [`Sat], the exact value of each variable of [report] (each
   declared, so one [phi] does not mention gets an arbitrary value; an integer
   variable's value is an [Integer], a real one's a [Rational], an [Integer]
   when cvc5 prints no decimal point, or an [Algebraic]). *)
let check_sat ?ms ~report phi =
  if not (available ()) then `Unknown "no cvc5 binary"
  else
    match T.encode ~extra:report [ phi ] with
    | exception T.Unsupported why -> `Unknown why
    | exception exn_ when not (Common.Timer.is_async exn_) ->
        `Unknown (Exn.to_string exn_)
    | e -> (
        let names =
          List.map report ~f:(fun (x, _) -> Ident.name_of_tvar (e.rename x))
        in
        let script =
          script_of ~logic:(logic_of e.sorts) ~options:[ "produce-models" ]
            ~decls:e.decls
            (List.map e.assertions ~f:(sprintf "(assert %s)")
            @ [ "(check-sat)" ]
            @
            if List.is_empty names then []
            else [ sprintf "(get-value (%s))" (String.concat ~sep:" " names) ])
        in
        match protect_algebraic (run ?ms script) with
        | exception Bad_value why -> `Unknown ("unreadable value: " ^ why)
        | text, algs -> (
            match T.sexps_of text with
            | Error why -> `Unknown why
            | Ok (Sexp.Atom "unsat" :: _) -> `Unsat
            | Ok (Sexp.Atom "sat" :: rest) ->
                let pairs =
                  match rest with
                  | Sexp.List ps :: _ ->
                      List.filter_map ps ~f:(function
                        | Sexp.List [ Sexp.Atom n; v ] -> Some (n, v)
                        | _ -> None)
                  | _ -> []
                in
                let vals =
                  List.map report ~f:(fun (x, _) ->
                      let n = Ident.name_of_tvar (e.rename x) in
                      Option.bind (List.Assoc.find pairs n ~equal:String.equal)
                        ~f:(fun v ->
                          Option.map (value_of algs v) ~f:(fun v -> (x, v))))
                in
                if List.for_all vals ~f:Option.is_some then
                  `Sat (List.filter_opt vals)
                else `Unknown "unreadable model value"
            | Ok (Sexp.Atom a :: _) -> `Unknown a
            | Ok (s :: _) -> `Unknown (String.prefix (Sexp.to_string s) 200)
            | Ok [] -> `Unknown "no output"))

(* [interpolant ?ms ~args phi1 phi2]: Guarantees: [`Interpolant i] only when
   cvc5 printed an interpolant that reads as a formula over [args] alone
   (cvc5's contract, not re-checked here: [phi1 => i], [i => phi2]); [`Fail]
   only when cvc5 answered that it found none; anything else is
   [`Unavailable] with the reason. *)
let interpolant ?ms ~args phi1 phi2 =
  if not (available ()) then `Unavailable "no cvc5 binary"
  else
    match T.encode ~extra:args [ phi1; phi2 ] with
    | exception T.Unsupported why -> `Unavailable why
    | exception exn_ when not (Common.Timer.is_async exn_) ->
        `Unavailable (Exn.to_string exn_)
    | e -> (
        let a, b =
          match e.assertions with [ a; b ] -> (a, b) | _ -> assert false
        in
        let script =
          script_of ~logic:(logic_of e.sorts)
            ~options:[ "produce-interpolants" ] ~decls:e.decls
            [ sprintf "(assert %s)" a; sprintf "(get-interpolant I %s)" b ]
        in
        match T.sexps_of (run ?ms script) with
        | Error why -> `Unavailable why
        | Ok (Sexp.Atom "fail" :: _) -> `Fail
        | Ok
            (Sexp.List
               [ Sexp.Atom "define-fun"; Sexp.Atom "I"; Sexp.List []; _; body ]
            :: _) -> (
            match T.read_formula ~args ~rename:e.rename ~back:e.back body with
            | Ok phi -> `Interpolant phi
            | Error why -> `Unavailable why)
        | Ok (s :: _) -> `Unavailable (String.prefix (Sexp.to_string s) 200)
        | Ok [] -> `Unavailable "no output")
