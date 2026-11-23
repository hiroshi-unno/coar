(* MathSAT 5 as an external SMT solver, driven through its SMT-LIB 2 front end
   as a process over a temporary file ([ExternalSmt.ExtProcess]).

   MathSAT's licence permits research and evaluation use without
   redistribution, so it is never linked into CoAR and never shipped: it is a
   separate program the user installs.  It is found as [./mathsat] in the
   working directory or [mathsat] on the PATH, and otherwise as the
   OptiMathSAT executable ([./optimathsat.exe], then [optimathsat]), which is a
   complete MathSAT 5 (version 1.7.3 prints "MathSAT5 version 1.7.3") with the
   same SMT-LIB front end, interpolation included.

   The executable reads its standard input after the file it is given and
   does not exit until that input ends; [ExtProcess.run] closes the child's
   standard input at once, so the input ends immediately.  It has no time
   limit option of its own, so a limit is enforced only by killing the
   process after [wall_s] seconds.

   Two questions are offered:
   - [check_sat]: satisfiability of a quantifier-free formula over Booleans,
     integers and reals, with the values of chosen variables.  A value is
     accepted only when it is printed as an exact constant (an integer, a
     decimal, a quotient, a negation of one, [true]/[false]); any other
     printed value makes the answer [`Unknown], so every value returned is
     exact.
   - [interpolant]: a Craig interpolant of [phi1] and [phi2], i.e. a formula
     [i] over the given arguments with [phi1 => i] and [i => phi2] valid.
     MathSAT is asked with [phi1] in interpolation group [g1] and [not phi2]
     in group [g2]; after [unsat], [(get-interpolant (g1))] returns [I] with
     [g1 => I] and [I /\ g2] unsatisfiable, which is the contract above.  Its
     interpolation procedures cover linear real arithmetic (Cimatti, Griggio,
     Sebastiani, "Efficient Generation of Craig Interpolants in
     Satisfiability Modulo Theories", ACM TOCL 12(1), 2010), linear integer
     arithmetic with divisibility predicates (Griggio, Le, Sebastiani,
     "Efficient Interpolant Generation in Satisfiability Modulo Linear
     Integer Arithmetic", LMCS 8(3), 2012) and uninterpreted functions; on
     nonlinear arithmetic it prints an error ("can't build ie-local
     interpolant").  An integer interpolant may contain the indexed
     predicate [((_ divisible k) t)], which the repository's SMT-LIB reader
     does not know; it is read as [(= (mod t k) 0)], which means the same for
     every positive [k] whichever rounding the remainder uses (the remainder
     is zero exactly when [k] divides [t]).  The answer is read back over the
     arguments only and is not re-checked here.

   Encoding and reading are [ExternalSmt.SmtText]'s (variables renamed to
   [v0], [v1], ..., printed through CoAR's Z3 encoding, answers read back over
   the given variables only), shared with the Yices and cvc5 back ends; only
   the sorts Bool, Int and Real are encoded.  The logic is declared [ALL],
   which MathSAT 1.7.3 accepts for every query here.

   Every failure -- no binary, an unsupported sort, an error printed by
   MathSAT, an unreadable answer, [unknown], the wall-clock limit -- is an
   [`Unknown] or [`Unavailable] outcome, never an exception, except an
   asynchronous one (a CoAR timeout), which kills the child process and is
   re-raised. *)
open Core
open Ast
open Ast.LogicOld
module T = ExternalSmt.SmtText

(* The first of [./mathsat], [mathsat] on the PATH, [./optimathsat.exe],
   [optimathsat.exe] or [optimathsat] on the PATH that exists. *)
let binary () =
  List.find_map
    [ "mathsat"; "optimathsat.exe"; "optimathsat" ]
    ~f:ExternalSmt.ExtProcess.binary

let available () = Option.is_some (binary ())

(* [run ?wall_s script]: what MathSAT prints (standard output and error
   together) for [script], the process killed after [wall_s] seconds when
   given.  Pre: [binary ()] is [Some _].  The child is reaped before
   returning; an asynchronous exception arriving meanwhile kills it first. *)
let run ?wall_s script =
  ExternalSmt.ExtProcess.run
    ~bin:(Option.value_exn (binary ()))
    ~args:[] ?wall_s ~prefix:"coar_mathsat" script

let script_of ~options ~decls lines =
  String.concat ~sep:"\n"
    (List.map options ~f:(sprintf "(set-option :%s true)")
    @ [ "(set-logic ALL)" ] @ decls @ lines @ [ "(exit)" ])

(** {2 Values} *)

type value = Bool of bool | Integer of Z.t | Rational of Q.t

(* A value printed by [get-value], when it is an exact constant: an integer
   numeral, a decimal (an exact rational in SMT-LIB), [(- v)], [(/ a b)] with
   [b] non-zero, [true] or [false].  [None] for anything else. *)
let rec value_of = function
  | Sexp.Atom "true" -> Some (Bool true)
  | Sexp.Atom "false" -> Some (Bool false)
  | Sexp.Atom s -> (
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
      match value_of v with
      | Some (Integer z) -> Some (Integer (Z.neg z))
      | Some (Rational q) -> Some (Rational (Q.neg q))
      | _ -> None)
  | Sexp.List [ Sexp.Atom "/"; a; b ] -> (
      let num = function
        | Some (Integer z) -> Some (Q.of_bigint z)
        | Some (Rational q) -> Some q
        | _ -> None
      in
      match (num (value_of a), num (value_of b)) with
      | Some p, Some q when not (Q.equal q Q.zero) ->
          Some (Rational (Q.div p q))
      | _ -> None)
  | _ -> None

(* [value_fits sort v]: [v] is a value of [sort]: a Boolean of Bool, an
   integer of Int, a number of Real (an integer value of a real variable is
   printed without a decimal point). *)
let value_fits sort v =
  match (sort, v) with
  | T_bool.SBool, Bool _ -> true
  | T_int.SInt, Integer _ -> true
  | T_int.SInt, Rational q -> Z.equal (Q.den q) Z.one
  | T_real.SReal, (Integer _ | Rational _) -> true
  | _ -> false

(** {2 Reading interpolants} *)

(* [rewrite_divisible s]: [s] with every [((_ divisible k) t)] replaced by
   [(= (mod t k) 0)].  Exact for every positive numeral [k] (SMT-LIB's index
   of [divisible] is a positive numeral): under any rounding of integer
   division the remainder by [k] is zero exactly when [k] divides [t]. *)
let rec rewrite_divisible = function
  | Sexp.List
      [ Sexp.List [ Sexp.Atom "_"; Sexp.Atom "divisible"; Sexp.Atom k ]; t ] ->
      Sexp.List
        [
          Sexp.Atom "=";
          Sexp.List [ Sexp.Atom "mod"; rewrite_divisible t; Sexp.Atom k ];
          Sexp.Atom "0";
        ]
  | Sexp.List l -> Sexp.List (List.map l ~f:rewrite_divisible)
  | Sexp.Atom _ as a -> a

(** {2 Queries} *)

(* [check_sat ?wall_s ~report phi]: whether the quantifier-free [phi] is
   satisfiable.  Guarantees: [`Unsat] only when MathSAT printed [unsat];
   [`Sat vals] only when it printed [sat] and an exact constant of the right
   sort for every variable of [report] (each declared, so one [phi] does not
   mention gets an arbitrary value); [vals] lists them in [report]'s order.
   Anything else is [`Unknown] with the reason. *)
(* [read_answer ~report e out]: [check_sat]'s answer from MathSAT's output
   [out] for the script of the encoding [e] *)
let read_answer ~report (e : T.encoded) out =
        match T.sexps_of out with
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
              List.map report ~f:(fun (x, s) ->
                  let n = Ident.name_of_tvar (e.rename x) in
                  match List.Assoc.find pairs n ~equal:String.equal with
                  | None -> None
                  | Some v -> (
                      match value_of v with
                      | Some v when value_fits s v -> Some (x, v)
                      | _ -> None))
            in
            if List.for_all vals ~f:Option.is_some then
              `Sat (List.filter_opt vals)
            else `Unknown "unreadable or inexact model value"
        | Ok (Sexp.Atom a :: _) -> `Unknown a
        | Ok (s :: _) -> `Unknown (String.prefix (Sexp.to_string s) 200)
        | Ok [] -> `Unknown "no output"

(* [check_sat_script ~report phi]: the script [check_sat] runs and the reader
   of MathSAT's output for it, or the answer when nothing needs running *)
let check_sat_script ~report phi =
  if not (available ()) then `Done (`Unknown "no mathsat or optimathsat binary")
  else
    match T.encode ~extra:report [ phi ] with
    | exception T.Unsupported why -> `Done (`Unknown why)
    | exception exn_ when not (Common.Timer.is_async exn_) ->
        `Done (`Unknown (Exn.to_string exn_))
    | e ->
        let names =
          List.map report ~f:(fun (x, _) -> Ident.name_of_tvar (e.rename x))
        in
        let script =
          script_of ~options:[ "produce-models" ] ~decls:e.decls
            (List.map e.assertions ~f:(sprintf "(assert %s)")
            @ [ "(check-sat)" ]
            @
            if List.is_empty names then []
            else [ sprintf "(get-value (%s))" (String.concat ~sep:" " names) ])
        in
        `Script (script, read_answer ~report e)

(* [start_check_sat ?wall_s ~report phi]: [check_sat] with MathSAT started as
   a process the caller finishes ([ExternalSmt.ExtProcess.finish]) or stops,
   so that it can run beside another solver; [`Done] when nothing was
   started *)
let start_check_sat ?wall_s ~report phi =
  match check_sat_script ~report phi with
  | `Done answer -> `Done answer
  | `Script (script, read) ->
      `Started
        ( ExternalSmt.ExtProcess.start
            ~bin:(Option.value_exn (binary ()))
            ~args:[] ?wall_s ~prefix:"coar_mathsat" script,
          read )

let check_sat ?wall_s ~report phi =
  match check_sat_script ~report phi with
  | `Done answer -> answer
  | `Script (script, read) -> read (run ?wall_s script)


(* [interpolant ?wall_s ~args phi1 phi2]: Guarantees: [`Interpolant i] only
   when MathSAT answered [unsat] for [phi1 /\ not phi2] and printed an
   interpolant that reads as a formula over [args] alone (MathSAT's contract,
   not re-checked here: [phi1 => i], [i => phi2]); [`Sat] only when MathSAT
   answered [sat] for [phi1 /\ not phi2] (no interpolant exists); anything
   else, MathSAT's refusal on nonlinear arithmetic included, is
   [`Unavailable] with the reason. *)
let interpolant ?wall_s ~args phi1 phi2 =
  if not (available ()) then `Unavailable "no mathsat or optimathsat binary"
  else
    match T.encode ~extra:args [ phi1; Formula.negate phi2 ] with
    | exception T.Unsupported why -> `Unavailable why
    | exception exn_ when not (Common.Timer.is_async exn_) ->
        `Unavailable (Exn.to_string exn_)
    | e -> (
        let a, b =
          match e.assertions with [ a; b ] -> (a, b) | _ -> assert false
        in
        let script =
          script_of ~options:[ "produce-interpolants" ] ~decls:e.decls
            [
              sprintf "(assert (! %s :interpolation-group g1))" a;
              sprintf "(assert (! %s :interpolation-group g2))" b;
              "(check-sat)";
              "(get-interpolant (g1))";
            ]
        in
        match T.sexps_of (run ?wall_s script) with
        | Error why -> `Unavailable why
        | Ok (Sexp.Atom "sat" :: _) -> `Sat
        | Ok (Sexp.Atom "unsat" :: Sexp.List (Sexp.Atom "error" :: why) :: _) ->
            `Unavailable
              (String.concat ~sep:" " (List.map why ~f:Sexp.to_string))
        | Ok (Sexp.Atom "unsat" :: i :: _) -> (
            match
              T.read_formula ~args ~rename:e.rename ~back:e.back
                (rewrite_divisible i)
            with
            | Ok phi -> `Interpolant phi
            | Error why -> `Unavailable why)
        | Ok (Sexp.Atom a :: _) -> `Unavailable a
        | Ok (s :: _) -> `Unavailable (String.prefix (Sexp.to_string s) 200)
        | Ok [] -> `Unavailable "no output")
