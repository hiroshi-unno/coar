(* Yices 2 as an external SMT solver, driven through its SMT-LIB 2 front end
   ([yices-smt2]) as a process over a temporary file.

   Yices is GPL-3; it is never linked into CoAR, only run as a separate
   program, found as [./yices-smt2] in the working directory and otherwise on
   the PATH.  It runs with [--incremental --mcsat]: MCSAT is the procedure
   that decides nonlinear real arithmetic and the one that answers model
   interpolation queries.

   Two questions are offered:
   - [check_sat]: satisfiability of a quantifier-free formula over Booleans,
     integers and reals, with the values of chosen variables.  Yices prints an
     irrational algebraic value as a decimal approximation (the square root
     of 2 as [1.414214]), so a value printed with a decimal point is marked
     [exact = false]; integers and quotients of integers are exact.
   - [model_interpolant]: given a formula [b] and exact values [m] of some of
     its variables (the arguments), Yices's [check-sat-assuming-model] decides
     [b] with the arguments fixed to [m]; when that is unsatisfiable,
     [get-unsat-model-interpolant] returns a formula [i] over the arguments
     with [b => i] valid and [i] false at [m] (model interpolation, Jovanović
     and Dutertre, "Interpolation and Model Checking for Nonlinear
     Arithmetic", CAV 2021).  Values must be rational: the command takes
     constants, and an algebraic number has no constant syntax.

   Encoding and reading are [ExternalSmt.SmtText]'s (variables renamed to
   [v0], [v1], ..., printed through CoAR's Z3 encoding, answers read back over
   the arguments only), and the process is run by [ExternalSmt.ExtProcess],
   both shared with the cvc5 back end.

   Every failure -- no binary, an unsupported sort, an error printed by
   Yices, an unreadable answer, [unknown], Yices's own timeout -- is an
   [`Unavailable] (or [`Unknown]) outcome, never an exception, except an
   asynchronous one (a CoAR timeout), which kills the child process and is
   re-raised. *)
open Core
open Ast
open Ast.LogicOld

let binary () = ExternalSmt.ExtProcess.binary "yices-smt2"
let available () = Option.is_some (binary ())

(** {2 Running} *)

(* [run ?timeout script]: the lines Yices prints (standard output and error
   together) for the SMT-LIB [script].  [timeout] is Yices's own limit in
   seconds.  Pre: [binary ()] is [Some _].  The child is reaped before
   returning; an asynchronous exception arriving meanwhile kills it first. *)
let run ?timeout script =
  ExternalSmt.ExtProcess.run
    ~bin:(Option.value_exn (binary ()))
    ~args:
      ([ "--incremental"; "--mcsat" ]
      @ match timeout with None -> [] | Some s -> [ "-t"; Int.to_string s ])
    ~prefix:"coar_yices" script

(** {2 Printing and reading} *)

module T = ExternalSmt.SmtText

exception Unsupported = T.Unsupported

let value_text = T.value_text

(* [encode ~extra phi]: the declarations, the assertion text, the
   substitution back and the renaming of a variable ([SmtText.encode] on one
   formula). *)
let encode ~extra phi =
  let e = T.encode ~extra [ phi ] in
  (e.decls, List.hd_exn e.assertions, e.back, e.rename)

let sexps_of = T.sexps_of

(* a decimal literal [d.ddd] as an exact rational *)
let q_of_decimal s =
  match String.lsplit2 s ~on:'.' with
  | None -> Q.of_string s
  | Some (i, f) ->
      let den = Z.pow (Z.of_int 10) (String.length f) in
      Q.make
        Z.(
          add
            (mul (of_string (if String.is_empty i then "0" else i)) den)
            (of_string f))
        den

(* A value printed by [get-value]: its rational value and whether it is
   exact (no decimal point anywhere), or a Boolean. *)
let rec value_of = function
  | Sexp.Atom "true" -> `Bool true
  | Sexp.Atom "false" -> `Bool false
  | Sexp.Atom s -> (
      match q_of_decimal s with
      | q -> `Num (q, not (String.mem s '.'))
      | exception exn_ when not (Common.Timer.is_async exn_) -> `Bad)
  | Sexp.List [ Sexp.Atom "-"; v ] -> (
      match value_of v with `Num (q, e) -> `Num (Q.neg q, e) | _ -> `Bad)
  | Sexp.List [ Sexp.Atom "/"; a; b ] -> (
      match (value_of a, value_of b) with
      | `Num (p, e1), `Num (q, e2) when not (Q.equal q Q.zero) ->
          `Num (Q.div p q, e1 && e2)
      | _ -> `Bad)
  | _ -> `Bad

(** {2 Queries} *)

type value = { term : Term.t; exact : bool }

(* [check_sat_script ~report phi]: the script [check_sat] runs and the
   reader of what Yices prints for it ([`Script]), or the answer when there
   is nothing to run ([`Done]: no binary, an input the encoding refuses). *)
let check_sat_script ~report phi =
  if not (available ()) then `Done (`Unknown "no yices-smt2 binary")
  else
    match encode ~extra:report phi with
    | exception Unsupported why -> `Done (`Unknown why)
    | exception exn_ when not (Common.Timer.is_async exn_) ->
        `Done (`Unknown (Exn.to_string exn_))
    | decls, assertion, _back, rename ->
        let names =
          List.map report ~f:(fun (x, _) -> Ident.name_of_tvar (rename x))
        in
        let script =
          String.concat ~sep:"\n"
            ([ "(set-logic ALL)" ] @ decls
            @ [ sprintf "(assert %s)" assertion; "(check-sat)" ]
            @ (if List.is_empty names then []
               else
                 [ sprintf "(get-value (%s))" (String.concat ~sep:" " names) ])
            @ [ "(exit)" ])
        in
        `Script
          ( script,
            fun output ->
              match sexps_of output with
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
                        let n = Ident.name_of_tvar (rename x) in
                        match List.Assoc.find pairs n ~equal:String.equal with
                        | None -> None
                        | Some v -> (
                            match (value_of v, s) with
                            | `Bool b, T_bool.SBool ->
                                Some
                                  ( x,
                                    {
                                      term =
                                        T_bool.of_formula
                                          (if b then Formula.mk_true ()
                                           else Formula.mk_false ());
                                      exact = true;
                                    } )
                            | `Num (q, e), T_real.SReal ->
                                Some (x, { term = T_real.mk_real q; exact = e })
                            | `Num (q, e), T_int.SInt
                              when Z.equal (Q.den q) Z.one ->
                                Some
                                  ( x,
                                    { term = T_int.mk_int (Q.num q); exact = e }
                                  )
                            | _ -> None))
                  in
                  if List.for_all vals ~f:Option.is_some then
                    `Sat (List.filter_opt vals)
                  else `Unknown "unreadable model value"
              | Ok (Sexp.Atom a :: _) -> `Unknown a
              | Ok (s :: _) -> `Unknown (String.prefix (Sexp.to_string s) 200)
              | Ok [] -> `Unknown "no output" )

(* [check_sat ?timeout ~report phi]: whether the quantifier-free [phi] is
   satisfiable; on [`Sat], the values of the variables of [report] (each
   declared, so one [phi] does not mention gets an arbitrary value), with
   [exact = false] for a value Yices printed as a decimal approximation. *)
let check_sat ?timeout ~report phi =
  match check_sat_script ~report phi with
  | `Done answer -> answer
  | `Script (script, read) -> read (run ?timeout script)

(* [start_check_sat ?timeout ~report phi]: [check_sat] begun in a process of
   its own and not waited for ([`Started (p, read)]: [read
   (ExternalSmt.ExtProcess.finish p)] is [check_sat]'s answer, and
   [ExternalSmt.ExtProcess.stop p] ends the process early), or its answer
   when there is nothing to run ([`Done]).  With [timeout] (seconds) the
   process is also stopped by [timeout] one second after Yices's own limit,
   so [finish] returns within [timeout + 2] seconds. *)
let start_check_sat ?timeout ~report phi =
  match check_sat_script ~report phi with
  | `Done answer -> `Done answer
  | `Script (script, read) ->
      `Started
        ( ExternalSmt.ExtProcess.start
            ~bin:(Option.value_exn (binary ()))
            ~args:
              ([ "--incremental"; "--mcsat" ]
              @
              match timeout with
              | None -> []
              | Some s -> [ "-t"; Int.to_string s ])
            ?wall_s:(Option.map timeout ~f:(fun s -> s + 1))
            ~prefix:"coar_yices" script,
          read )

(* [model_interpolant ?timeout ~args ~values b]: [values] gives each
   variable of [args] a rational, integer or Boolean constant.
   Guarantees: [`Interpolant i] only when Yices answered [unsat] for [b]
   under [values] and printed [i], which reads as a formula over [args]
   alone (Yices's contract, not re-checked here: [b => i] and [i] false at
   [values]); [`Sat] only when Yices answered [sat]; anything else is
   [`Unavailable] with the reason, including a value that is not such a
   constant. *)
let model_interpolant ?timeout ~args ~values b =
  if not (available ()) then `Unavailable "no yices-smt2 binary"
  else
    match
      let decls, assertion, back, rename = encode ~extra:args b in
      let names, vals =
        List.unzip
        @@ List.map args ~f:(fun (x, s) ->
            let v =
              match List.Assoc.find values x ~equal:Ident.tvar_equal with
              | Some v -> v
              | None ->
                  raise (Unsupported ("no value for " ^ Ident.name_of_tvar x))
            in
            (Ident.name_of_tvar (rename x), value_text s v))
      in
      (decls, assertion, back, rename, names, vals)
    with
    | exception Unsupported why -> `Unavailable why
    | exception exn_ when not (Common.Timer.is_async exn_) ->
        `Unavailable (Exn.to_string exn_)
    | decls, assertion, back, rename, names, vals -> (
        let script =
          String.concat ~sep:"\n"
            ([
               "(set-option :produce-unsat-model-interpolants true)";
               "(set-logic ALL)";
             ]
            @ decls
            @ [
                sprintf "(assert %s)" assertion;
                sprintf "(check-sat-assuming-model (%s) (%s))"
                  (String.concat ~sep:" " names)
                  (String.concat ~sep:" " vals);
                "(get-unsat-model-interpolant)";
                "(exit)";
              ])
        in
        let output = run ?timeout script in
        match sexps_of output with
        | Error why -> `Unavailable why
        | Ok (Sexp.Atom "sat" :: _) -> `Sat
        | Ok (Sexp.Atom "unsat" :: i :: _) -> (
            match T.read_formula ~args ~rename ~back i with
            | Ok phi -> `Interpolant phi
            | Error why -> `Unavailable why)
        | Ok (Sexp.Atom a :: _) -> `Unavailable a
        | Ok (s :: _) -> `Unavailable (String.prefix (Sexp.to_string s) 200)
        | Ok [] -> `Unavailable "no output")
