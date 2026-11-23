(* Values of the unknowns proposed from outside the native back end's own
   solver -- typically by a floating-point optimiser -- and the schedule of
   small rational vectors along which they are tried.

   A candidate is only a proposal.  The native back end substitutes each
   vector of [schedule] for the unknowns in the encoded system, asks an exact
   solver for the multipliers of the resulting system (linear in the
   multipliers for the Farkas and Handelman certificates), and answers [sat]
   only after the values pass the same check every answer passes: each
   original entailment, with the values substituted, proved valid.  So a
   wrong, inexact or ill-matched candidate costs time and never an answer's
   correctness.

   Rounding: a floating-point value read exactly (a decimal is the rational
   it denotes) almost never makes a system with equalities hold, while a
   nearby rational with a small denominator often does, because the exact
   solutions of these systems are typically small rationals and the
   optimiser's answer is that solution plus its error.  Each coordinate is
   replaced by its last continued-fraction convergent with denominator at
   most [D] (a convergent [p/q] minimises [|q x - p|] among all fractions
   with denominator at most [q]), for [D] = 1, 10, 100, ...; the last
   vector of the schedule is the candidate itself, exactly. *)
open Core

(* [parse_value s]: the rational a decimal numeral denotes ([-1.25e-3],
   [3], [.5], [2.]), or a quotient [p/q] of integers; [None] for anything
   else, a zero denominator included.  Exact: no floating-point step. *)
let parse_value s =
  let s = String.strip s in
  let int_of str =
    if String.is_empty str || not (String.for_all str ~f:Char.is_digit) then
      None
    else Some (Z.of_string str)
  in
  match String.lsplit2 s ~on:'/' with
  | Some (p, q) -> (
      let sign, p =
        match String.chop_prefix p ~prefix:"-" with
        | Some p -> (Z.minus_one, p)
        | None -> (Z.one, p)
      in
      match (int_of p, int_of q) with
      | Some p, Some q when not (Z.equal q Z.zero) ->
          Some (Q.make (Z.mul sign p) q)
      | _ -> None)
  | None -> (
      let neg, s =
        match String.chop_prefix s ~prefix:"-" with
        | Some s -> (true, s)
        | None -> (false, Option.value (String.chop_prefix s ~prefix:"+") ~default:s)
      in
      let mantissa, exponent =
        match String.lsplit2 (String.lowercase s) ~on:'e' with
        | Some (m, e) -> (m, Some e)
        | None -> (s, None)
      in
      let exponent =
        match exponent with
        | None -> Some 0
        | Some e -> (
            let eneg, e =
              match String.chop_prefix e ~prefix:"-" with
              | Some e -> (true, e)
              | None ->
                  (false, Option.value (String.chop_prefix e ~prefix:"+") ~default:e)
            in
            match int_of e with
            | Some n when Z.fits_int n ->
                Some (if eneg then -Z.to_int n else Z.to_int n)
            | _ -> None)
      in
      let whole, frac =
        match String.lsplit2 mantissa ~on:'.' with
        | Some (w, f) -> (w, f)
        | None -> (mantissa, "")
      in
      let digits_ok str = String.for_all str ~f:Char.is_digit in
      if
        String.is_empty (whole ^ frac)
        || (not (digits_ok whole))
        || not (digits_ok frac)
      then None
      else
        match exponent with
        | None -> None
        | Some e ->
            let num = Z.of_string (whole ^ frac) in
            let shift = e - String.length frac in
            let q =
              if shift >= 0 then Q.of_bigint (Z.mul num (Z.pow (Z.of_int 10) shift))
              else Q.make num (Z.pow (Z.of_int 10) (-shift))
            in
            Some (if neg then Q.neg q else q))

(* [read text]: the candidate a file gives, one [name value] per line, and
   its key: a line [key HEX] makes the file a proposal for the one call whose
   [canonical_key] is [HEX], its names being that key's canonical names
   ([u0], [u1], ...); without it the names are the unknowns' own.  Blank
   lines and lines starting with [#] are skipped.  [Error] names the first
   line that is none of these, a name given twice, or a second key. *)
let read text =
  let lines = String.split_lines text in
  let key = ref None in
  List.foldi lines ~init:(Ok []) ~f:(fun i acc line ->
      Result.bind acc ~f:(fun acc ->
          let line = String.strip line in
          if String.is_empty line || String.is_prefix line ~prefix:"#" then
            Ok acc
          else
            match
              String.split_on_chars line ~on:[ ' '; '\t' ]
              |> List.filter ~f:(Fn.non String.is_empty)
            with
            | [ "key"; hex ] ->
                if Option.is_some !key then
                  Error (sprintf "line %d: a second key" (i + 1))
                else (
                  key := Some hex;
                  Ok acc)
            | [ name; value ] -> (
                if List.Assoc.mem acc ~equal:String.equal name then
                  Error (sprintf "line %d: %s given twice" (i + 1) name)
                else
                  match parse_value value with
                  | Some q -> Ok ((name, q) :: acc)
                  | None ->
                      Error (sprintf "line %d: cannot read the value %S" (i + 1) value))
            | _ -> Error (sprintf "line %d: expected \"name value\"" (i + 1))))
  |> Result.map ~f:(fun values -> (!key, List.rev values))

(* [schedule values]: the vectors tried, in order.  Vector [k] replaces each
   value by its last convergent with denominator at most [10^k]; the
   sequence stops at the first [k] where every coordinate is exact, so its
   last vector is [values] itself.  Consecutive equal vectors are given once.
   Post: non-empty; every vector names the same names in the same order;
   the error of each coordinate does not increase along the sequence
   ([ContFrac.best_convergent]); its length is at most two more than the
   number of decimal digits of the largest denominator. *)
let schedule values =
  let max_den =
    List.fold values ~init:Z.one ~f:(fun m (_, q) -> Z.max m (Q.den q))
  in
  let rec go d acc =
    let v =
      List.map values ~f:(fun (n, q) ->
          (n, Common.ContFrac.best_convergent ~max_den:d q))
    in
    let acc =
      match acc with
      | prev :: _
        when List.equal
               (fun (n1, q1) (n2, q2) -> String.equal n1 n2 && Q.equal q1 q2)
               prev v ->
          acc
      | _ -> v :: acc
    in
    if Z.geq d max_den then List.rev acc else go (Z.mul d (Z.of_int 10)) acc
  in
  go Z.one []

(* [complete values names]: [values] restricted to [names], followed by the
   value 0 for every name of [names] it leaves out (in [Set.to_list] order),
   and the number of names so filled.  Why: a candidate is computed from the
   system a call encoded, and an unknown of the call that occurs in no
   encoded case (every case mentioning it was dropped as infeasible) is in
   no such system, so a candidate never names it; requiring a value for it
   made such a candidate unusable on the very call it was computed for.  0 is
   what the native back end already gives an unknown a solver's model leaves
   out, and the filled values are checked like any other.  Post: every name
   of [names] has exactly one value; a value of [values] for a name of
   [names] is kept unchanged; every added value is 0.  Pre: no name is
   given twice in [values] ([read] refuses such a file). *)
let complete values names =
  let given = List.filter values ~f:(fun (n, _) -> Set.mem names n) in
  let missing =
    Set.to_list names
    |> List.filter ~f:(fun n -> not (List.Assoc.mem given ~equal:String.equal n))
  in
  (given @ List.map missing ~f:(fun n -> (n, Q.zero)), List.length missing)

(* [canonical_key ~names text]: a key of [text] that does not depend on how
   the variables in [names] happen to be named, and the renaming it used.
   Every maximal identifier token of [text] (letters, digits, [_], ['], [.],
   [!], [#], [$]) that is in [names] is replaced by [u0], [u1], ... in order of
   first occurrence; the key is the MD5 digest (hex) of the result.  Why: the
   unknowns and universals of a PQE call carry fresh names ([eps1052]) that
   differ between runs of the same input, so a proposal for "this call" made
   from one run's copy must be matched in another run by the call's content,
   never by the names.  Post: two texts equal up to a bijective renaming of
   [names]-tokens (applied consistently, first occurrences in the same
   order) get the same key; the second component maps each canonical name to
   the name it replaced, in order. *)
let canonical_key ~names text =
  let is_id c =
    Char.is_alphanum c
    || List.mem [ '_'; '\''; '.'; '!'; '#'; '$' ] c ~equal:Char.equal
  in
  let buf = Buffer.create (String.length text) in
  let map = Hashtbl.create (module String) in
  let order = ref [] in
  let n = String.length text in
  let rec go i =
    if i < n then
      if is_id text.[i] then (
        let j = ref i in
        while !j < n && is_id text.[!j] do
          incr j
        done;
        let tok = String.sub text ~pos:i ~len:(!j - i) in
        (if names tok then
           let c =
             match Hashtbl.find map tok with
             | Some c -> c
             | None ->
                 let c = sprintf "u%d" (Hashtbl.length map) in
                 Hashtbl.set map ~key:tok ~data:c;
                 order := (c, tok) :: !order;
                 c
           in
           Buffer.add_string buf c
         else Buffer.add_string buf tok);
        go !j)
      else (
        Buffer.add_char buf text.[i];
        go (i + 1))
  in
  go 0;
  (Stdlib.Digest.to_hex (Stdlib.Digest.string (Buffer.contents buf)), List.rev !order)
