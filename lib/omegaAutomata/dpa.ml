(* Deterministic parity automata over finite alphabets of events, as the
   translations of probabilistic programs into QFL read them.

   An automaton has states [0 .. states-1], an initial state, atomic
   propositions (the names of the program's events), for each state a list of
   edges guarded by Boolean formulas over the propositions, and a priority per
   state.  Priorities follow the convention of the QFL translation: an
   infinite run is accepting iff the least priority seen infinitely often is
   even, and every priority is at least 1.

   Letters.  A program step emits at most one event, so the letters the
   automaton reads are "exactly the proposition [a] holds" for one event [a];
   [step q a] is the unique successor on that letter.  [check_events] verifies,
   for every state and every event, that exactly one edge is enabled: this is
   the determinism and completeness the translations rely on, checked on the
   letters that occur rather than taken from the file's [properties] line.

   Reading.  [of_hoa] reads the subset of the Hanoi Omega-Automata format
   (Babiak et al., CAV 2015) that Spot prints for
   [ltl2tgba -D -P -S -C --colored-parity="min even" -H]: state-based acceptance,
   explicit labels over proposition indices, at most one colour per state, and
   acceptance "parity min even k" or "parity min odd k".  A state with no
   colour (Spot omits the "colored" guarantee once [-C] completes the
   automaton) reads as colour [k]: under min parity a run that sees no colour
   infinitely often is accepted exactly when [k] has the accepting parity, which
   is what colour [k], larger than every other, gives.  A colour [c] becomes
   priority [c + 2] under "min even" and [c + 1] under "min odd", which keeps
   the least recurring value's parity meaning "accepting" in both.  Anything
   else (transition-based colours, aliases, max parity) is refused with the reason.

   [of_ltl] asks Spot for the automaton of an LTL formula over the events. *)
open Core

type label =
  | True
  | False
  | Ap of int
  | Not of label
  | And of label * label
  | Or of label * label

type t = {
  states : int;
  initial : int;
  aps : string list;
  priority : int array;
  edges : (label * int) list array;
}

exception Refused of string

let refuse fmt = ksprintf (fun s -> raise (Refused s)) fmt

let rec eval valuation = function
  | True -> true
  | False -> false
  | Ap i -> valuation i
  | Not l -> not (eval valuation l)
  | And (a, b) -> eval valuation a && eval valuation b
  | Or (a, b) -> eval valuation a || eval valuation b

let index_of_event dpa event =
  List.findi dpa.aps ~f:(fun _ ap -> String.equal ap event) |> Option.map ~f:fst

(* the successors of [q] on the letter where only [event] holds; an event the
   automaton does not mention makes every proposition false *)
let successors dpa q event =
  let i = index_of_event dpa event in
  let valuation j = match i with Some i -> i = j | None -> false in
  List.filter_map dpa.edges.(q) ~f:(fun (l, dst) ->
      if eval valuation l then Some dst else None)

let step dpa q event =
  match successors dpa q event with
  | [ q' ] -> q'
  | [] -> refuse "state %d has no successor on event %s" q event
  | _ -> refuse "state %d has several successors on event %s" q event

let check_events dpa events =
  for q = 0 to dpa.states - 1 do
    List.iter events ~f:(fun e -> ignore (step dpa q e : int))
  done

let max_priority dpa = Array.fold dpa.priority ~init:1 ~f:Int.max

(** {2 HOA} *)

(* labels: or := and ('|' and)* ; and := not ('&' not)* ;
   not := '!' not | 't' | 'f' | int | '(' or ')' *)
let label_of_string s =
  let n = String.length s in
  let pos = ref 0 in
  let rec skip () =
    if !pos < n && Char.is_whitespace s.[!pos] then (
      incr pos;
      skip ())
  in
  let peek () =
    skip ();
    if !pos < n then Some s.[!pos] else None
  in
  let eat c =
    if Option.equal Char.equal (peek ()) (Some c) then incr pos
    else refuse "label %S: expected %c at %d" s c !pos
  in
  let rec or_ () =
    let a = and_ () in
    if Option.equal Char.equal (peek ()) (Some '|') then (
      incr pos;
      Or (a, or_ ()))
    else a
  and and_ () =
    let a = not_ () in
    if Option.equal Char.equal (peek ()) (Some '&') then (
      incr pos;
      And (a, and_ ()))
    else a
  and not_ () =
    match peek () with
    | Some '!' ->
        incr pos;
        Not (not_ ())
    | Some 't' ->
        incr pos;
        True
    | Some 'f' ->
        incr pos;
        False
    | Some '(' ->
        incr pos;
        let l = or_ () in
        eat ')';
        l
    | Some c when Char.is_digit c ->
        let start = !pos in
        while !pos < n && Char.is_digit s.[!pos] do
          incr pos
        done;
        Ap (Int.of_string (String.sub s ~pos:start ~len:(!pos - start)))
    | _ -> refuse "label %S: unexpected input at %d" s !pos
  in
  let l = or_ () in
  if Option.is_some (peek ()) then refuse "label %S: trailing input" s;
  l

let quoted_strings s =
  let parts = String.split s ~on:'"' in
  List.filteri parts ~f:(fun i _ -> i % 2 = 1)

let of_hoa text =
  let lines =
    String.split_lines text |> List.map ~f:String.strip
    |> List.filter ~f:(Fn.non String.is_empty)
  in
  let header, body =
    match List.split_while lines ~f:(Fn.non (String.equal "--BODY--")) with
    | header, _ :: body -> (header, body)
    | _ -> refuse "no --BODY-- line"
  in
  let field name =
    List.find_map header ~f:(fun l ->
        String.chop_prefix l ~prefix:(name ^ ":") |> Option.map ~f:String.strip)
  in
  let states =
    match field "States" with
    | Some n -> Int.of_string n
    | None -> refuse "no States: line"
  in
  let initial =
    match field "Start" with
    | Some s -> (
        match String.split s ~on:'&' with
        | [ s ] -> Int.of_string (String.strip s)
        | _ -> refuse "a conjunction of initial states")
    | None -> refuse "no Start: line"
  in
  let aps = match field "AP" with Some s -> quoted_strings s | None -> [] in
  let shift, colours =
    let count s prefix =
      match
        Int.of_string_opt (String.strip (String.chop_prefix_exn s ~prefix))
      with
      | Some k -> k
      | None -> refuse "acceptance %S: no colour count" s
    in
    match field "acc-name" with
    | Some s when String.is_prefix s ~prefix:"parity min even" ->
        (2, count s "parity min even")
    | Some s when String.is_prefix s ~prefix:"parity min odd" ->
        (1, count s "parity min odd")
    | Some s -> refuse "acceptance %S: only min-parity is read" s
    | None -> refuse "no acc-name: line"
  in
  if List.exists header ~f:(String.is_prefix ~prefix:"Alias:") then
    refuse "aliases are not read";
  let priority = Array.create ~len:states (-1) in
  let edges = Array.create ~len:states [] in
  let current = ref None in
  List.iter body ~f:(fun l ->
      if String.equal l "--END--" then ()
      else if String.is_prefix l ~prefix:"State:" then (
        let rest = String.strip (String.chop_prefix_exn l ~prefix:"State:") in
        let q =
          Int.of_string
            (List.hd_exn
               (String.split rest ~on:' '
               |> List.filter ~f:(Fn.non String.is_empty)))
        in
        (match String.lsplit2 rest ~on:'{' with
        | Some (_, cs) -> (
            match
              String.split (String.rstrip ~drop:(Char.equal '}') cs) ~on:' '
            with
            | [ c ] -> priority.(q) <- Int.of_string c + shift
            | _ -> refuse "state %d has %s colours, one expected" q cs)
        | None -> priority.(q) <- colours + shift);
        current := Some q)
      else
        match (!current, String.lsplit2 l ~on:']') with
        | Some q, Some (lab, rest) ->
            let lab = String.chop_prefix_exn (String.strip lab) ~prefix:"[" in
            let rest = String.strip rest in
            if String.contains rest '{' then
              refuse
                "a transition-based colour (state-based acceptance is read)";
            edges.(q) <-
              edges.(q) @ [ (label_of_string lab, Int.of_string rest) ]
        | _ -> refuse "unreadable body line %S" l);
  Array.iteri priority ~f:(fun q p ->
      if p < 0 then refuse "state %d is declared but has no State: line" q);
  { states; initial; aps; priority; edges }

(** {2 Spot} *)

(* The formula is passed inside double quotes to a shell started with
   [bash -c '...'], so it may not contain a quote, a dollar sign, a backquote
   or a backslash. *)
let of_ltl formula =
  if String.exists formula ~f:(fun c -> String.mem "\"'$`\\" c) then
    refuse "the LTL formula %S contains a quote, $, backquote or backslash"
      formula;
  let out =
    try
      Common.Util.Command.sync_command
        (Common.Util.Command.resolve_tool "ltl2tgba")
        [
          "-D";
          "-P";
          "-S";
          "-C";
          "--colored-parity=\"min even\"";
          "-H";
          "\"" ^ formula ^ "\"";
        ]
        []
    with Common.Util.Command.Shell_error out ->
      refuse "ltl2tgba failed on %S (install Spot or link ./ltl2tgba): %s"
        formula out
  in
  of_hoa (String.concat ~sep:"\n" out)
