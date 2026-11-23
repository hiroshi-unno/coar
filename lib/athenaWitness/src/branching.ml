(* Branching waypoints for a FALSE result of termination, read from the
   input's text and the lines' loop visits.

   Why: CPAchecker 4.2.2 validates a YAML non-termination witness by taking
   the recurrent set to be [true] at the location just after the stem's last
   waypoint (the program's entry when there is no stem), by refusing every
   assumption the cycle can make other than an equality on a
   nondeterministic value, and by exploring from every state at that
   location.  A cycle of assumptions [1] at a loop statement, and a stem of
   assumptions at the first visit of each loop, are therefore never
   confirmed; a cycle of branching waypoints with no stem (a program that
   goes on forever from its entry), or a stem of branching waypoints that
   ends where every state goes on forever, can be.

   Validity rests on the format's reading: a follow or cycle waypoint
   matches the first evaluation of its location after the previous segment.
   So at each location this module writes a waypoint for every evaluation
   of the statement there along the lasso, in order, or none at all; each
   check below that fails gives none for that location (raising [No]
   internally), never a partial sequence. *)

open Invariants

exception No of string

let no fmt = Printf.ksprintf (fun s -> raise (No s)) fmt

(* -- The input's text ------------------------------------------------------ *)

(* The input as one string, and the offset of each line's first character. *)
type text = { s : string; line_start : int array }

let text_of (input_lines : string array) =
  let b = Buffer.create 4096 in
  let n = Array.length input_lines in
  let starts = Array.make (n + 1) 0 in
  Array.iteri
    (fun i l ->
      starts.(i) <- Buffer.length b;
      Buffer.add_string b l;
      Buffer.add_char b '\n')
    input_lines;
  starts.(n) <- Buffer.length b;
  { s = Buffer.contents b; line_start = starts }

let offset t (line, col) =
  if line < 1 || line >= Array.length t.line_start then no "line %d outside the input" line;
  let o = t.line_start.(line - 1) + col - 1 in
  if col < 1 || o >= t.line_start.(line) then no "column %d outside line %d" col line;
  o

(* The (line, column), from 1, of offset [o]. *)
let position t o =
  let rec find l = if l + 1 < Array.length t.line_start && t.line_start.(l + 1) <= o then find (l + 1) else l in
  let l = find 0 in
  (l + 1, o - t.line_start.(l) + 1)

let is_ident c = c = '_' || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9')

let rec skip_ws t i =
  if i < String.length t.s && match t.s.[i] with ' ' | '\t' | '\n' | '\r' -> true | _ -> false then skip_ws t (i + 1)
  else i

let keyword_at t i kw =
  let n = String.length kw in
  i + n <= String.length t.s
  && String.sub t.s i n = kw
  && (i = 0 || not (is_ident t.s.[i - 1]))
  && (i + n = String.length t.s || not (is_ident t.s.[i + n]))

(* The offset of the bracket closing the one at [i]; a string or character
   literal, a directive or a comment inside refuses (they can hold brackets). *)
let matching t i =
  let o = t.s.[i] in
  let c = match o with '(' -> ')' | '{' -> '}' | _ -> no "not a bracket at offset %d" i in
  let n = String.length t.s in
  let rec go j d =
    if j >= n then no "an unbalanced %c" o
    else
      match t.s.[j] with
      | '"' | '\'' | '#' -> no "a literal or a directive inside brackets"
      | '/' when j + 1 < n && (t.s.[j + 1] = '*' || t.s.[j + 1] = '/') -> no "a comment inside brackets"
      | ch when ch = o -> go (j + 1) (d + 1)
      | ch when ch = c -> if d = 0 then j else go (j + 1) (d - 1)
      | _ -> go (j + 1) d
  in
  go (i + 1) 0

(* The identifiers in [a, b), each with its offset. *)
let words t a b =
  let r = ref [] and i = ref a in
  while !i < b do
    if is_ident t.s.[!i] && (!i = 0 || not (is_ident t.s.[!i - 1])) then begin
      let j = ref !i in
      while !j < b && is_ident t.s.[!j] do incr j done;
      r := (String.sub t.s !i (!j - !i), !i) :: !r;
      i := !j
    end
    else incr i
  done;
  List.rev !r

(* A [while (C) { ... }] loop statement at offset [start]. *)
type loop = { start : int; cond : string; body_open : int; body_close : int }

let while_at t i =
  if not (keyword_at t i "while") then no "the statement at offset %d is no while loop" i;
  let p = skip_ws t (i + 5) in
  if p >= String.length t.s || t.s.[p] <> '(' then no "no ( after while";
  let pc = matching t p in
  let b = skip_ws t (pc + 1) in
  if b >= String.length t.s || t.s.[b] <> '{' then no "a while loop whose body is not a block";
  { start = i; cond = String.sub t.s (p + 1) (pc - p - 1); body_open = b; body_close = matching t b }

let inside (l : loop) o = o = l.start || (o > l.body_open && o < l.body_close)

(* The loop is left only by its condition: no break, goto, return or
   longjmp in its body (continue goes back to the condition). *)
let check_exits t (l : loop) =
  match
    List.find_opt (fun (w, _) -> List.mem w [ "break"; "goto"; "return"; "longjmp" ]) (words t l.body_open l.body_close)
  with
  | Some (w, _) -> no "a %s in the body of the loop at offset %d" w l.start
  | None -> ()

(* No goto can enter [l] again once it has exited: no goto at or after [l]'s
   start jumps to a label at or before it, except to a label whose statement
   is a goto to itself ([L: goto L;], which never goes on). *)
let check_reentry t (l : loop) =
  let ws = Array.of_list (words t 0 (String.length t.s)) in
  let n = Array.length ws in
  let label_def name =
    let rec find k =
      if k >= n then None
      else
        let w, o = ws.(k) in
        let after = skip_ws t (o + String.length w) in
        if
          w = name
          && (k = 0 || fst ws.(k - 1) <> "goto")
          && after < String.length t.s
          && t.s.[after] = ':'
          && (after + 1 >= String.length t.s || t.s.[after + 1] <> ':')
        then
          let self = k + 2 < n && fst ws.(k + 1) = "goto" && fst ws.(k + 2) = name in
          Some (o, self)
        else find (k + 1)
    in
    find 0
  in
  Array.iteri
    (fun k (w, o) ->
      if w = "goto" && k + 1 < n && o >= l.start then
        let target = fst ws.(k + 1) in
        match label_def target with
        | None -> no "a goto to %s, whose label is not found" target
        | Some (lo, self) -> if lo <= l.start && not self then no "a goto to %s can enter the loop again" target)
    ws

(* -- Conditions ------------------------------------------------------------ *)

type ctoken = Id of string | Num of Z.t | Op of string

let tokens s =
  let n = String.length s in
  let is_digit c = c >= '0' && c <= '9' in
  let is_start c = c = '_' || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') in
  let rec go i acc =
    if i >= n then List.rev acc
    else
      let c = s.[i] in
      if c = ' ' || c = '\t' || c = '\n' || c = '\r' then go (i + 1) acc
      else if is_start c then begin
        let j = ref i in
        while !j < n && (is_start s.[!j] || is_digit s.[!j]) do incr j done;
        go !j (Id (String.sub s i (!j - i)) :: acc)
      end
      else if is_digit c then begin
        let j = ref i in
        while !j < n && is_digit s.[!j] do incr j done;
        let lit = String.sub s i (!j - i) in
        if !j < n && (is_start s.[!j] || s.[!j] = '.') then no "a constant with a suffix or a fraction: %s" lit;
        if String.length lit > 1 && lit.[0] = '0' then no "an octal constant %s" lit;
        go !j (Num (Z.of_string lit) :: acc)
      end
      else
        let two = if i + 1 < n then String.sub s i 2 else "" in
        match two with
        | "||" | "&&" | "==" | "!=" | "<=" | ">=" -> go (i + 2) (Op two :: acc)
        | _ -> (
            match c with
            | '<' | '>' | '+' | '-' | '*' | '!' | '(' | ')' -> go (i + 1) (Op (String.make 1 c) :: acc)
            | _ -> no "a character %C in a condition" c)
  in
  go 0 []

let int_min = Z.neg (Z.shift_left Z.one 31)
let int_max = Z.pred (Z.shift_left Z.one 31)

(* The truth of condition [s] as C computes it over [int], under [env]
   (input name -> value); identifiers of int-ranged variables, decimal int
   constants, + - *, comparisons, ! && ||, parentheses; anything else, a
   name without a value or arithmetic leaving int refuses. *)
let eval_condition env s =
  let toks = ref (tokens s) in
  let peek () = match !toks with t :: _ -> Some t | [] -> None in
  let next () =
    match !toks with
    | t :: rest ->
        toks := rest;
        t
    | [] -> no "the condition ends early"
  in
  let in_int z = if Z.lt z int_min || Z.gt z int_max then no "a value outside int" else z in
  let bool b = if b then Z.one else Z.zero in
  let truth z = not (Z.equal z Z.zero) in
  let rec disj () =
    let a = conj () in
    match peek () with
    | Some (Op "||") ->
        ignore (next ());
        let b = disj () in
        bool (truth a || truth b)
    | _ -> a
  and conj () =
    let a = cmp () in
    match peek () with
    | Some (Op "&&") ->
        ignore (next ());
        let b = conj () in
        bool (truth a && truth b)
    | _ -> a
  and cmp () =
    let a = add () in
    match peek () with
    | Some (Op (("<" | "<=" | ">" | ">=" | "==" | "!=") as op)) ->
        ignore (next ());
        let r = Z.compare a (add ()) in
        bool
          (match op with
          | "<" -> r < 0
          | "<=" -> r <= 0
          | ">" -> r > 0
          | ">=" -> r >= 0
          | "==" -> r = 0
          | _ -> r <> 0)
    | _ -> a
  and add () =
    let rec more a =
      match peek () with
      | Some (Op "+") ->
          ignore (next ());
          more (in_int (Z.add a (mul ())))
      | Some (Op "-") ->
          ignore (next ());
          more (in_int (Z.sub a (mul ())))
      | _ -> a
    in
    more (mul ())
  and mul () =
    let rec more a =
      match peek () with
      | Some (Op "*") ->
          ignore (next ());
          more (in_int (Z.mul a (unary ())))
      | _ -> a
    in
    more (unary ())
  and unary () =
    match next () with
    | Op "!" -> bool (not (truth (unary ())))
    | Op "-" -> in_int (Z.neg (unary ()))
    | Op "(" -> (
        let v = disj () in
        match next () with Op ")" -> v | _ -> no "an unbalanced parenthesis")
    | Num z -> in_int z
    | Id x -> ( match List.assoc_opt x env with Some v -> v | None -> no "no value of %s" x)
    | Op o -> no "an operator %s where an operand is due" o
  in
  let v = disj () in
  if !toks <> [] then no "more after the condition";
  truth v

(* A condition that changes no variable: no assignment, ++ or --. *)
let pure_condition c =
  let n = String.length c in
  let rec ok i =
    if i >= n then true
    else
      match c.[i] with
      | '=' ->
          let prev = if i > 0 then c.[i - 1] else ' ' and nxt = if i + 1 < n then c.[i + 1] else ' ' in
          (nxt = '=' || List.mem prev [ '='; '!'; '<'; '>' ]) && ok (i + if nxt = '=' then 2 else 1)
      | '+' when i + 1 < n && c.[i + 1] = '+' -> false
      | '-' when i + 1 < n && c.[i + 1] = '-' -> false
      | _ -> ok (i + 1)
  in
  ok 0

(* The values a line gives, by input name, of int-ranged variables. *)
let env_of (record : Record.t) func (vars : cvar list) expr =
  let value = function
    | Atom a when a <> "" && String.for_all (fun c -> c >= '0' && c <= '9') a -> Some (Z.of_string a)
    | List [ Atom "-"; Atom a ] when a <> "" && String.for_all (fun c -> c >= '0' && c <= '9') a ->
        Some (Z.neg (Z.of_string a))
    | _ -> None
  in
  List.filter_map
    (function
      | List [ Atom "="; Atom name; v ] -> (
          match (List.find_opt (fun (cv : cvar) -> cv.cname = name) vars, value v) with
          | Some cv, Some z -> (
              match resolve record func cv with
              | original, (lo, hi) when Z.geq lo int_min && Z.leq hi int_max -> Some (original, z)
              | _ -> None
              | exception Drop _ -> None)
          | _ -> None)
      | _ -> None)
    (conjuncts expr)

(* -- Waypoints ------------------------------------------------------------- *)

let waypoint ~input_file ~action t o value =
  let line, column = position t o in
  {
    Witness.wp_type = Branching;
    action;
    wp_location = { file_name = input_file; line; column = Some column; function_ = Some "main" };
    constraint_ = Some { value = (if value then "true" else "false"); format = None };
    thread_id = None;
  }

(* Where a line stands in the input, as an offset, and its function. *)
let line_offset (record : Record.t) t = function
  | Line { place = Loop loc; func; _ } -> (
      match List.assoc_opt loc (loop_heads record) with
      | Some (pos : Record.input_position) -> Option.map (fun c -> (offset t (pos.line, c), func)) pos.column
      | None -> None)
  | Line { place = Stmt _ as place; func; _ } -> (
      match statement_of record func place with
      | Some (pos : Record.input_position) -> Option.map (fun c -> (offset t (pos.line, c), func)) pos.column
      | None -> None)
  | Round_loop { loc; func } -> (
      match List.assoc_opt loc (loop_heads record) with
      | Some (pos : Record.input_position) -> Option.map (fun c -> (offset t (pos.line, c), func)) pos.column
      | None -> None)
  | _ -> None

(* [stemless]: when the round's loops ([round-loop] lines, all of main) lie
   in one while loop [L] of main, [L] is left only by its condition and
   cannot be entered again after leaving, the witness whose only segment is
   a cycle branching waypoint [true] at [L].  Valid: the round never leaves
   [L] (leaving needs its condition false, and coming back needs an
   enclosing loop, which would be a loop of the round outside [L], or a
   goto, both excluded), so no evaluation of [L]'s condition before or in
   the round is false, and the round evaluates it once per round at least
   ([L] is a loop of the round). *)
let stemless (record : Record.t) ~input_file ~input_lines note lines =
  try
    let t = text_of input_lines in
    let loops =
      List.filter_map
        (function
          | Round_loop _ as l -> (
              match line_offset record t l with
              | Some (o, "main") -> Some o
              | Some (_, f) -> no "a loop of the round in %s" f
              | None -> no "a loop of the round that stands at no input loop")
          | _ -> None)
        lines
    in
    if loops = [] then no "no loop in the round";
    let enclosing =
      List.filter_map
        (fun o ->
          match while_at t o with
          | l when List.for_all (inside l) loops -> Some l
          | _ -> None
          | exception No _ -> None)
        loops
    in
    match enclosing with
    | [] -> no "no while loop of the round holds the others"
    | l :: _ ->
        check_exits t l;
        check_reentry t l;
        let line, _ = position t l.start in
        note (Printf.sprintf "the round as one cycle branching waypoint at the loop at line %d, no stem" line);
        Some [ waypoint ~input_file ~action:Witness.Cycle t l.start true ]
  with No why ->
    note ("no stemless cycle: " ^ why);
    None

(* [stem]: branching waypoints for the stem's evaluations of the while loops
   of main whose every stem visit has a state line (the lines give one per
   visit), each with the position of its line in [lines]: at a visit, the
   condition is true when the next line of main (the next stem visit, or
   the round's first line) stands at the loop itself or in its body, false
   otherwise; the loop must be left only by its condition and not be
   entered again by a goto (as for [stemless]).  After each false one, the
   [if] statement that follows the loop's body directly, when its condition
   reads only values the exit visit gives, gets its outcome too (it is
   evaluated after each exit and only then: nothing but its loop precedes
   it).  Returns the waypoints and the input offsets of the loops they
   replace the assumption waypoints of. *)
let stem (record : Record.t) ~input_file ~input_lines note lines =
  let t = text_of input_lines in
  let indexed = List.mapi (fun i l -> (i, l)) lines in
  let states = List.filter (function _, Line { kind = State; _ } -> true | _ -> false) indexed in
  let round_first =
    List.find_map
      (function _, (Line { kind = Cycle; _ } as l) -> line_offset record t l | _ -> None)
      indexed
  in
  let placed =
    List.map (fun (i, l) -> (i, l, try line_offset record t l with No _ -> None)) states
  in
  (* the offset and function of the line of main after position [k] *)
  let next_after k =
    match
      List.find_opt (fun (i, _, p) -> i > k && match p with Some (_, "main") -> true | _ -> false) placed
    with
    | Some (_, _, Some (o, _)) -> Some o
    | _ -> ( match round_first with Some (o, "main") -> Some o | _ -> None)
  in
  let loop_offsets =
    List.sort_uniq compare (List.filter_map (function _, _, Some (o, "main") -> Some o | _ -> None) placed)
  in
  let handled = ref [] in
  let per_loop =
    List.filter_map
      (fun o ->
        try
          let l = while_at t o in
          check_exits t l;
          check_reentry t l;
          let visits = List.filter (fun (_, _, p) -> p = Some (o, "main")) placed in
          let after =
            let j = skip_ws t (l.body_close + 1) in
            if keyword_at t j "if" && pure_condition l.cond then
              let p = skip_ws t (j + 2) in
              if p < String.length t.s && t.s.[p] = '(' then Some (j, String.sub t.s (p + 1) (matching t p - p - 1))
              else None
            else None
          in
          let after_ok = ref (after <> None) in
          let wps =
            List.concat_map
              (fun (i, l', _) ->
                let taken =
                  match next_after i with
                  | Some n -> inside l n
                  | None -> no "no line after the visit at position %d" i
                in
                let w = (i, waypoint ~input_file ~action:Witness.Follow t o taken) in
                if taken then [ w ]
                else
                  match (after, l') with
                  | Some (j, c), Line { func; vars; expr; _ } when !after_ok -> (
                      match eval_condition (env_of record func vars expr) c with
                      | v -> [ w; (i, waypoint ~input_file ~action:Witness.Follow t j v) ]
                      | exception No why ->
                          note ("no waypoint at the if after a loop: " ^ why);
                          after_ok := false;
                          [ w ])
                  | _ -> [ w ])
              visits
          in
          (* the if's waypoints only when every exit's outcome is known *)
          let wps =
            if !after_ok then wps
            else
              List.filter
                (fun (_, (w : Witness.waypoint)) ->
                  let line, col = position t o in
                  w.wp_location.line = line && w.wp_location.column = Some col)
                wps
          in
          handled := o :: !handled;
          Some wps
        with No why ->
          let line, _ = position t o in
          note (Printf.sprintf "no branching waypoints at the loop at line %d: %s" line why);
          None)
      loop_offsets
  in
  (List.concat per_loop, List.map (fun o -> position t o) !handled)
