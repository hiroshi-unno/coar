(* The loop invariants, loop transition invariants and path states of a
   result, from the lines CoAR prints after its verdict on the direct LLVM
   route (the LLVM frontend's [witness] setting), turned into entries of a
   witness of the input file.

   A line is about one loop head of the program CoAR read (Ptr2ArrFC's
   output):

     (invariant (loc LINE COLUMN) (function "F") (vars (X signed|unsigned WIDTH [global]) ...) EXPR)
     (transition (loc LINE COLUMN) (function "F") (vars ...) EXPR)
     (state (loc LINE COLUMN) (function "F") (vars ...) EXPR)
     (cycle (loc LINE COLUMN) (function "F") (vars ...) EXPR)
     (end (function "F") [(caller "G")])
     (round-loop (loc LINE COLUMN) (function "F"))
     (skipped [(loc LINE COLUMN)] (function "F") "REASON")
     (thread-create (thread K) (child J) (loc LINE COLUMN))
     (thread-step (thread K) (loc LINE COLUMN) (before (LINE COLUMN) ...))
     (thread-error (thread K) [(loc LINE COLUMN)])
     (thread-at (thread K) (loc LINE COLUMN))
     (thread (index K) (errors (LINE COLUMN) ...) [(created-by C (loc LINE COLUMN))])
     (thread-invariant (thread K) (loc LINE COLUMN) (before (LINE COLUMN) ...) (vars ...) EXPR)
     (thread-invariant (thread K) (loc LINE COLUMN) (before (LINE COLUMN) ...) (skipped "REASON"))

   LINE and COLUMN are the first character of the loop statement in the
   output file; EXPR is an S-expression over the output's variables X, in
   linear integer arithmetic (numerals, + - *, = distinct <= < >= >, and or
   not, true false).  An invariant is true of every state reachable there.
   A transition (termination, TRUE) is over X and (prev X), X's value at an
   earlier visit, and is a transitive, well-founded relation containing every
   pair of visits; it becomes a loop transition invariant, (prev X) becoming
   \at(X, AnyPrev).  The state lines (FALSE) are the visits of loop heads
   along one violating execution, in its order, each the values of some
   variables there; the first visit of each loop becomes an assumption
   waypoint before the target.  The end line names the function the path
   ends in, where the violation is reached from, and the nearest other
   function on the chain of calls that led there when the path says.  The cycle lines (FALSE of
   termination) follow a non-terminating execution's stem of state lines:
   the visits of loop heads in one round of the part it repeats forever,
   in order, each its values there or true; each becomes a cycle segment.
   Every stem visit of a loop head has its state line (true when no value
   can be written), and the round-loop lines name the loops the round
   visits; Branching uses both.
   The thread lines (FALSE of a program that creates threads) follow one
   violating interleaving: K creates thread J by its pthread_create call at
   the location; K has reached the instruction at the location, having run
   just before one of those at the before locations; K reaches the
   violation, at the call of reach_error at the location when given.  Their
   locations are debug locations of instructions, anywhere inside a
   statement (Threads makes the waypoints).  A program that creates threads
   also gets one (thread ...) line per thread whatever the result: the
   locations of the calls of reach_error it can make, and the thread C that
   creates it by the pthread_create call at the location.  The
   thread-invariant lines (TRUE of a program that creates threads) say, per
   instruction of a thread that accesses shared memory, what holds of the
   globals [vars] whenever that thread stands just before it, globals no
   other thread writes unordered with that point (Threads makes the
   invariants).

   Each top-level conjunct of EXPR is written as C or dropped; dropping one
   only weakens the invariant.  A conjunct is dropped when one of its
   variables is not a name of the input (by the record's names: role
   program, and the original name), and when one of its subterms may not fit
   a [long long]: every variable is converted to [long long] and every
   numeral written as one, and the range of each subterm is computed from the
   variables' types, so the C expression has no overflow and means what EXPR
   means over the integers.

   The output's loop heads are mapped to the input with the source map's
   loop-head statements.  Several output loops can come from one input loop;
   the input loop then gets the disjunction of their invariants, and none at
   all unless every one of them has an invariant line, since a loop the
   result says nothing about may reach any state there. *)

type sexp = Atom of string | Quoted of string | List of sexp list

exception Parse of string

let parse s =
  let n = String.length s in
  let rec skip_ws i = if i < n && (s.[i] = ' ' || s.[i] = '\t' || s.[i] = '\r') then skip_ws (i + 1) else i in
  let rec item i =
    let i = skip_ws i in
    if i >= n then raise (Parse "unexpected end")
    else
      match s.[i] with
      | '(' ->
          let rec items i acc =
            let i = skip_ws i in
            if i < n && s.[i] = ')' then (List (List.rev acc), i + 1)
            else
              let x, i = item i in
              items i (x :: acc)
          in
          items (i + 1) []
      | ')' -> raise (Parse "unexpected )")
      | '"' ->
          let b = Buffer.create 16 in
          let rec str i =
            if i >= n then raise (Parse "unterminated string")
            else if s.[i] = '\\' && i + 1 < n then (
              Buffer.add_char b s.[i + 1];
              str (i + 2))
            else if s.[i] = '"' then (Quoted (Buffer.contents b), i + 1)
            else (
              Buffer.add_char b s.[i];
              str (i + 1))
          in
          str (i + 1)
      | _ ->
          let rec atom j = if j < n && not (List.mem s.[j] [ ' '; '\t'; '\r'; '('; ')'; '"' ]) then atom (j + 1) else j in
          let j = atom i in
          (Atom (String.sub s i (j - i)), j)
  in
  let x, i = item 0 in
  if skip_ws i <> n then raise (Parse "trailing text");
  x

type cvar = { cname : string; signed : bool; width : int; global : bool }

type kind = Invariant | Transition | State | Cycle

(* Where a line is about: a loop head, at the first character of its loop
   statement; or another point of the output, just before the statement
   that holds [start] (the first located instruction of the point's block)
   unless one of [before] (the last located instruction of each way into the
   block) lies in that same statement, which then began before the point;
   [entry] for a function's entry. *)
type place =
  | Loop of (int * int)
  | Stmt of { start : (int * int) option; before : (int * int) list; entry : bool }

type line =
  | Line of { kind : kind; place : place; func : string; vars : cvar list; expr : sexp }
  | End of { func : string; caller : string option }
  | Round_loop of { loc : int * int; func : string }
  | Skipped of { loc : (int * int) option; func : string; reason : string }
  | Thread_create of { thread : int; child : int; loc : int * int }
  | Thread_step of { thread : int; loc : int * int; before : (int * int) list }
  | Thread_error of { thread : int; loc : (int * int) option }
  | Thread_at of { thread : int; loc : int * int }
  | Thread_decl of { thread : int; errors : (int * int) list; created : (int * (int * int)) option }
  | Thread_invariant of {
      thread : int;
      loc : int * int;
      before : (int * int) list;
      inv : (cvar list * sexp, string) result;
    }

let int_of a = match int_of_string_opt a with Some n -> n | None -> raise (Parse ("not a number: " ^ a))

let loc_of = function
  | List [ Atom "loc"; Atom l; Atom c ] -> (int_of l, int_of c)
  | _ -> raise (Parse "expected (loc LINE COLUMN)")

let func_of = function List [ Atom "function"; Quoted f ] -> f | _ -> raise (Parse "expected (function \"F\")")

let var_of = function
  | List (Atom cname :: Atom sign :: Atom width :: rest) ->
      let signed =
        match sign with "signed" -> true | "unsigned" -> false | _ -> raise (Parse ("not a signedness: " ^ sign))
      in
      let global = match rest with [] -> false | [ Atom "global" ] -> true | _ -> raise (Parse "bad variable") in
      { cname; signed; width = int_of width; global }
  | _ -> raise (Parse "expected (NAME signed|unsigned WIDTH [global])")

let kind_of = function
  | "invariant" -> Some Invariant
  | "transition" -> Some Transition
  | "state" -> Some State
  | "cycle" -> Some Cycle
  | _ -> None

let thread_of = function List [ Atom "thread"; Atom k ] -> int_of k | _ -> raise (Parse "expected (thread K)")

let pair_of = function List [ Atom l; Atom c ] -> (int_of l, int_of c) | _ -> raise (Parse "expected (LINE COLUMN)")

let at_of = function
  | List [ Atom "at"; Atom l; Atom c; List (Atom "before" :: before) ] -> ((int_of l, int_of c), List.map pair_of before)
  | _ -> raise (Parse "expected (at LINE COLUMN (before (LINE COLUMN) ...))")

let line_of_sexp = function
  | List [ Atom k; loc; func; List (Atom "vars" :: vars); expr ] when kind_of k <> None ->
      let place =
        match loc with
        | List (Atom "at" :: _) ->
            let start, before = at_of loc in
            Stmt { start = Some start; before; entry = false }
        | List [ Atom "entry" ] -> Stmt { start = None; before = []; entry = true }
        | _ -> Loop (loc_of loc)
      in
      Line { kind = Option.get (kind_of k); place; func = func_of func; vars = List.map var_of vars; expr }
  | List [ Atom k; loc; List [ Atom "entry" ]; func; List (Atom "vars" :: vars); expr ] when kind_of k <> None ->
      let start, before = at_of loc in
      Line
        {
          kind = Option.get (kind_of k);
          place = Stmt { start = Some start; before; entry = true };
          func = func_of func;
          vars = List.map var_of vars;
          expr;
        }
  | List [ Atom "end"; func ] -> End { func = func_of func; caller = None }
  | List [ Atom "end"; func; List [ Atom "caller"; Quoted c ] ] ->
      End { func = func_of func; caller = Some c }
  | List [ Atom "round-loop"; loc; func ] ->
      Round_loop { loc = loc_of loc; func = func_of func }
  | List
      [ Atom "skipped"; (List (Atom "loc" :: _) as loc); func; Quoted reason ]
    ->
      Skipped { loc = Some (loc_of loc); func = func_of func; reason }
  | List [ Atom "skipped"; List (Atom ("at" | "entry") :: _); func; Quoted reason ]
  | List [ Atom "skipped"; List (Atom "at" :: _); List [ Atom "entry" ]; func; Quoted reason ] ->
      Skipped { loc = None; func = func_of func; reason }
  | List [ Atom "skipped"; func; Quoted reason ] -> Skipped { loc = None; func = func_of func; reason }
  | List [ Atom "thread-create"; thread; List [ Atom "child"; Atom j ]; loc ] ->
      Thread_create { thread = thread_of thread; child = int_of j; loc = loc_of loc }
  | List [ Atom "thread-step"; thread; loc; List (Atom "before" :: before) ] ->
      Thread_step
        {
          thread = thread_of thread;
          loc = loc_of loc;
          before = List.map pair_of before;
        }
  | List [ Atom "thread-at"; thread; loc ] ->
      Thread_at { thread = thread_of thread; loc = loc_of loc }
  | List [ Atom "thread-error"; thread ] ->
      Thread_error { thread = thread_of thread; loc = None }
  | List [ Atom "thread-error"; thread; loc ] ->
      Thread_error { thread = thread_of thread; loc = Some (loc_of loc) }
  | List
      [
        Atom "thread-invariant";
        thread;
        loc;
        List (Atom "before" :: before);
        List [ Atom "skipped"; Quoted reason ];
      ] ->
      Thread_invariant
        { thread = thread_of thread; loc = loc_of loc; before = List.map pair_of before; inv = Error reason }
  | List
      [
        Atom "thread-invariant";
        thread;
        loc;
        List (Atom "before" :: before);
        List (Atom "vars" :: vars);
        expr;
      ] ->
      Thread_invariant
        { thread = thread_of thread; loc = loc_of loc; before = List.map pair_of before; inv = Ok (List.map var_of vars, expr) }
  | List (Atom "thread" :: List [ Atom "index"; Atom k ] :: List (Atom "errors" :: errors) :: created) ->
      let created =
        match created with
        | [] -> None
        | [ List [ Atom "created-by"; Atom c; loc ] ] -> Some (int_of c, loc_of loc)
        | _ -> raise (Parse "expected (created-by C (loc LINE COLUMN))")
      in
      Thread_decl { thread = int_of k; errors = List.map pair_of errors; created }
  | _ ->
      raise
        (Parse
           "none of (invariant ...), (transition ...), (state ...), (cycle \
            ...), (end ...), (skipped ...), (thread-create ...), (thread-step \
            ...), (thread-error ...), (thread-at ...), (thread ...), \
            (thread-invariant ...)")

(* The lines of [path], skipping blank ones; an error names the first line
   that is not one of the forms. *)
let read path =
  match In_channel.with_open_text path In_channel.input_all with
  | exception Sys_error e -> Error e
  | text -> (
      let lines = String.split_on_char '\n' text |> List.filter (fun l -> String.trim l <> "") in
      try Ok (List.mapi (fun i l -> try line_of_sexp (parse l) with Parse m -> raise (Parse (Printf.sprintf "line %d: %s" (i + 1) m))) lines)
      with Parse m -> Error (path ^ ": " ^ m))

(* -- To C ------------------------------------------------------------------ *)

exception Drop of string

let drop fmt = Printf.ksprintf (fun s -> raise (Drop s)) fmt
let ll_min = Z.neg (Z.shift_left Z.one 63)
let ll_max = Z.pred (Z.shift_left Z.one 63)

let fits (lo, hi) = Z.geq lo ll_min && Z.leq hi ll_max

let int_range width signed =
  if signed then (Z.neg (Z.shift_left Z.one (width - 1)), Z.pred (Z.shift_left Z.one (width - 1)))
  else (Z.zero, Z.pred (Z.shift_left Z.one width))

(* A variable of the output as the input names it, with the range of its
   values: the record's type for that name, else the line's. *)
let resolve (record : Record.t) func (v : cvar) =
  let candidates =
    List.filter
      (fun (n : Record.name) ->
        n.name = v.cname
        && if v.global then n.kind = "global" else (n.kind = "formal" || n.kind = "local") && n.name_func = Some func)
      record.names
  in
  match candidates with
  | [ { name_role = "program"; original = Some original; int_type; _ } ] ->
      let range =
        match int_type with
        | Some Bool_type -> (Z.zero, Z.one)
        | Some (Int_type { width; signed }) -> int_range width signed
        | None -> int_range v.width v.signed
      in
      (original, range)
  | [ n ] -> drop "%s is not a variable of the input (role %s)" v.cname n.name_role
  | [] -> drop "%s is not in the record's names" v.cname
  | _ -> drop "%s names several variables in %s" v.cname func

(* The variables a line's expression may name, each with its C name and
   range, and whether it may name their earlier values (a transition). *)
type env = { vars : (string * (string * (Z.t * Z.t))) list; prev : bool }

let rec term env = function
  | Atom a when String.length a > 0 && a.[0] >= '0' && a.[0] <= '9' ->
      let z = Z.of_string a in
      if not (fits (z, z)) then drop "the constant %s does not fit a long long" a;
      (Z.to_string z ^ "LL", (z, z))
  | Atom a -> (
      match List.assoc_opt a env.vars with
      | Some (c, range) -> ("(long long)" ^ c, range)
      | None -> drop "%s is not among the line's variables" a)
  | List [ Atom "prev"; Atom a ] -> (
      match (env.prev, List.assoc_opt a env.vars) with
      | false, _ -> drop "an earlier value outside a transition"
      | true, Some (c, range) -> ("(long long)\\at(" ^ c ^ ", AnyPrev)", range)
      | true, None -> drop "%s is not among the line's variables" a)
  | List [ Atom "-"; a ] ->
      let c, (lo, hi) = term env a in
      ("(-" ^ c ^ ")", (Z.neg hi, Z.neg lo))
  | List [ Atom (("+" | "-" | "*") as op); a; b ] ->
      let ca, (alo, ahi) = term env a in
      let cb, (blo, bhi) = term env b in
      let range =
        match op with
        | "+" -> (Z.add alo blo, Z.add ahi bhi)
        | "-" -> (Z.sub alo bhi, Z.sub ahi blo)
        | _ ->
            let ps = [ Z.mul alo blo; Z.mul alo bhi; Z.mul ahi blo; Z.mul ahi bhi ] in
            (List.fold_left Z.min (List.hd ps) ps, List.fold_left Z.max (List.hd ps) ps)
      in
      if not (fits range) then drop "a subterm may not fit a long long";
      ("(" ^ ca ^ " " ^ op ^ " " ^ cb ^ ")", range)
  | List [ Atom (("mod" | "rem") as op); a; (Atom c as m) ]
    when String.length c > 0 && c.[0] >= '1' && c.[0] <= '9' ->
      (* a remainder by a positive constant.  C's [%] takes the sign of its
         left operand, so the Euclidean one, in [0, c), is written
         ((a % c + c) % c); every intermediate value lies within (-c, 2c) *)
      let ca, _ = term env a in
      let cm, (z, _) = term env m in
      let top = Z.pred z in
      if not (fits (Z.neg top, Z.add top z)) then
        drop "a subterm may not fit a long long";
      if op = "rem" then ("(" ^ ca ^ " % " ^ cm ^ ")", (Z.neg top, top))
      else ("((" ^ ca ^ " % " ^ cm ^ " + " ^ cm ^ ") % " ^ cm ^ ")", (Z.zero, top))
  | _ -> drop "a term outside linear integer arithmetic"

let rec formula env = function
  | Atom "true" -> "1"
  | Atom "false" -> "0"
  | List (Atom (("and" | "or") as op) :: (_ :: _ as es)) ->
      "(" ^ String.concat (if op = "and" then " && " else " || ") (List.map (formula env) es) ^ ")"
  | List [ Atom "not"; e ] -> "!" ^ formula env e
  | List [ Atom op; a; b ] ->
      let cop =
        match op with
        | "=" -> "=="
        | "distinct" -> "!="
        | "<=" | "<" | ">=" | ">" -> op
        | _ -> drop "an operator %s" op
      in
      "(" ^ fst (term env a) ^ " " ^ cop ^ " " ^ fst (term env b) ^ ")"
  | _ -> drop "a formula outside the connectives and comparisons"

let conjuncts = function List (Atom "and" :: es) -> es | e -> [ e ]

(* The longest C expression written for one line.  An invariant that
   enumerates a loop's values (one disjunct per state) can run to hundreds of
   kilobytes; the validators then time out or fail on it where they confirm
   the same witness without it, so such a conjunct is dropped, which only
   weakens the invariant. *)
let max_c_length = 65536

(* The C expression of one line, or [None] when every conjunct is dropped or
   what remains is longer than [max_c_length]; the reasons go to [note]. *)
let c_of_line record note = function
  | Skipped _ | End _ | Round_loop _ | Thread_create _ | Thread_step _
  | Thread_error _ | Thread_at _ | Thread_decl _ | Thread_invariant _ ->
      None
  | Line { kind; func; vars; expr; _ } ->
      let vars =
        List.filter_map
          (fun v ->
            match resolve record func v with
            | r -> Some (v.cname, r)
            | exception Drop why ->
                note why;
                None)
          vars
      in
      let env = { vars; prev = kind = Transition } in
      let kept =
        List.filter_map
          (fun c ->
            match formula env c with
            | s -> Some s
            | exception Drop why ->
                note why;
                None)
          (conjuncts expr)
      in
      let kept =
        List.filter
          (fun s ->
            String.length s <= max_c_length
            || (note
                  (Printf.sprintf "a conjunct of %d characters, above %d"
                     (String.length s) max_c_length);
                false))
          kept
      in
      let c = String.concat " && " kept in
      if kept = [] then None
      else if String.length c > max_c_length then begin
        note
          (Printf.sprintf "an invariant of %d characters, above %d"
             (String.length c) max_c_length);
        None
      end
      else Some c

let loop_heads (record : Record.t) =
  List.filter_map
    (fun (s : Record.statement) ->
      match (s.role, s.input) with
      | Record.Loop_head, Some pos -> Some ((s.output_line, s.output_column), pos)
      | _ -> None)
    record.source_map

(* The invariants of [kind] of the input, from [lines]: one per input loop
   every output copy of which has a line of that kind.  Several copies'
   invariants are joined by disjunction, a sound invariant of the input loop;
   transitions only when there is one copy, since a disjunction of transitive
   relations need not be transitive. *)
let to_witness ?(kind = Invariant) (record : Record.t) ~input_file note lines =
  let loop_heads = loop_heads record in
  let lines =
    List.filter
      (function
        | Line l -> l.kind = kind
        | Skipped _ -> true
        | End _ | Round_loop _ | Thread_create _ | Thread_step _ | Thread_error _
        | Thread_at _ | Thread_decl _ | Thread_invariant _ ->
            false)
      lines
  in
  let at loc =
    List.filter (function Line l -> l.place = Loop loc | Skipped { loc = Some l; _ } -> l = loc | _ -> false) lines
  in
  let inputs = List.sort_uniq compare (List.map snd loop_heads) in
  List.filter_map
    (fun (pos : Record.input_position) ->
      let outputs = List.filter_map (fun (out, p) -> if p = pos then Some out else None) loop_heads in
      let parts =
        List.map
          (fun out ->
            match at out with
            | [ l ] -> c_of_line record note l
            | [] -> None
            | _ :: _ :: _ ->
                note (Printf.sprintf "several lines for the output loop at %d:%d" (fst out) (snd out));
                None)
          outputs
      in
      if List.exists Option.is_none parts then None
      else
        match (kind, List.map Option.get parts) with
        | Transition, _ :: _ :: _ ->
            note (Printf.sprintf "several output loops for the input loop at line %d: no transition" pos.line);
            None
        | _, parts ->
            let value =
              match parts with [ c ] -> c | cs -> String.concat " || " (List.map (fun c -> "(" ^ c ^ ")") cs)
            in
            Some
              {
                Witness.inv_type = (if kind = Transition then Loop_transition_invariant else Loop_invariant);
                inv_location = { file_name = input_file; line = pos.line; column = pos.column; function_ = pos.func };
                inv_value = value;
                inv_format = (if kind = Transition then Ext_c_expression else C_expression);
              })
    inputs

(* The input statement a point other than a loop head stands before, when
   it stands before one: the statement of the output that holds the point's
   start (the one of its function starting last at or before it), when
   - no way into the point's block ends inside that same statement (the
     statement began before the block, and the point is in its middle);
   - it comes from a statement of the input, and is the first output
     statement that comes from it (a later one is in the middle of the
     input statement, or one the transformation made for it, such as the
     shared return of a function);
   - it is no loop statement (the state before a loop statement is not its
     loop head's).
   A point whose start has column 0 stands before no statement.
   A function's entry whose start lies in no statement of its function (on
   the line of its parameters) stands before the function's first output
   statement that comes from the input, when the statements before that one
   were all made by the transformation: those touch none of the input's
   variables, except in [main], whose generated head can initialise the
   input's globals, so [main]'s entry stands before no statement that way. *)
let statement_of (record : Record.t) func place =
  let in_func (s : Record.statement) =
    match (s.output_func, s.input) with
    | Some f, _ -> f = func
    | None, Some p -> p.func = Some func
    | None, None -> false
  in
  let stmts = List.filter in_func record.source_map in
  let holding loc =
    List.fold_left
      (fun acc (s : Record.statement) -> if compare (s.output_line, s.output_column) loc <= 0 then Some s else acc)
      None stmts
  in
  let first_of_input (s : Record.statement) =
    match s.input with
    | None -> None
    | Some pos -> (
        let same = List.filter (fun (t : Record.statement) -> t.input = Some pos) record.source_map in
        match same with first :: _ when first == s -> Some pos | _ -> None)
  in
  let usable (s : Record.statement) = if s.role = Record.Loop_head then None else first_of_input s in
  match place with
  | Loop _ -> None
  | Stmt { start = Some (_, 0); _ } ->
      (* column 0 is no position of a statement: the compiler gives it to an
         instruction whose location it merged from several (the join after an
         if statement), and the statement starting last before it on that
         line's left edge is one of an earlier line, where the point's
         invariant need not hold *)
      None
  | Stmt { start; before; entry } -> (
      let at_start = Option.bind start holding in
      match at_start with
      | Some s ->
          (* A predecessor inside [s] would enter the point in the middle of
             [s], where no evaluation of a waypoint before [s] happens; it is
             refused, except when the point begins exactly at [s]'s start and
             the predecessor is the instruction located there: [s] jumps to
             its own beginning (a goto loop, [L: goto L;]), and every entry of
             the point then begins [s] again, so a waypoint before [s] is
             evaluated at each one.  Within one statement without a jump,
             control flow is acyclic, so only such a jump reaches [s]'s first
             instruction from inside [s]. *)
          let s_start = (s.output_line, s.output_column) in
          let reenters b = start = Some s_start && b = s_start in
          if
            List.exists
              (fun b -> match holding b with Some t -> t == s && not (reenters b) | None -> false)
              before
          then None
          else usable s
      | None when entry && func <> "main" -> (
          let rec first = function
            | [] -> None
            | (s : Record.statement) :: rest -> if s.input = None then first rest else Some s
          in
          match first stmts with Some s -> usable s | None -> None)
      | None -> None)

(* The location invariants of the input, from the invariant lines of points
   other than loop heads: one per input statement such a point stands before
   (statement_of), the disjunction of the lines of every point that stands
   before it; none at a position [refusal] gives a reason against, which it
   passes to [note]. *)
let location_invariants (record : Record.t) ~input_file ~refusal note lines =
  let placed =
    List.filter_map
      (function
        | Line { kind = Invariant; place = Stmt _ as place; func; _ } as l -> (
            match statement_of record func place with
            | Some pos -> (
                match refusal pos with
                | None -> Some (pos, l)
                | Some why ->
                    note
                      (Printf.sprintf "no location invariant at line %d: %s"
                         pos.line why);
                    None)
            | None -> None)
        | _ -> None)
      lines
  in
  let inputs = List.sort_uniq compare (List.map fst placed) in
  List.filter_map
    (fun (pos : Record.input_position) ->
      let parts = List.filter_map (fun (p, l) -> if p = pos then Some (c_of_line record note l) else None) placed in
      if parts = [] || List.exists Option.is_none parts then None
      else
        let value =
          match List.map Option.get parts with
          | [ c ] -> c
          | cs -> String.concat " || " (List.map (fun c -> "(" ^ c ^ ")") cs)
        in
        if value = "1" then None
        else
          Some
            {
              Witness.inv_type = Location_invariant;
              inv_location = { file_name = input_file; line = pos.line; column = pos.column; function_ = pos.func };
              inv_value = value;
              inv_format = C_expression;
            })
    inputs

(* The assumption waypoints of a FALSE result's path, from the state lines
   in their order: the first visit of each input loop, constraining the
   values the line gives there.  A waypoint at a loop statement is passed
   when the statement is reached, before the loop is entered, not at every
   iteration: CPAchecker 4.2.2 confirms a path with one assumption at a loop
   and does not confirm the same path with one per iteration.  So later
   visits are left out, as is a visit whose values cannot all be written: a
   waypoint fewer is still a sequence the execution follows.  Before a for
   loop with an initialiser ([initialised_for]) the state is not the first
   visit's, which comes after the initialiser, so such a loop gets none. *)
let rec path_waypoints (record : Record.t) ~input_file ~initialised_for note lines =
  List.map snd (path_waypoints_indexed record ~input_file ~initialised_for note lines)

(* The same, each with the position of its line in [lines]. *)
and path_waypoints_indexed (record : Record.t) ~input_file ~initialised_for note lines =
  let loop_heads = loop_heads record in
  let seen = ref [] in
  List.filter_map Fun.id
  @@ List.mapi
    (fun index line ->
      Option.map (fun w -> (index, w))
      @@
      match line with
      | Line ({ kind = State; place = Loop loc; _ } as l) -> (
          match List.assoc_opt loc loop_heads with
          | None ->
              note (Printf.sprintf "a state at %d:%d, which is no loop head of the input" (fst loc) (snd loc));
              None
          | Some pos when List.mem pos !seen -> None
          | Some (pos : Record.input_position) when initialised_for pos ->
              seen := pos :: !seen;
              note (Printf.sprintf "no assumption at the for loop at line %d: its initialiser runs first" pos.line);
              None
          | Some pos when l.expr = Atom "true" ->
              (* a visit without values: the first visit still, so a later
                 visit's values are not taken for the first one's *)
              seen := pos :: !seen;
              None
          | Some (pos : Record.input_position) -> (
              seen := pos :: !seen;
              match c_of_line record note (Line l) with
              | None -> None
              | Some value ->
                  Some
                    {
                      Witness.wp_type = Assumption;
                      action = Follow;
                      wp_location =
                        { file_name = input_file; line = pos.line; column = pos.column; function_ = pos.func };
                      constraint_ = Some { value; format = Some C_expression };
                      thread_id = None;
                    }))
      | _ -> None)
    lines

(* The cycle segments of a FALSE result of termination, one waypoint each,
   from the cycle lines in their order: an assumption with action cycle at
   the input's loop statement, constrained to the line's values, which is
   evaluated once per visit of the loop head.  A non-terminating execution
   matches when it can be cut into infinitely many parts, the k-th ending
   at the first evaluation of the k-th segment's location (cyclically) with
   its constraint true there; the lines give that for the execution they
   come from.  When a line's loop is not one of the input's, or its values
   cannot all be written, or its loop is a for loop with an initialiser
   (the statement's location is the initialiser's), the round is written as
   one segment at the first line's loop that maps, constrained to 1: the
   round passes that loop every time, which is all such a segment asks.
   [] when no line's loop maps, which is no witness. *)
let cycle_waypoints (record : Record.t) ~input_file ~initialised_for note lines =
  let loop_heads = loop_heads record in
  let cycles =
    List.filter_map
      (function
        | Line ({ kind = Cycle; place = Stmt _ as place; func; _ } as l) -> (
            (* a round through no loop statement, constrained to true: before
               the statement its point stands before *)
            match statement_of record func place with
            | None ->
                note (Printf.sprintf "a cycle in %s at a point that stands before no input statement" func);
                Some None
            | Some pos -> Some (Some (pos, match l.expr with Atom "true" -> Some "1" | _ -> None)))
        | Line ({ kind = Cycle; place = Loop loc; _ } as l) -> (
            match List.assoc_opt loc loop_heads with
            | None -> (
                (* a loop of the output that is no loop head of the input (a do
                   loop): the input statement the output loop comes from, whose
                   location every iteration passes, constrained to true *)
                match
                  List.find_opt
                    (fun (s : Record.statement) -> (s.output_line, s.output_column) = loc && s.input <> None)
                    record.source_map
                with
                | Some { input = Some pos; _ } ->
                    note (Printf.sprintf "a cycle at %d:%d, a loop of the input's statement at line %d" (fst loc) (snd loc) pos.line);
                    Some (Some (pos, Some "1"))
                | _ ->
                    note (Printf.sprintf "a cycle at %d:%d, which is no loop head of the input" (fst loc) (snd loc));
                    Some None)
            | Some pos ->
                let value =
                  match l.expr with
                  | Atom "true" -> Some "1"
                  | _ -> if initialised_for pos then None else c_of_line record note (Line l)
                in
                Some (Some (pos, value)))
        | _ -> None)
      lines
  in
  let waypoint (pos : Record.input_position) value =
    {
      Witness.wp_type = Assumption;
      action = Cycle;
      wp_location = { file_name = input_file; line = pos.line; column = pos.column; function_ = pos.func };
      constraint_ = Some { value; format = Some C_expression };
      thread_id = None;
    }
  in
  if cycles <> [] && List.for_all (function Some (_, Some _) -> true | _ -> false) cycles then
    (* consecutive segments at one location constrained to 1 say no more
       than one of them *)
    let rec squeeze = function
      | Some (p, Some "1") :: (Some (q, Some "1") :: _ as rest) when p = q -> squeeze rest
      | x :: rest -> x :: squeeze rest
      | [] -> []
    in
    List.filter_map (function Some (pos, Some value) -> Some (waypoint pos value) | _ -> None) (squeeze cycles)
  else
    match List.find_map (function Some (pos, _) -> Some pos | None -> None) cycles with
    | Some pos ->
        note (Printf.sprintf "the round as one cycle at line %d, constrained to 1" pos.line);
        [ waypoint pos "1" ]
    | None -> []

(* The input loop of the path's last state line, when it maps to one: the
   last loop head the execution passed before the error, which it reaches
   without passing another loop head.  [None] when the last state line's
   loop is no loop of the input. *)
let last_state_position (record : Record.t) lines =
  let loop_heads = loop_heads record in
  List.fold_left
    (fun acc -> function
      | Line { kind = State; place = Loop loc; _ } -> List.assoc_opt loc loop_heads
      | _ -> acc)
    None lines

(* The function the path ends in, from the last end line. *)
let end_function lines =
  List.fold_left
    (fun acc -> function End { func; _ } -> Some func | _ -> acc)
    None lines

(* The caller the last end line names, if any. *)
let end_caller lines =
  List.fold_left
    (fun acc -> function End { caller; _ } -> caller | _ -> acc)
    None lines
