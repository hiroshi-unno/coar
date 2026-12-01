open Core
open Ast.LogicOld

(* Failures local to the cvc5 adapter are declined.  Exceptions that terminate
   the enclosing computation, including resource exhaustion and wrappers
   carrying one, must reach its owner. *)
let recoverable_failure e = not (Common.Timer.is_async e)

(* A validity proof asked of cvc5 as a separate process, for a caller that
   reads only a proof.

   [valid_within ~ms ~id fenv phi] prints the negation of [phi] as SMT-LIB2 in
   Z3's own printing of the assertions ([Z3interface.elimination_query_text]:
   declarations, datatypes and the reached definitions, nothing asked of Z3),
   gives it to cvc5 ([./cvc5] or [cvc5] on PATH) with its own budget
   [--tlimit=ms], and kills the process by the wall clock one second after that
   budget (SIGTERM) and one second later still (SIGKILL), so the call returns
   whatever cvc5 does.  This helper uses the explicit [ms] only; it does not
   read [SolveDeadline].  A caller that honours a cooperative deadline must
   check expiry and cap its budget before asking.  Default options otherwise,
   beside [--arrays-exp] for a text with a constant array ([options_for])
   and, with [unindex_recursive], [--enum-inst] for a text that defines a
   recursive function ([recursive_options]):
   a form of the zero-unknown
   verdict that Z3 left undecided at 30 s was proved by cvc5 so in 3.5-15 s,
   while [--enum-inst] is the checker's choice for its own constraints.

   Contract: [true] only when cvc5 printed [unsat] first, i.e. no model of its
   theory satisfies the negation, which makes [phi] valid in every model -- a
   read out of range, a division by zero or a selector off its constructor is
   part of the model there, as it is in this tree's reading.  [false] for
   everything else: [sat] (a countermodel from another solver is not checked
   against this tree's reading, so it is never a refutation), [unknown], a
   timeout, a kill, a parse error, a crash, or a text that cannot be printed.
   That rests on the printed text being the same question in cvc5's reading.
   Three adjustments are made and one refusal:
   - Z3 prints an in-range sequence read as [seq.nth_i], which cvc5 does not
     know; it is printed as [seq.nth].  Both are a function of the sequence and
     the index fixed by the sequence in range and left open out of range, so
     the question is the same;
   - a text holding [seq.nth_u] (Z3's read out of range, open even where the
     index is in range) is not asked, since [seq.nth] would fix it there;
   - Z3 prints the conversions between integers and bit-vectors by their
     SMT-LIB 2.7 names [(_ int_to_bv n)] and [ubv_to_int]; they are printed
     as [(_ int2bv n)] and [bv2nat], which denote the same functions (the
     residue modulo [2^n], the unsigned value), so the question is the same.
     cvc5 reads the SMT-LIB 2.7 names (and [sbv_to_int]) from 1.3.0 on and
     still reads the older ones, which it has deprecated; releases before
     1.3.0 know only the older ones, and there [sbv_to_int] is left to fail;
   - a symbol cvc5 does not know is a parse error, which reads as [false]. *)

let file_count = Atomic.make 0 (* global-ok: moved verbatim from lib/PCSat/common/cvc5Proof.ml, where develop keeps the same state *)

(* The options a text needs so that cvc5 reads it at all.  A constant array
   [((as const (Array I E)) v)] -- Z3 prints one for every array literal and
   every array value a model fixes -- is refused by cvc5 1.4.2 unless its
   array theory with constant arrays is enabled ([--arrays-exp]): "Cannot
   handle assertion with term of kind STORE_ALL in this configuration".  1.0.4
   reads such a text with or without the option.  The option is passed only
   when the text spells [as const], so every other question is asked with the
   options it was asked with before; it changes which texts cvc5 reads, not
   what an [unsat] means. *)
let options_for text =
  if String.is_substring text ~substring:"(as const" then [ "--arrays-exp" ]
  else []

(* Whether [cvc5_text] renames a symbol the input declares that cvc5 also
   reads as one of its own ([cvc5_reserved]).  A configured solver installs
   one inherited domain-local policy around its work; direct callers outside
   that scope retain the legacy references below as defaults. *)
type policy = {
  shortcuts : bool;
  rename_reserved : bool;
  unindex_recursive : bool;
}

let policy_key : policy option Domain.DLS.key =
  Domain.DLS.new_key ~split_from_parent:Fn.id (fun () -> None)

let set_policy policy = Domain.DLS.set policy_key (Some policy)
let configured_policy () = Domain.DLS.get policy_key

let with_policy policy f =
  let saved = configured_policy () in
  Domain.DLS.set policy_key (Some policy);
  Common.Timer.protect ~finally:(fun () -> Domain.DLS.set policy_key saved) f

let rename_reserved = ref false (* global-ok: legacy default for unconfigured direct callers *)

let rename_reserved_enabled () =
  Option.value_map (configured_policy ()) ~default:!rename_reserved
    ~f:(fun p -> p.rename_reserved)

(* Symbols cvc5 predefines beyond SMT-LIB, which it refuses as the name of
   a datatype constructor or selector the text declares.  [tuple] is its
   tuple constructor: in 1.0.4 a datatype that declares a nullary constructor
   [tuple] (the unit type of a Rust-derived input) makes every use of it
   ambiguous ("Overloaded constants must be type cast"), so no question of
   such an input reached cvc5 at all; 1.4.2 reads a nullary [tuple] but still
   refuses one with fields, and refuses [tuple.unit] and the [nullable.*]
   operators of its nullable sorts (added in 1.1.2), each probed as a
   declared constructor.  Renaming a name nobody predefines is harmless, so
   the list is the union over the versions. *)
let cvc5_reserved =
  [
    "tuple";
    "tuple.unit";
    "nullable.null";
    "nullable.some";
    "nullable.val";
    "nullable.is_null";
    "nullable.is_some";
    "nullable.lift";
  ]

(* Whether a question asked of cvc5 first has Z3's indexed spelling of a
   recursive function's application rewritten ([unindex_recursive_text]).
   Off by default; set from the configuration when the PCSat solver is
   built, before any question is asked, and again by the coordinator;
   process-wide. *)
let unindex_recursive = ref false (* global-ok: legacy default for unconfigured direct callers *)

let unindex_recursive_enabled () =
  Option.value_map (configured_policy ()) ~default:!unindex_recursive
    ~f:(fun p -> p.unindex_recursive)

(* [unindex_recursive_text text] rewrites every [(_ f k)] of [text] to [f]
   when [f] is a function the text defines recursively and [k] is 0 or 1;
   [None] when the rewrite could change the meaning.  The contract is
   [Common.SmtlibRecursive.unindex_recursive_text]'s, where it is defined so
   that the solver interface's own dumps can use it too. *)
let unindex_recursive_text = Common.SmtlibRecursive.unindex_recursive_text

(* The options a retry adds for a text that defines a recursive function,
   when [unindex_recursive] is set: [--enum-inst] (enumerative
   instantiation, the solution checker's own option).  cvc5's default
   instantiation does not unfold a recursive definition under a universal far
   enough: a 1.5 kB ladder question with a recursive count under a universal
   ran out of a 20 s budget with the defaults and was proved [unsat] with this
   option.  An option of the search, not of the reading, so an [unsat] means
   what it meant; every other text keeps its options. *)
let recursive_options text =
  if
    unindex_recursive_enabled ()
    && (String.is_substring text ~substring:"define-fun-rec"
       || String.is_substring text ~substring:"define-funs-rec")
  then [ "--enum-inst" ]
  else []

(* Rewrite only operator positions in parsed SMT-LIB. Source spans preserve
   literals, comments, quoted/user names, whitespace and opaque metadata.
   A declared/bound alias or target could shadow the converted builtin;
   decline that query rather than inventing an interpretation. *)
let cvc5_text z3_text =
  let module S = Common.Smtlib in
  let length = String.length z3_text in
  let token = function
    | S.Atom (a, b) -> Some (String.sub z3_text ~pos:a ~len:(b - a))
    | S.List _ -> None
  in
  let is node name = Option.equal String.equal (token node) (Some name) in
  let occupied = (* global-ok: local to one call *) ref Set.Poly.empty in
  let add_name node =
    Option.iter (token node) ~f:(fun name ->
        if not (String.is_prefix name ~prefix:"\"") then
          occupied :=
            Set.add !occupied (String.strip ~drop:(Char.equal '|') name))
  in
  let names = function
    | S.List (_, _, entries) ->
        List.iter entries ~f:(function
          | S.List (_, _, name :: _) -> add_name name
          | _ -> ())
    | _ -> ()
  in
  let rec all_names = function
    | S.Atom _ as node -> add_name node
    | S.List (_, _, nodes) -> List.iter nodes ~f:all_names
  in
  let rec declarations = function
    | S.Atom _ -> ()
    | S.List (_, _, head :: name :: args :: rest)
      when is head "define-fun" || is head "define-fun-rec" ->
        add_name name;
        names args;
        List.iter rest ~f:declarations
    | S.List (_, _, head :: name :: _)
      when is head "declare-fun" || is head "declare-const"
           || is head "declare-sort" ->
        add_name name
    | S.List (_, _, head :: rest)
      when is head "declare-datatype" || is head "declare-datatypes" ->
        List.iter rest ~f:all_names
    | S.List (_, _, head :: S.List (_, _, signatures) :: rest)
      when is head "define-funs-rec" ->
        List.iter signatures ~f:(function
          | S.List (_, _, name :: args :: _) ->
              add_name name;
              names args
          | _ -> ());
        List.iter rest ~f:declarations
    | S.List (_, _, nodes) ->
        (match nodes with
        | head :: bindings :: _
          when is head "forall" || is head "exists" || is head "lambda"
               || is head "let" ->
            names bindings
        | _ -> ());
        List.iter nodes ~f:declarations
  in
  let changes = (* global-ok: local to one call *) ref [] in
  let refused = (* global-ok: local to one call *) ref false in
  let rename node name =
    match node with
    | S.Atom (a, b) ->
        if
          Set.mem !occupied (Option.value_exn (token node))
          || Set.mem !occupied name
        then refused := true
        else changes := (a, b, name) :: !changes
    | _ -> ()
  in
  let rec term = function
    | S.Atom _ -> ()
    | S.List (_, _, [ head; _; body ])
      when is head "forall" || is head "exists" || is head "lambda" ->
        term body
    | S.List (_, _, [ head; S.List (_, _, bindings); body ]) when is head "let"
      ->
        List.iter bindings ~f:(function
          | S.List (_, _, [ _; value ]) -> term value
          | _ -> refused := true);
        term body
    | S.List (_, _, head :: body :: attrs) when is head "!" ->
        term body;
        attributes attrs
    | S.List (_, _, [ head; op; _ ]) when is head "_" && is op "int_to_bv" ->
        rename op "int2bv"
    | S.List (_, _, nodes) ->
        (match nodes with
        | head :: _ when is head "seq.nth_u" -> refused := true
        | head :: _ when is head "seq.nth_i" -> rename head "seq.nth"
        | head :: _ when is head "ubv_to_int" -> rename head "bv2nat"
        | _ -> ());
        List.iter nodes ~f:term
  and attributes = function
    | key :: value :: rest when is key ":pattern" || is key ":no-pattern" ->
        term value;
        attributes rest
    | _ :: _ :: rest -> attributes rest
    | _ -> ()
  in
  let command = function
    | S.List (_, _, [ head; body ]) when is head "assert" -> term body
    | S.List (_, _, [ head; _; _; _; body ])
      when is head "define-fun" || is head "define-fun-rec" ->
        term body
    | S.List (_, _, [ head; _; S.List (_, _, bodies) ])
      when is head "define-funs-rec" ->
        List.iter bodies ~f:term
    | _ -> ()
  in
  (* A symbol of [cvc5_reserved] that the text declares in a datatype is
     renamed at every occurrence (quoted or not) to a name no token of the
     text spells.  A uniform renaming of a declared symbol to a fresh one is
     the same question. *)
  let rec atoms acc = function
    | S.Atom _ as node -> node :: acc
    | S.List (_, _, nodes) -> List.fold nodes ~init:acc ~f:atoms
  in
  let rec datatype_names acc = function
    | S.List (_, _, head :: rest)
      when is head "declare-datatype" || is head "declare-datatypes" ->
        List.fold rest ~init:acc ~f:atoms
    | S.List (_, _, nodes) -> List.fold nodes ~init:acc ~f:datatype_names
    | S.Atom _ -> acc
  in
  let rename_reserved_symbols nodes =
    if rename_reserved_enabled () then
      let spelled =
        Set.Poly.of_list
        @@ List.filter_map (List.fold nodes ~init:[] ~f:atoms) ~f:(fun n ->
               Option.map (token n) ~f:(String.strip ~drop:(Char.equal '|')))
      in
      let declared =
        Set.Poly.of_list
        @@ List.filter_map (List.fold nodes ~init:[] ~f:datatype_names)
             ~f:(fun n ->
               Option.map (token n) ~f:(String.strip ~drop:(Char.equal '|')))
      in
      List.iter cvc5_reserved ~f:(fun name ->
          if Set.mem declared name then
            let rec fresh i =
              let c = sprintf "%s_cvc5_%d" name i in
              if Set.mem spelled c then fresh (i + 1) else c
            in
            let target = fresh 0 in
            List.iter (List.fold nodes ~init:[] ~f:atoms) ~f:(function
              | S.Atom (a, b) as n
                when Option.equal String.equal
                       (Option.map (token n)
                          ~f:(String.strip ~drop:(Char.equal '|')))
                       (Some name) ->
                  changes := (a, b, target) :: !changes
              | _ -> ()))
  in
  try
    let nodes = S.parse z3_text in
    List.iter nodes ~f:declarations;
    List.iter nodes ~f:command;
    rename_reserved_symbols nodes;
    if !refused then None
    else
      let buffer = Buffer.create length in
      let pos =
        List.fold
          (List.sort !changes ~compare:(fun (a, _, _) (b, _, _) ->
               Int.compare a b))
          ~init:0
          ~f:(fun pos (a, b, name) ->
            Buffer.add_substring buffer z3_text ~pos ~len:(a - pos);
            Buffer.add_string buffer name;
            b)
      in
      Buffer.add_substring buffer z3_text ~pos ~len:(length - pos);
      Some (Buffer.contents buffer ^ "(check-sat)\n")
  with Invalid_argument _ -> None

(* How one call of an external solver process ended, read so that a refused
   or aborted call is seen as such rather than as "no answer".  The buckets:
   - [Unsat], [Sat], [Unknown]: the first line of the output that is not a
     positioned warning ([answer_lines] below) is that answer
     ([Unsat] also needs a zero exit status, so a process that printed
     [unsat] and then ended abnormally proves nothing, as before);
   - [Timeout]: [timeout] ended it (status 124, or 137 after the SIGKILL that
     follows its grace second -- a SIGKILL from elsewhere, such as a memory
     cap, also gives 137 and is not told apart), or the solver reported its
     own time limit ([timeout] from z3 [-T], [interrupted by timeout] from
     cvc5 [--tlimit], which cvc5 1.4.2 prints before it aborts);
   - [Parse_error]: an [(error ...)] answer naming a parse error, which is
     text this tree wrote that the solver does not read;
   - [Other_error]: any other [(error ...)] answer or unrecognised first line;
   - [Crashed n]: the process ended by signal [n] other than a kill by the
     clock (for example SIGABRT from a failed internal assertion);
   - [No_output]: it exited 0 and printed nothing (a non-zero exit with no
     output is an [Other_error]).
   Counting these changes no answer: only [Unsat] passes, exactly when the
   process exited 0 with [unsat] first, which is what was passed before. *)
type outcome =
  | Unsat
  | Sat
  | Unknown
  | Timeout
  | Parse_error
  | Other_error
  | Crashed of int
  | No_output

let outcome_name = function
  | Unsat -> "unsat"
  | Sat -> "sat"
  | Unknown -> "unknown"
  | Timeout -> "timeout"
  | Parse_error -> "parse-error"
  | Other_error -> "error"
  | Crashed _ -> "crashed"
  | No_output -> "none"

let status_marker = "__coar_status="

(* [run_with_status ~secs tool args]: the output lines (stderr merged) of
   [timeout -k 1 secs tool args] and its exit status ([None] when the status
   line was not read).  Run through a shell that prints the status, so a
   non-zero status is a value and not an exception, and the output is kept
   either way.  The status line is put on a line of its own even when the
   output did not end with a newline. *)
let run_with_status ~secs tool args =
  let lines =
    Common.Util.Command.sync_command "sh"
      ([
         "-c";
         "timeout -k 1 \"$@\"; s=$?; printf '\\n" ^ status_marker ^ "%d\\n' \"$s\"";
         "sh";
         Int.to_string secs;
         Common.Util.Command.resolve_tool tool;
       ]
      @ args)
      []
  in
  let status = ref None in
  let out =
    List.filter_map lines ~f:(fun l ->
        match String.substr_index l ~pattern:status_marker with
        | None -> Some l
        | Some i ->
            status :=
              Int.of_string_opt
                (String.strip
                   (String.drop_prefix l (i + String.length status_marker)));
            if i = 0 then None else Some (String.prefix l i))
  in
  (* the separator line the status printing adds *)
  let out =
    match List.rev out with "" :: rest -> List.rev rest | _ -> out
  in
  (out, !status)

(* [is_location_diagnostic l]: [l] has the shape [PATH:LINE.COLUMN: MESSAGE]
   -- a path with no blank, then two decimal numbers -- which is how cvc5
   prints a warning about a position of its input.  cvc5 1.4.2 prints four
   such lines to standard error, before its answer, for a text with no
   [(set-logic ...)] ("No set-logic command was given before this point.",
   "cvc5 will make all theories available.", ...), and then answers the text
   as under [(set-logic ALL)].  No answer line has this shape: [unsat], [sat],
   [unknown], [timeout], an [(error "...")] (whose location, if any, is
   inside the parenthesis), a model's S-expressions and a statistics line
   [name = value] all fail it. *)
let is_location_diagnostic l =
  let is_number s = (not (String.is_empty s)) && String.for_all s ~f:Char.is_digit in
  match String.substr_index l ~pattern:": " with
  | None -> false
  | Some i -> (
      match String.rsplit2 (String.prefix l i) ~on:':' with
      | Some (path, position)
        when (not (String.is_empty path))
             && not (String.exists path ~f:Char.is_whitespace) -> (
          match String.lsplit2 position ~on:'.' with
          | Some (line, column) -> is_number line && is_number column
          | None -> false)
      | _ -> false)

(* [answer_lines lines]: [lines] without cvc5's positioned warnings
   ([is_location_diagnostic]).  The output is read with standard error merged,
   and a warning before the answer used to be taken for the answer: every call
   on a text without [set-logic] was classified [Other_error], so its [unsat]
   was never read.  Dropping a warning changes neither the question nor what
   cvc5 decided, only where its answer is looked for. *)
let answer_lines lines = List.filter lines ~f:(Fn.non is_location_diagnostic)

(* [classify ~status lines]: the outcome of a call whose merged output was
   [lines] and whose exit status was [status], read from the first line that
   is not a positioned warning ([answer_lines]). *)
let classify ~status lines =
  let lines = answer_lines lines in
  let first =
    Option.value_map (List.hd lines) ~default:"" ~f:String.strip
  in
  let mentions s = List.exists lines ~f:(String.is_substring ~substring:s) in
  match status with
  | Some (124 | 137) -> Timeout
  (* cvc5 1.4.2 ends a call that reaches its [--tlimit] by printing [cvc5
     interrupted by timeout.] and aborting, exit status 134 (SIGABRT, with a
     core where cores are on): a timeout, not a crash *)
  | _ when mentions "interrupted by timeout" -> Timeout
  | Some s when s > 128 -> Crashed (s - 128)
  | _ -> (
      match first with
      | "unsat" when Option.equal Int.equal status (Some 0) -> Unsat
      | "sat" -> Sat
      | "unknown" -> Unknown
      | "timeout" -> Timeout
      | ""
        when Option.equal Int.equal status (Some 0)
             && List.for_all lines ~f:(fun l -> String.is_empty (String.strip l))
        ->
          No_output
      | _ when String.is_prefix first ~prefix:"(error" ->
          if String.is_substring (String.lowercase first) ~substring:"parse error"
          then Parse_error
          else Other_error
      | _ -> Other_error)

(* the first [n] lines of [lines] as one word for a record of [key=value]
   fields: lines joined by [|], whitespace written [_] *)
let excerpt ?(n = 3) lines =
  String.prefix
    (String.map
       (String.concat ~sep:"|" (List.map (List.take lines n) ~f:String.strip))
       ~f:(fun c -> if Char.is_whitespace c then '_' else c))
    300

(* An optional record of every call, read from the environment per call and off
   unless set; it changes no answer.  [COAR_CVC5_RETRY_LOG=<file>] appends one
   line per call to <file>:
     cvc5-retry site=<s> size=<n> ms=<budget> rlimit=<n|-> outcome=<o>
       wall_ms=<t> ru=<units|->
   where [outcome] is the call's [outcome_name] ([unsat], [sat], [unknown],
   [timeout], [parse-error], [error], [crashed] or [none]; a crash also
   records its signal and an error or a crash the first lines cvc5 printed),
   and [ru] is cvc5's own
   count of the resource units it spent ([resource::resourceUnitsUsed], read
   from [--stats --stats-internal], which the record adds to the command line;
   a process killed by the wall clock prints none).  The units are what a
   resource limit ([--rlimit-per]) counts, so the record is what a budget in
   units, rather than in milliseconds, is chosen from.
   Each call also counts its outcome as the event
   [cvc5-outcome/<site>/<outcome>] beside [cvc5-call/ladder], so a phase
   report says how the calls ended, not only how many there were.
   [COAR_CVC5_RETRY_DUMP=<dir>] also writes each text asked to <dir>, so that a
   question can be asked again outside the run.  Both are read at each call
   (one lookup beside starting a process). *)
let log_file () = Sys.getenv "COAR_CVC5_RETRY_LOG"
let dump_dir () = Sys.getenv "COAR_CVC5_RETRY_DUMP"

(* a line of cvc5's statistics, [name = value] with a [::]-qualified name *)
let is_stats_line l =
  String.is_substring l ~substring:"::"
  && String.is_substring l ~substring:" = "

let resource_units lines =
  List.find_map lines ~f:(fun l ->
      String.chop_prefix (String.strip l)
        ~prefix:"resource::resourceUnitsUsed = ")

let append_log line =
  match log_file () with
  | None -> ()
  | Some file -> (
      try
        Out_channel.with_file file ~append:true ~f:(fun oc ->
            Out_channel.output_string oc (line ^ "\n"))
      with e when not (Common.Timer.is_async e) -> ())

(* [true] iff cvc5 run on [text] within [ms] milliseconds prints [unsat]
   first (after any positioned warning, [answer_lines]); [trace] is given what it printed first (or why nothing was read).
   [rlimit], when given, is also passed as [--rlimit-per]: cvc5 then stops
   after that many of its resource units and answers [unknown], a count that
   does not depend on the machine's load; [ms] stays as cvc5's time limit and
   the wall-clock kill one second after it.  [site] and [size] only label the
   optional record above. *)
let unsat_within ?(trace = fun _ -> ()) ?rlimit ?(site = "ladder") ?size
    ?(extra_options = []) ~ms text =
  let n = Atomic.fetch_and_add file_count 1 in
  let file =
    sprintf "temp_ladder_cvc5_p%d_%d.smt2" (Pid.to_int @@ Core_unix.getpid ()) n
  in
  let logging = Option.is_some (log_file ()) in
  (* counted only: a cvc5 process is started (a batch reads which inputs ask
     cvc5 at all); changes nothing *)
  Common.PhaseTime.event_here "cvc5-call/ladder";
  (match dump_dir () with
  | None -> ()
  | Some dir -> (
      try
        Out_channel.write_all
          (sprintf "%s/%s_p%d_%d.smt2" dir site
             (Pid.to_int @@ Core_unix.getpid ())
             n)
          ~data:text
      with e when not (Common.Timer.is_async e) -> ()));
  (* Keep both elapsed-time readings on the process's selected clock. *)
  let started = Common.Clock.now_ns () in
  let record outcome lines =
    if logging then
      append_log
        (sprintf
           "cvc5-retry site=%s size=%s ms=%d rlimit=%s outcome=%s wall_ms=%d \
            ru=%s"
           site
           (Option.value_map size ~default:"-" ~f:Int.to_string)
           ms
           (Option.value_map rlimit ~default:"-" ~f:Int.to_string)
           outcome
           (Float.iround_nearest_exn
              (Time_ns.Span.to_ms (Time_ns.diff (Common.Clock.now_ns ()) started)))
           (Option.value (resource_units lines) ~default:"-"))
  in
  Exn.protect
    ~finally:(fun () ->
      try Core_unix.unlink file
      with e when not (Common.Timer.is_async e) -> ())
    ~f:(fun () ->
      Out_channel.write_all file ~data:text;
      let counted outcome =
        (* counted only: how the call ended; changes nothing *)
        Common.PhaseTime.event_here
          (sprintf "cvc5-outcome/%s/%s" site (outcome_name outcome))
      in
      match
        run_with_status
          ~secs:(((ms + 999) / 1000) + 1)
          "cvc5"
          ([ sprintf "--tlimit=%d" ms ]
          @ List.filter extra_options ~f:(fun o ->
                not (List.mem (options_for text) o ~equal:String.equal))
          @ options_for text
          @ recursive_options text
          @ Option.value_map rlimit ~default:[] ~f:(fun r ->
              [ sprintf "--rlimit-per=%d" r ])
          @ (if logging then [ "--stats"; "--stats-internal" ] else [])
          @ [ file ])
      with
      | lines, status -> (
          (* the statistics, when asked for, and cvc5's positioned warnings go
             to the same stream and are not an answer; [trace] and so the
             memo of [unsat_within_memo] read the answer's own first line *)
          let answer =
            answer_lines
              (List.filter lines ~f:(fun l -> not (logging && is_stats_line l)))
          in
          let outcome = classify ~status answer in
          counted outcome;
          let detail =
            match outcome with
            | Crashed n -> sprintf " signal=%d first=%s" n (excerpt answer)
            | Parse_error | Other_error -> sprintf " first=%s" (excerpt answer)
            | _ -> ""
          in
          record (outcome_name outcome ^ detail) lines;
          match answer with
          | first :: _ ->
              trace (String.prefix (String.strip first) 200);
              (match outcome with Unsat -> true | _ -> false)
          | [] ->
              trace "no output";
              false)
      | exception e when recoverable_failure e ->
          let msg =
            match e with
            | Common.Util.Command.Shell_error out -> out
            | _ -> Exn.to_string e
          in
          counted Other_error;
          trace ("no answer read: " ^ String.prefix (String.strip msg) 200);
          record "error" (String.split_lines msg);
          false)

(* Whether [valid_within] answers a literally [true] formula without
   printing it, and answers a text it has already had a definite answer to
   ([unsat] or [sat]) from that answer instead of starting cvc5 again.  Set
   from the configuration ([zero_unknown.external.proof_shortcuts]) when the
   PCSat solver is built and again by the coordinator; process-wide.  [false] asks
   every text.

   Exactness.  [true] is valid in every model, and its negation prints as
   [(assert false)], which cvc5 answers [unsat] whenever it answers.  A
   repeated text gets the same boolean: cvc5 is deterministic for one text
   and one set of options (its resource-unit count for a text was the same in
   every run and replay measured), so a text once answered [unsat] is
   answered [unsat] again whenever cvc5 answers within its budget, and one
   answered [sat] is never answered [unsat] by a sound solver; the budget
   and the resource limit only decide whether an answer comes at all, which
   is why only [unsat] and [sat] are kept and never [unknown], a kill or an
   error (a time limit can cut a question short under one load and not under
   another).

   Scope.  The memo is this process's: a forked copy inherits the entries
   made before it was forked, and what it records is lost with it, so a text
   asked in several forked copies of one run is still asked once in each. *)
let shortcuts = ref false (* global-ok: legacy default for unconfigured direct callers *)

let shortcuts_enabled () =
  Option.value_map (configured_policy ()) ~default:!shortcuts
    ~f:(fun p -> p.shortcuts)

(* The digest selects a bucket; only the exact text licenses reuse of its
   definite answer. A colliding text replaces the bucket and causes a safe
   miss for the previous text. Guard both lookup and replacement since solver
   domains share this process-wide memo. *)
let memo : (string, string * bool) Hashtbl.t = Hashtbl.create (module String) (* global-ok: moved verbatim from lib/PCSat/common/cvc5Proof.ml, where develop keeps the same state *)
let memo_lock = Stdlib.Mutex.create ()

let memo_find ~text key =
  Stdlib.Mutex.protect memo_lock (fun () ->
      match Hashtbl.find memo key with
      | Some (recorded_text, v) when String.equal text recorded_text -> Some v
      | _ -> None)

let memo_add ~text key v =
  Stdlib.Mutex.protect memo_lock (fun () ->
      Hashtbl.set memo ~key ~data:(text, v))

(* how many calls the shortcuts answered without cvc5, in this process: a
   literally [true] formula, and a text answered from [memo]; read by the
   tests *)
let true_shortcuts = Atomic.make 0 (* global-ok: moved verbatim from lib/PCSat/common/cvc5Proof.ml, where develop keeps the same state *)
let memo_hits = Atomic.make 0 (* global-ok: moved verbatim from lib/PCSat/common/cvc5Proof.ml, where develop keeps the same state *)

(* [unsat_within] through [memo] when [shortcuts] is set: a recorded answer
   is returned (and noted in the optional record as [memo-unsat] or
   [memo-sat]); otherwise cvc5 is asked and a definite answer recorded *)
let unsat_within_memo ?trace ?rlimit ?site ?size ?extra_options ~ms text =
  if not (shortcuts_enabled ()) then
    unsat_within ?trace ?rlimit ?site ?size ?extra_options ~ms text
  else
    let key = Stdlib.Digest.to_hex (Stdlib.Digest.string text) in
    match memo_find ~text key with
    | Some v ->
        Atomic.incr memo_hits;
        Option.iter trace ~f:(fun t ->
            t (if v then "unsat (recorded)" else "sat (recorded)"));
        append_log
          (sprintf
             "cvc5-retry site=%s size=%s ms=%d rlimit=%s outcome=%s wall_ms=0 \
              ru=-"
             (Option.value site ~default:"ladder")
             (Option.value_map size ~default:"-" ~f:Int.to_string)
             ms
             (Option.value_map rlimit ~default:"-" ~f:Int.to_string)
             (if v then "memo-unsat" else "memo-sat"));
        v
    | None ->
        let first = ref None in
        let trace' l =
          first := Some l;
          Option.iter trace ~f:(fun t -> t l)
        in
        let v =
          unsat_within ~trace:trace' ?rlimit ?site ?size ?extra_options ~ms text
        in
        (match !first with
        | Some "unsat" -> memo_add ~text key true
        | Some "sat" -> memo_add ~text key false
        | _ -> ());
        v

(* [hoist_sort_declarations text]: [text] with every line that is a whole
   [(declare-sort NAME 0)] command moved to just after its first line (the
   [set-logic] that [Z3interface.elimination_query_text] prints first).  Z3
   prints an uninterpreted sort's declaration where it first meets the sort,
   which can be after a datatype declaration that already uses it; Z3 reads
   that order back and cvc5 refuses it ("not declared as a type").  A nullary
   sort declaration depends on nothing, so moving it earlier declares the same
   signature and the text asks the same question. *)
let hoist_sort_declarations text =
  let lines = String.split_lines text in
  let is_sort_decl l =
    let l = String.strip l in
    String.is_prefix l ~prefix:"(declare-sort "
    && String.is_suffix l ~suffix:" 0)"
    && not (String.contains (String.drop_prefix l 1) '(')
  in
  match lines with
  | [] -> text
  | first :: rest ->
      let sorts, others = List.partition_tf rest ~f:is_sort_decl in
      String.concat ~sep:"\n" ((first :: sorts) @ others) ^ "\n"

(* [fp_bits_for_cvc5 phi]: [phi] with every [fp.to_bits_or_zero t] (written
   with Z3's [fp.to_ieee_bv], which cvc5 does not read) replaced by
   [ite (fp.isNaN t) 0 b] for a fresh bit-vector [b] of the pattern's width,
   under the hypothesis [fp.isNaN t \/ (_ to_fp eb sb) b = t].  The equation
   is SMT-LIB's [=], which tells [+0] from [-0], so a non-NaN [t] has exactly
   one pattern [b] satisfying it (the decoding of a pattern is injective off
   NaN); [fp.eq] would identify the two zeros and leave [b] two values at
   zero.  So [forall b. hyp => phi'] is valid exactly when [phi] is: where [t]
   is not NaN the hypothesis fixes [b] to [t]'s pattern, and where it is NaN
   both sides take the [0] branch.  [None] when some occurrence lies under a
   binder that binds one of its variables (the fresh [b] would have to be
   chosen per binding); [Some phi] unchanged when there is none. *)
let fp_bits_for_cvc5 phi =
  let is_bits = function
    | Term.FunApp (T_fp.FPConv (Ast.IeeeFloat.ToBitsOrZero _), [ _ ], _) -> true
    | _ -> false
  in
  let occurrences = Formula.filtered_terms_of ~f:is_bits phi in
  if Set.is_empty occurrences then Some phi
  else
    let free = Formula.fvs_of phi in
    if
      Set.exists occurrences ~f:(fun t ->
          not (Set.is_subset (Term.fvs_of t) ~of_:free))
    then None
    else
      (* one fresh [b] per occurrence, each with its own hypothesis: two
         occurrences of one term get two names fixed to the same pattern,
         which is exact and needs no comparison of terms *)
      let table = ref [] in
      let fresh f t =
        let b =
          Term.mk_var (Ast.Ident.mk_fresh_tvar ())
            (T_bv.SBV (Some (Ast.IeeeFloat.width f)))
        in
        table := (t, (b, f)) :: !table;
        b
      in
      let phi' =
        Formula.map_term_no_binders phi ~f:(function
          | Term.FunApp (T_fp.FPConv (Ast.IeeeFloat.ToBitsOrZero f), [ t ], _) ->
              T_bool.ifte
                (Formula.mk_atom (T_fp.mk_fpclass Ast.IeeeFloat.IsNaN f t))
                (T_bv.mk_bvnum ~size:(Some (Ast.IeeeFloat.width f)) Z.zero)
                (fresh f t)
          | t -> t)
      in
      if Set.exists (Formula.filtered_terms_of ~f:is_bits phi') ~f:(Fn.const true)
      then None
      else
        let hyps =
          List.map !table ~f:(fun (t, (b, f)) ->
              Formula.or_of
                [
                  Formula.mk_atom (T_fp.mk_fpclass Ast.IeeeFloat.IsNaN f t);
                  Formula.eq (T_fp.mk_fpconv (Ast.IeeeFloat.OfBits f) b) t;
                ])
        in
        Some (Formula.mk_imply (Formula.and_of hyps) phi')

(* [for_cvc5 z3_text]: the text cvc5 is asked for [z3_text], a question in Z3's
   own printing with no [check-sat] -- Z3's indexed spelling of a recursive
   function's application made plain when [unindex_recursive_enabled ()]
   ([unindex_recursive_text]), then the operator spellings and reserved names
   adjusted ([cvc5_text]), which also appends [(check-sat)].  [None] when either
   rewrite declines; the caller then does not ask.  Each rewrite asks the same
   question, so an [unsat] of the result is an [unsat] of [z3_text].  Every
   route that hands Z3's printing to cvc5 goes through here: a route that
   skipped it gave cvc5 [((_ f 0) x)] for a recursive [f], which cvc5 refuses
   at parse time ("Unknown indexed function"), so that route never read a
   question mentioning a recursive function. *)
let for_cvc5 z3_text =
  if unindex_recursive_enabled () then
    Option.bind (unindex_recursive_text z3_text) ~f:cvc5_text
  else cvc5_text z3_text

(* [prepared_text ~hoist_sorts ~id fenv phi]: the SMT-LIB text of the negation
   of [phi] that cvc5 is asked, or [None] when it cannot be written safely *)
let prepared_text ?(trace = fun _ -> ()) ~hoist_sorts ~id fenv phi =
  match fp_bits_for_cvc5 phi with
  | None ->
      trace "not asked: a floating-point bit pattern under a binder";
      None
  | Some phi -> (
      match
        Z3Smt.Z3interface.elimination_query_text ~id fenv [ Formula.negate phi ]
      with
      | exception e when recoverable_failure e ->
          trace "not asked: the question could not be printed";
          None
      | z3_text -> (
          let z3_text =
            if hoist_sorts then hoist_sort_declarations z3_text else z3_text
          in
          match for_cvc5 z3_text with
          | None ->
              trace "not asked: the text cannot be translated safely for cvc5";
              None
          | some -> some))

let valid_within ?(trace = fun _ -> ()) ?(hoist_sorts = false) ?rlimit ?site
    ?extra_options ~ms ~id fenv phi =
  if shortcuts_enabled () && Formula.is_true phi then (
    Atomic.incr true_shortcuts;
    trace "proved without asking: the formula is [true]";
    true)
  else
    match prepared_text ~trace ~hoist_sorts ~id fenv phi with
    | None -> false
    | Some text ->
        let size =
          if Option.is_some (log_file ()) then Some (Formula.ast_size phi)
          else None
        in
        unsat_within_memo ~trace ?rlimit ?site ?size ?extra_options ~ms text

(* A cvc5 proof running beside a native question: the race of the bit-precise
   checker.  On the floating-point questions of the checker-cost pilot Z3 and
   cvc5 decided different ones (cvc5 most whole-program questions, Z3 the
   one-step ones), so a question with a floating-point symbol is given to both
   at once rather than to cvc5 after Z3 gives up.

   [with_valid_race ~ms ~id fenv phi f] writes the text [valid_within] would
   ask and starts cvc5 on it as a process of its own, with [--tlimit=ms]; it
   calls [f None] when no text can be written or cvc5 cannot be started, and
   otherwise calls [f (Some p)] while it owns the process.  [finish p] waits for it
   (killing it [ms] + 1000 ms after its start at the latest) and is [true]
   only when cvc5 printed [unsat] first, i.e. [phi] is proved valid; [cancel p]
   kills it.  [finish] and [cancel] are idempotent, and the scope cancels an
   unfinished proof when [f] returns or raises.  As in
   [valid_within], a [sat] from cvc5 is never read: only a proof counts, so the
   race can turn an undecided native answer into a proof and change nothing
   else. *)
type read_claim = { mutable proved : bool }
type pending_state = Starting | Running | Reading of read_claim | Done of bool

type pending = {
  mutable pid : Pid.t option;
  mutable setup_fds : Core_unix.File_descr.t list;
  query_file : string;
  output_file : string;
  started : Time_ns.t;
  ms : int;
  lock : Stdlib.Mutex.t;
  mutable state : pending_state;
}

let race_started = Atomic.make 0 (* global-ok: a per-process event count, read by tests only *)
let race_proved = Atomic.make 0 (* global-ok: a per-process event count, read by tests only *)
let reading_claim_hook = Atomic.make (fun () -> ()) (* global-ok: process-wide deterministic test injection, inert in production *)

let control_signals =
  [ Stdlib.Sys.sigalrm; Stdlib.Sys.sigvtalrm; Stdlib.Sys.sigint ]

let with_control_signals_blocked f =
  let old =
    Caml_threads.Thread.sigmask Caml_unix.SIG_BLOCK control_signals
  in
  Exn.protect ~f ~finally:(fun () ->
      ignore
        (Caml_threads.Thread.sigmask Caml_unix.SIG_SETMASK old : int list))

let unlink_quietly file =
  try Core_unix.unlink file with Core_unix.Unix_error _ -> ()

let cleanup_files p =
  with_control_signals_blocked (fun () ->
      List.iter p.setup_fds ~f:(fun fd ->
          try Core_unix.close fd with Core_unix.Unix_error _ -> ());
      p.setup_fds <- [];
      unlink_quietly p.query_file;
      unlink_quietly p.output_file)

let rec waitpid_owned pid =
  match Core_unix.waitpid pid with
  | status -> status
  | exception Core_unix.Unix_error (Caml_unix.EINTR, _, _) -> waitpid_owned pid

let cancel p =
  let cleanup = ref false in
  with_control_signals_blocked (fun () ->
      let () =
        Stdlib.Mutex.protect p.lock (fun () ->
            match (p.state, p.pid) with
            | Done _, _ | Reading _, _ -> ()
            | Starting, _ ->
                p.state <- Done false;
                cleanup := true
            | Running, None ->
                p.state <- Done false;
                cleanup := true
            | Running, Some pid ->
                (try
                   ignore
                     (Signal_unix.send Signal.kill (`Pid pid)
                       : [ `Ok | `No_such_process ])
                 with Core_unix.Unix_error _ -> ());
                (try ignore (waitpid_owned pid : Core_unix.Exit_or_signal.t)
                 with Core_unix.Unix_error _ -> ());
                p.state <- Done false;
                cleanup := true)
      in
      if !cleanup then cleanup_files p)

let finish p =
  let deadline = Time_ns.add p.started (Time_ns.Span.of_int_ms (p.ms + 1000)) in
  let claim = { proved = false } in
  let publish_read_result () =
    with_control_signals_blocked (fun () ->
        let publish =
          Stdlib.Mutex.protect p.lock (fun () ->
              match p.state with
              | Reading owner when phys_equal owner claim ->
                  p.state <- Done claim.proved;
                  true
              | Starting | Running | Reading _ | Done _ -> false)
        in
        if publish && claim.proved then Atomic.incr race_proved)
  in
  let finish_reading () =
    let owns =
      with_control_signals_blocked (fun () ->
          Stdlib.Mutex.protect p.lock (fun () ->
              match p.state with
              | Reading owner -> phys_equal owner claim
              | Starting | Running | Done _ -> false))
    in
    if owns then
      Common.Timer.protect ~finally:publish_read_result (fun () -> cleanup_files p)
  in
  let rec wait () =
    let state =
      with_control_signals_blocked (fun () ->
          Stdlib.Mutex.protect p.lock (fun () ->
              match (p.state, p.pid) with
              | Done proved, _ -> `Done proved
              | Reading _, _ -> `Reading
              | Starting, _ -> `Done false
              | Running, None ->
                  p.state <- Done false;
                  `Done false
              | Running, Some pid -> (
                  match Core_unix.wait_nohang (`Pid pid) with
                  | Some _ ->
                      p.state <- Reading claim;
                      Atomic.get reading_claim_hook ();
                      `Read
                  | None -> `Wait
                  | exception Core_unix.Unix_error (Caml_unix.ECHILD, _, _) ->
                      p.state <- Done false;
                      `Done false
                  | exception Core_unix.Unix_error (Caml_unix.EINTR, _, _) ->
                      `Wait)))
    in
    match state with
    | `Done proved -> `Done proved
    | `Read -> `Read
    | `Reading ->
        ignore (Core_unix.nanosleep 0.01 : float);
        wait ()
    | `Wait ->
        if Time_ns.( > ) (Common.Clock.now_ns ()) deadline then `Timeout
        else (
          ignore (Core_unix.nanosleep 0.01 : float);
          wait ())
  in
  Common.Timer.protect ~finally:finish_reading (fun () ->
      match wait () with
      | `Done proved -> proved
      | `Timeout ->
          cancel p;
          false
      | `Read ->
          let out =
            try In_channel.read_all p.output_file
            with e when not (Common.Timer.is_async e) -> ""
          in
          claim.proved <-
            (match String.split_lines out with
            | first :: _ -> String.equal (String.strip first) "unsat"
            | [] -> false);
          claim.proved)

let with_valid_race ~ms ~id fenv phi f =
  match prepared_text ~hoist_sorts:false ~id fenv phi with
  | None -> f None
  | Some text ->
      let files = ref [] in
      Common.Timer.protect
        ~finally:(fun () -> List.iter !files ~f:unlink_quietly)
      @@ fun () ->
      let created =
        try
          let query_file =
            Filename_unix.temp_file "coar_cvc5_race_" ".smt2"
          in
          files := query_file :: !files;
          let output_file =
            Filename_unix.temp_file "coar_cvc5_race_" ".out"
          in
          files := output_file :: !files;
          Some (query_file, output_file)
        with e when not (Common.Timer.is_async e) -> None
      in
      match created with
      | None -> f None
      | Some (query_file, output_file) ->
      let p =
        {
          pid = None;
          setup_fds = [];
          query_file;
          output_file;
          started = Common.Clock.now_ns ();
          ms;
          lock = Stdlib.Mutex.create ();
          state = Starting;
        }
      in
      Common.Timer.protect ~finally:(fun () -> cancel p) @@ fun () ->
      let started =
        try
          Out_channel.write_all query_file ~data:text;
          let output_fd =
            Core_unix.openfile output_file
              ~mode:[ Core_unix.O_WRONLY; O_TRUNC ] ~perm:0o600
          in
          p.setup_fds <- [ output_fd ];
          let error_fd =
            Core_unix.openfile "/dev/null" ~mode:[ Core_unix.O_WRONLY ]
          in
          p.setup_fds <- error_fd :: p.setup_fds;
          let input_fd =
            Core_unix.openfile "/dev/null" ~mode:[ Core_unix.O_RDONLY ]
          in
          p.setup_fds <- input_fd :: p.setup_fds;
          with_control_signals_blocked (fun () ->
              let info =
                Core_unix.create_process_with_fds
                  ~prog:(Common.Util.Command.resolve_tool "cvc5")
                  ~args:
                    ([ sprintf "--tlimit=%d" ms ]
                    @ options_for text @ recursive_options text @ [ query_file ])
                  ~stdin:(Core_unix.Fd_spec.Use_this input_fd)
                  ~stdout:(Core_unix.Fd_spec.Use_this output_fd)
                  ~stderr:(Core_unix.Fd_spec.Use_this error_fd) ()
              in
              p.pid <- Some info.pid;
              p.state <- Running;
              Core_unix.close output_fd;
              p.setup_fds <- [ input_fd; error_fd ];
              Core_unix.close error_fd;
              p.setup_fds <- [ input_fd ];
              Core_unix.close input_fd;
              p.setup_fds <- []);
          true
        with e ->
          cancel p;
          cleanup_files p;
          if Common.Timer.is_async e then raise e else false
      in
      if not started then (
        cancel p;
        cleanup_files p;
        f None)
      else (
        Atomic.incr race_started;
        Common.PhaseTime.event_here "cvc5-call/fp-race";
        f (Some p))

(* The confirmer [Z3interface.certify_shared_native_result] asks before it
   reads Z3's native [unsat] on a question over sequences of sequences, where
   Z3's sequence theory has answered [unsat] to satisfiable assertions: the
   conjunction of [phis] is unsatisfiable when cvc5 proves its negation valid
   ([valid_within]: only cvc5's own [unsat] counts) within [nested_seq_ms].
   Anything else -- [sat], [unknown], a timeout, a text cvc5 cannot read, no
   cvc5 at all -- leaves the native [unsat] unconfirmed, which the caller
   reads as undecided.  So a confirmation is a proof by a second, independent
   procedure, and a missing one can lose a refutation but not make one.  The
   budget is far above what the questions that met the defect took (cvc5
   answered them in well under a second) and is a bound, not a tuning. *)
let nested_seq_ms = 5000

let () =
  Atomic.set Z3Smt.Z3interface.nested_sequence_refutation_confirmer
    (Some
       (fun ~id fenv phis ->
         valid_within ~hoist_sorts:true ~site:"nested-seq" ~ms:nested_seq_ms
           ~id fenv
           (Formula.negate (Formula.and_of phis))))

(* [negative_const_arrays text]: [text] with every constant array whose value
   is a negative integer, [((as const (Array I Int)) (- n))], replaced by a
   fresh array symbol [c] declared before the first declaration of a function
   or constant, with the assertion [forall i. (select c i) = (- n)].  cvc5
   (1.4.2 and the 2026-11-10 development build) refuses the original with
   "expected a value", since [(- n)] is an application and not a literal, so
   every question holding such an array was unreadable to it.  Equivalent: by
   extensionality the constant array is the only array satisfying the
   assertion.  [None] when the text cannot be parsed. *)
let negative_const_arrays text =
  let module S = Common.Smtlib in
  match S.parse text with
  | exception Invalid_argument _ -> None
  | roots ->
      let tok a b = String.sub text ~pos:a ~len:(b - a) in
      let bounds = function S.Atom (a, b) | S.List (a, b, _) -> (a, b) in
      let is node s =
        match node with
        | S.Atom (a, b) -> String.equal (tok a b) s
        | S.List _ -> false
      in
      let repl = ref [] and decls = ref [] and count = ref 0 in
      let rec visit = function
        | S.Atom _ -> ()
        | S.List
            ( a,
              b,
              [
                S.List
                  ( _,
                    _,
                    [ as_; const; S.List (_, _, [ array; index; element ]) ] );
                S.List (_, _, [ minus; (S.Atom _ as numeral) ]);
              ] )
          when is as_ "as" && is const "const" && is array "Array"
               && is element "Int" && is minus "-" ->
            let name = sprintf "|coar_negconst_%d|" !count in
            incr count;
            let ia, ib = bounds index and na, nb = bounds numeral in
            decls :=
              sprintf
                "(declare-fun %s () (Array %s Int))\n\
                 (assert (forall ((coar_i %s)) (= (select %s coar_i) (- %s))))\n"
                name (tok ia ib) (tok ia ib) name (tok na nb)
              :: !decls;
            repl := (a, b, name) :: !repl
        | S.List (_, _, children) -> List.iter children ~f:visit
      in
      List.iter roots ~f:visit;
      if List.is_empty !repl then Some text
      else
        let first_decl =
          List.find_map roots ~f:(function
            | S.List (a, _, head :: _)
              when List.exists
                     [ "declare-fun"; "declare-const"; "define-fun";
                       "define-fun-rec"; "define-funs-rec"; "assert" ]
                     ~f:(is head) ->
                Some a
            | _ -> None)
        in
        match first_decl with
        | None -> None
        | Some insert_at ->
            let buf = Buffer.create (String.length text + 1024) in
            let pos = ref 0 in
            let emit_until p =
              if p > !pos then Buffer.add_string buf (tok !pos p);
              pos := Int.max !pos p
            in
            let edits =
              List.sort ~compare:(fun (a, _, _) (b, _, _) -> Int.compare a b)
                ((insert_at, insert_at, "") :: !repl)
            in
            List.iter edits ~f:(fun (a, b, name) ->
                emit_until a;
                if a = insert_at && b = insert_at && String.is_empty name then
                  List.iter (List.rev !decls) ~f:(Buffer.add_string buf)
                else (
                  Buffer.add_string buf name;
                  pos := b));
            emit_until (String.length text);
            Some (Buffer.contents buf)

(* [model_facts output]: from cvc5's answer to [(get-model)] after [sat], the
   assertions that pin that model in the question's own vocabulary: for each
   uninterpreted sort with listed representatives, a fresh constant per
   representative, their pairwise distinctness and the closure axiom "every
   element is one of them"; for each defined constant [(= c v)], and for each
   defined function the universally quantified equation with its body, the
   representatives renamed to the fresh constants.  The array symbols
   [negative_const_arrays] introduced are left to their own assertions.  [None]
   when the output cannot be read. *)
let model_facts output =
  let module S = Common.Smtlib in
  let lines = String.split_lines output in
  let reps =
    List.filter_map lines ~f:(fun l ->
        match String.chop_prefix (String.strip l) ~prefix:"; rep: (as " with
        | None -> None
        | Some rest -> (
            match String.lsplit2 rest ~on:' ' with
            | Some (rep, sort) ->
                Some (rep, String.strip (String.chop_suffix_if_exists sort ~suffix:")"))
            | None -> None))
  in
  let fresh = List.mapi reps ~f:(fun i (rep, sort) -> (rep, sort, sprintf "|coar_rep_%d|" i)) in
  let rename s =
    List.fold fresh ~init:s ~f:(fun s (rep, sort, f) ->
        String.substr_replace_all
          (String.substr_replace_all s ~pattern:(sprintf "(as %s %s)" rep sort) ~with_:f)
          ~pattern:rep ~with_:f)
  in
  let body =
    List.filter lines ~f:(fun l ->
        let l = String.strip l in
        not (String.is_prefix l ~prefix:";" || String.equal l "sat"))
    |> String.concat ~sep:"\n"
  in
  match S.parse body with
  | exception Invalid_argument _ -> None
  | [ S.List (_, _, defs) ] -> (
      let tok = function
        | S.Atom (a, b) | S.List (a, b, _) -> String.sub body ~pos:a ~len:(b - a)
      in
      let sorts =
        List.dedup_and_sort ~compare:String.compare
          (List.map fresh ~f:(fun (_, s, _) -> s))
      in
      let sort_facts =
        List.concat_map sorts ~f:(fun s ->
            let fs = List.filter_map fresh ~f:(fun (_, s', f) -> Option.some_if (String.equal s s') f) in
            List.map fs ~f:(fun f -> sprintf "(declare-fun %s () %s)" f s)
            @ (if List.length fs >= 2 then [ sprintf "(assert (distinct %s))" (String.concat ~sep:" " fs) ] else [])
            @ [ sprintf "(assert (forall ((coar_x %s)) (or %s false)))" s
                  (String.concat ~sep:" " (List.map fs ~f:(sprintf "(= coar_x %s)"))) ])
      in
      try
        let def_facts =
          List.filter_map defs ~f:(function
            | S.List (_, _, [ head; name; S.List (_, _, args); _sort; value ])
              when String.equal (tok head) "define-fun" ->
                let name = tok name in
                if String.is_prefix name ~prefix:"|coar_negconst_" then None
                else if List.is_empty args then
                  Some (sprintf "(assert (= %s %s))" name (rename (tok value)))
                else
                  let vars = List.map args ~f:(function
                      | S.List (_, _, [ v; _ ]) -> tok v
                      | _ -> invalid_arg "model argument") in
                  Some
                    (sprintf "(assert (forall (%s) (= (%s %s) %s)))"
                       (String.concat ~sep:" " (List.map args ~f:(fun a -> rename (tok a))))
                       name (String.concat ~sep:" " vars) (rename (tok value)))
            | _ -> invalid_arg "model entry")
        in
        Some (String.concat ~sep:"\n" (sort_facts @ def_facts))
      with Invalid_argument _ -> None)
  | _ -> None

(* [refute_by_checked_model ~ms ~id fenv phi]: [true] only when [phi] has been
   shown not valid: cvc5 ([--mbqi], models on, [ms] milliseconds) answers [sat]
   to the negation of [phi] and gives a model, and Z3, asked in a fresh
   context with the same budget, finds the negation satisfiable once that
   model is pinned -- its finite domains closed and its constants and
   functions fixed ([model_facts]).  A [sat] from cvc5 alone is never read:
   the confirmation is a second, independent procedure on a question whose
   quantifiers then range over a finite domain or are bounded by the model.
   Any other outcome (no text, unreadable output, [unknown], a timeout, an
   error, Z3 not confirming) is [false], which the caller reads as undecided,
   so a refutation can be missed but not invented.  What a confirmed model
   proves is that the negation has a model, i.e. that [phi] fails in some
   model of the theory with some interpretation of its underspecified terms,
   which is what "not valid" means. *)
let refutations_checked = Atomic.make 0 (* global-ok: a per-process event count, read by reports *)

(* [COAR_CVC5_REFUTE_DUMP=dir] (instrument only): every refutation attempt
   writes [dir/r<pid>_<n>.smt2] (the text cvc5 was given), [.cvc5.out] (its
   whole output), and, when cvc5 answered [sat], [.check.smt2] (the question
   with the model pinned, as Z3 was asked) and [.result] (Z3's answer, its
   reason when unknown, and the seconds it took).  Nothing is written and
   nothing changes without the variable. *)
let refute_dump_dir () = Sys.getenv "COAR_CVC5_REFUTE_DUMP"

let refute_dump ~n suffix data =
  Option.iter (refute_dump_dir ()) ~f:(fun dir ->
      try
        Out_channel.write_all
          (sprintf "%s/r%d_%d%s" dir (Pid.to_int @@ Core_unix.getpid ()) n suffix)
          ~data
      with e when not (Common.Timer.is_async e) -> ())

let refute_by_checked_model ~ms ~id fenv phi =
  match prepared_text ~hoist_sorts:false ~id fenv phi with
  | None -> false
  | Some text -> (
      match negative_const_arrays text with
      | None -> false
      | Some text -> (
          let n = Atomic.fetch_and_add file_count 1 in
          let file =
            sprintf "temp_refute_cvc5_p%d_%d.smt2" (Pid.to_int @@ Core_unix.getpid ()) n
          in
          Common.PhaseTime.event_here "cvc5-call/refute";
          let output =
            Exn.protect
              ~finally:(fun () ->
                try Core_unix.unlink file with e when not (Common.Timer.is_async e) -> ())
              ~f:(fun () ->
                Out_channel.write_all file ~data:(text ^ "(get-model)\n");
                refute_dump ~n ".smt2" (text ^ "(get-model)\n");
                (* one cvc5 call in [mode] under [ms]; its output lines and the
                   exit status of [timeout] around it (124 on a timeout, 128 +
                   the signal when cvc5 itself was killed by one), read through
                   a shell so that a non-zero status is not an exception *)
                let call ~mode ~ms =
                  try
                    let lines =
                      Common.Util.Command.sync_command "sh"
                        ([ "-c";
                           "timeout -k 1 \"$@\"; echo \"__coar_status=$?\"";
                           "sh";
                           Int.to_string (((ms + 999) / 1000) + 1);
                           Common.Util.Command.resolve_tool "cvc5";
                           sprintf "--tlimit=%d" ms; mode; "--produce-models" ]
                        @ options_for text @ [ file ])
                        []
                    in
                    let status, out =
                      List.partition_tf lines ~f:(String.is_prefix ~prefix:"__coar_status=")
                    in
                    (* positioned warnings come first on the merged stream
                       and are not the answer ([answer_lines]) *)
                    ( Some (String.concat ~sep:"\n" (answer_lines out)),
                      Option.bind (List.hd status) ~f:(fun l ->
                          Int.of_string_opt (String.drop_prefix l 14)) )
                  with e when recoverable_failure e -> (None, None)
                in
                let started = Common.Clock.now_ns () in
                match call ~mode:"--mbqi" ~ms with
                | _, Some st when st > 128 && st <> 137 ->
                    (* cvc5 1.4.2 and the 1.4.3 nightly of 2026-11-10 end by a
                       segmentation fault under [--mbqi] on some quantified
                       questions over arrays and datatypes, in well under a
                       second, where [--enum-inst] runs normally; so a call that
                       ended by a signal is made once more with [--enum-inst]
                       within what is left of [ms].  Its [sat] goes through the
                       same Z3 confirmation below, so the retry can add a
                       confirmed refutation and never make an answer wrong *)
                    Common.PhaseTime.event_here "cvc5-refute/mbqi-crashed";
                    let left =
                      ms
                      - Float.iround_down_exn
                          (Time_ns.Span.to_ms
                             (Time_ns.diff (Common.Clock.now_ns ()) started))
                    in
                    if left < 100 then None
                    else fst (call ~mode:"--enum-inst" ~ms:left)
                | out, _ -> out)
          in
          refute_dump ~n ".cvc5.out" (Option.value output ~default:"<no output read>");
          match output with
          | Some out
            when String.equal
                   (String.strip (List.hd (String.split_lines out) |> Option.value ~default:""))
                   "sat" -> (
              match model_facts out with
              | None -> false
              | Some facts -> (
                  let question =
                    String.split_lines text
                    |> List.filter ~f:(fun l -> not (String.equal (String.strip l) "(check-sat)"))
                    |> String.concat ~sep:"\n"
                  in
                  try
                    let ctx = Z3.mk_context [ ("model", "false") ] in
                    let solver = Z3.Solver.mk_solver ctx None in
                    let params = Z3.Params.mk_params ctx in
                    Z3.Params.add_int params (Z3.Symbol.mk_string ctx "timeout") ms;
                    Z3.Solver.set_parameters solver params;
                    refute_dump ~n ".check.smt2" (question ^ "\n" ^ facts ^ "\n(check-sat)\n");
                    Z3.Solver.add solver
                      (Z3.AST.ASTVector.to_expr_list
                         (Z3.SMT.parse_smtlib2_string ctx (question ^ "\n" ^ facts) [] [] [] []));
                    let started = Common.Clock.now_ns () in
                    let answer = Z3.Solver.check solver [] in
                    refute_dump ~n ".result"
                      (sprintf "%s %s %.3f\n"
                         (Z3.Solver.string_of_status answer)
                         (match answer with
                          | Z3.Solver.UNKNOWN -> Z3.Solver.get_reason_unknown solver
                          | _ -> "-")
                         (Time_ns.Span.to_sec (Time_ns.diff (Common.Clock.now_ns ()) started)));
                    match answer with
                    | Z3.Solver.SATISFIABLE ->
                        Atomic.incr refutations_checked;
                        Common.PhaseTime.event_here "cvc5-refute/confirmed";
                        true
                    | _ ->
                        Common.PhaseTime.event_here "cvc5-refute/unconfirmed";
                        false
                  with e when not (Common.Timer.is_async e) ->
                    refute_dump ~n ".result" ("check-error " ^ Exn.to_string e ^ "\n");
                    Common.PhaseTime.event_here "cvc5-refute/check-error";
                    false))
          | _ -> false))
