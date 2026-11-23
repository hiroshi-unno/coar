(* The witnesses of a program that creates threads: the location invariants
   of a TRUE result ([invariants], at the end), and the violation sequence of
   a FALSE result (format 2.2), from the thread lines of one violating interleaving
   (Invariants): which thread created which, which statement each thread had
   reached when another took over, and which thread reached the violation.

   The format orders the evaluations of different threads only by its
   segments: everything matched in one segment comes before everything in the
   next.  So each line becomes a segment of its own, in the order of the
   lines, and the sequence represents the executions that make the same moves
   in the same order, the interleaving the lines come from among them:
   - a create line: a function_enter waypoint of the creating thread at the
     closing parenthesis of its pthread_create call, which also registers the
     created thread: the k-th such waypoint of the witness names it thread k;
   - a step line: an assumption waypoint of that thread, constraint 1, at the
     input statement whose first evaluation the instruction is, when it is
     one: the waypoint is passed when that thread reaches the sequence point
     before the statement, which is where the thread stood;
   - the error line: the target waypoint, of that thread, at the call of
     reach_error.

   A step line gives no waypoint when the thread is not known to stand at the
   sequence point before a statement of the input:
   - when one of the instructions it ran just before belongs to the same
     input statement (several shared accesses in one statement, such as
     [x = x + 1], or a statement the transformation split in several): the
     thread stands inside the statement, which the format cannot name;
   - when the statement is a loop, or the controlling expression of one (the
     transformation writes a loop's condition as a branch with the loop's
     input position): the sequence point before a loop statement is passed
     once, before its first iteration, not at each evaluation of its
     condition;
   - when the statement is not one of the input's (the transformation made
     it, or the location maps to no statement).
   Leaving a waypoint out keeps the interleaving represented, provided each
   waypoint left in is still met at the moment the interleaving meets it: a
   waypoint matches the FIRST evaluation of its location by its thread once
   its segment is current.  That holds when the thread passes no sequence
   point before the same statement between the previous segment and the step
   (an assumption, not checked here: a thread holding the atomic region, or
   making a step that commutes with the others, makes it without a step line
   of its own). *)

(* The statement of the transformation's output that holds the output
   location [loc]: the one starting last at or before it, in output order. *)
let statement_at (record : Record.t) loc =
  List.fold_left
    (fun acc (s : Record.statement) -> if compare (s.output_line, s.output_column) loc <= 0 then Some s else acc)
    None record.source_map

(* The input positions of the input's loop statements: those a loop head of
   the output comes from. *)
let loop_positions (record : Record.t) =
  List.filter_map
    (fun (s : Record.statement) -> match (s.role, s.input) with Record.Loop_head, Some p -> Some p | _ -> None)
    record.source_map

(* The position of the closing parenthesis of the first call of
   pthread_create at or after [pos] in [lines]: the location of a
   function_enter waypoint on that call.  Comments and string and character
   literals are passed over; [None] when no such call closes within 64
   lines. *)
let create_paren lines (pos : Record.input_position) =
  let n = Array.length lines in
  let name = "pthread_create" in
  let is_ident c = c = '_' || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') in
  (* the characters from [pos] on, each with its line and column *)
  let chars =
    let acc = ref [] in
    for l = pos.line to min n (pos.line + 63) do
      let text = lines.(l - 1) in
      let from = if l = pos.line then max 0 (Option.value ~default:1 pos.column - 1) else 0 in
      for c = from to String.length text - 1 do
        acc := (text.[c], l, c + 1) :: !acc
      done;
      acc := ('\n', l, String.length text + 1) :: !acc
    done;
    Array.of_list (List.rev !acc)
  in
  let len = Array.length chars in
  let ch i = if i < len then (let c, _, _ = chars.(i) in c) else '\000' in
  (* the index after a comment or literal starting at [i], or [i] *)
  let skip_lexeme i =
    match (ch i, ch (i + 1)) with
    | '/', '*' ->
        let rec go j = if j >= len then j else if ch j = '*' && ch (j + 1) = '/' then j + 2 else go (j + 1) in
        go (i + 2)
    | '/', '/' ->
        let rec go j = if j >= len || ch j = '\n' then j else go (j + 1) in
        go (i + 2)
    | (('"' | '\'') as q), _ ->
        let rec go j = if j >= len then j else if ch j = '\\' then go (j + 2) else if ch j = q then j + 1 else go (j + 1) in
        go (i + 1)
    | _ -> i
  in
  let matches i =
    let k = String.length name in
    i + k <= len
    && (i = 0 || not (is_ident (ch (i - 1))))
    && (let ok = ref true in
        String.iteri (fun j c -> if ch (i + j) <> c then ok := false) name;
        !ok)
    && not (is_ident (ch (i + k)))
  in
  let rec find i =
    if i >= len then None
    else
      let j = skip_lexeme i in
      if j > i then find j else if matches i then Some (i + String.length name) else find (i + 1)
  in
  let rec open_paren i =
    if i >= len then None
    else match ch i with ' ' | '\t' | '\n' | '\r' -> open_paren (i + 1) | '(' -> Some (i + 1) | _ -> None
  in
  let rec close i depth =
    if i >= len then None
    else
      let j = skip_lexeme i in
      if j > i then close j depth
      else
        match ch i with
        | '(' -> close (i + 1) (depth + 1)
        | ')' ->
            if depth = 0 then
              let _, l, c = chars.(i) in
              Some (l, c)
            else close (i + 1) (depth - 1)
        | _ -> close (i + 1) depth
  in
  Option.bind (find 0) (fun i -> Option.bind (open_paren i) (fun i -> close i 0))

(* The segments of the violation sequence, or [Error reason] when the lines
   cannot give one: a thread that the witness would have to name before its
   creating call has a waypoint, or a violating thread not named at all.
   [targets] are the input positions of the source map's targets of the
   property, for when the error line gives no location that maps to one. *)
let segments ?(race = false) (record : Record.t) ~input_file ~input_lines
    ~targets note (lines : Invariants.line list) =
  let loops = loop_positions record in
  let input_at loc = Option.bind (statement_at record loc) (fun (s : Record.statement) -> s.input) in
  let location (pos : Record.input_position) =
    { Witness.file_name = input_file; line = pos.line; column = pos.column; function_ = pos.func }
  in
  let ids = Hashtbl.create 8 in
  Hashtbl.replace ids 0 0;
  let next = ref 1 in
  let id k = Hashtbl.find_opt ids k in
  let waypoint wp_type ?constraint_ thread pos =
    { Witness.wp_type; action = Follow; wp_location = location pos; constraint_; thread_id = Some thread }
  in
  let left_out = ref 0 in
  let step thread loc before =
    match statement_at record loc with
    | None | Some { input = None; _ } ->
        incr left_out;
        None
    | Some ({ input = Some pos; _ } as s) ->
        if s.role = Record.Loop_head || List.mem pos loops then (
          incr left_out;
          None)
        else if List.exists (fun b -> input_at b = Some pos) before then (
          incr left_out;
          None)
        else
          Some (waypoint Assumption ~constraint_:{ Witness.value = "1"; format = Some C_expression } thread pos)
  in
  (* the function_enter waypoint by which [thread] creates [child] at the
     pthread_create call at [loc], registering [child] *)
  let register thread child loc =
    match id thread with
    | None -> Error (Printf.sprintf "thread %d creates thread %d before its own creation is known" thread child)
    | Some w -> (
        match Option.bind (input_at loc) (create_paren input_lines) with
        | None -> Error (Printf.sprintf "no pthread_create call found at the statement of output line %d" (fst loc))
        | Some (line, column) ->
            Hashtbl.replace ids child !next;
            incr next;
            Ok (waypoint Function_enter w { Record.line; column = Some column; func = Option.bind (input_at loc) (fun p -> p.func) }))
  in
  let rec go acc = function
    | [] -> Ok (List.rev acc, None)
    | Invariants.Thread_create { thread; child; loc } :: rest -> (
        match register thread child loc with Error e -> Error e | Ok wp -> go (wp :: acc) rest)
    | Invariants.Thread_step { thread; loc; before } :: rest -> (
        match id thread with
        | None -> go acc rest
        | Some w -> (
            match step w loc before with
            | Some wp -> (
                (* the same thread at the same statement again, with no
                   other waypoint between, says nothing new *)
                match acc with
                | prev :: _ when prev.Witness.thread_id = wp.thread_id && prev.wp_location = wp.wp_location -> go acc rest
                | _ -> go (wp :: acc) rest)
            | None -> go acc rest))
    | Invariants.Thread_error { thread; loc } :: _ -> (
        match id thread with
        | None -> Error (Printf.sprintf "the violating thread %d is not registered by the witness" thread)
        | Some w ->
            let at_target =
              Option.bind loc (fun loc ->
                  match statement_at record loc with
                  | Some { role = Record.Target; input = Some pos; _ } -> Some pos
                  | _ -> None)
            in
            let pos =
              match (at_target, targets) with
              | Some pos, _ -> Some pos
              | None, [ pos ] -> Some pos
              | None, pos :: rest ->
                  note
                    (Printf.sprintf "guessed the target: %d candidates, took the first (line %d)"
                       (1 + List.length rest) pos.Record.line);
                  Some pos
              | None, [] -> None
            in
            Ok (List.rev acc, Option.map (fun pos -> waypoint Target w pos) pos))
    | _ :: rest -> go acc rest
  in
  (* Without an error line (a result without a path, or one whose violating
     thread is not known): the target is the first of [targets] that the
     calls of reach_error of some threads (the thread lines) stand at, and
     the violating thread the first of those threads.  It is registered,
     when the path has not done it, by the chain of pthread_create calls
     from main to it, which every execution that creates it makes; so
     the sequence represents every execution in which that thread reaches
     that target, and is right when the violation is reached there by it,
     which is certain when it is the only thread that can call reach_error
     there. *)
  let decls =
    List.filter_map
      (function Invariants.Thread_decl { thread; errors; created } -> Some (thread, errors, created) | _ -> None)
      lines
  in
  let by_threads path =
    let at_target (e : int * int) pos =
      match statement_at record e with Some { role = Record.Target; input = Some p; _ } -> p = pos | _ -> false
    in
    match
      List.find_map
        (fun pos ->
          match List.filter (fun (_, errors, _) -> List.exists (fun e -> at_target e pos) errors) decls with
          | [] -> None
          | ds -> Some (pos, List.map (fun (k, _, _) -> k) ds))
        targets
    with
    | None -> Error "the lines name no violating thread, and no thread calls reach_error at a target"
    | Some (pos, k :: others) -> (
        if others <> [] then
          note (Printf.sprintf "guessed the violating thread: %d threads call reach_error at line %d, took thread %d"
                  (1 + List.length others) pos.Record.line k);
        let rec chain k acc =
          if k = 0 || id k <> None then Ok acc
          else
            match List.find_opt (fun (j, _, _) -> j = k) decls with
            | Some (_, _, Some (c, loc)) -> chain c ((c, k, loc) :: acc)
            | _ -> Error (Printf.sprintf "how thread %d is created is not known" k)
        in
        match chain k [] with
        | Error e -> Error e
        | Ok links ->
            let rec registered acc = function
              | [] -> Ok (List.rev acc)
              | (c, k, loc) :: rest -> ( match register c k loc with Error e -> Error e | Ok wp -> registered (wp :: acc) rest)
            in
            Result.map
              (fun regs ->
                note (Printf.sprintf "the violating thread from the thread lines (no error line): thread %d" k);
                (path @ regs, waypoint Target (Option.get (id k)) pos))
              (registered [] links))
    | Some (_, []) -> assert false
  in
  (* A data race (when [race]).  Each access of a location two threads may
     share is two atomic regions in the output, all of whose statements map
     to the access's input statement: the first checks the location against
     the other threads' pending accesses (a call of reach_error, a target,
     on a conflict) and marks the access pending, the second makes it.  So
     at the violation one thread [e] stands before the check that found the
     race, and another stands between the two regions of an access, past its
     check: the race is between those two accesses.  Each thread's position
     is its position line, when there are any, else that of its last step
     line; most recently moved first. *)
  let last_steps =
    let steps =
      List.fold_left
        (fun acc -> function
          | Invariants.Thread_step { thread; loc; _ } ->
              (thread, loc) :: List.remove_assoc thread acc
          | _ -> acc)
        [] lines
    in
    match
      List.filter_map
        (function
          | Invariants.Thread_at { thread; loc } -> Some (thread, loc)
          | _ -> None)
        lines
    with
    | [] -> steps
    | at ->
        let rank k =
          let rec go i = function
            | [] -> max_int
            | (j, _) :: rest -> if j = k then i else go (i + 1) rest
          in
          go 0 steps
        in
        List.stable_sort (fun (a, _) (b, _) -> compare (rank a) (rank b)) at
  in
  (* the input statement of [loc], when a target that maps to it lies after
     [loc] ([`Before]) or before it ([`Past]) in the same output function *)
  let access side loc =
    match statement_at record loc with
    | Some ({ input = Some pos; _ } as at)
      when List.exists
             (fun (s : Record.statement) ->
               s.role = Record.Target && s.input = Some pos
               && s.output_func = at.output_func
               &&
               let c = compare (s.output_line, s.output_column) loc in
               match side with `Before -> c >= 0 | `Past -> c < 0)
             record.source_map ->
        Some pos
    | _ -> None
  in
  (* without an error line: the thread that moved last among those standing
     before a check and not past one of the same statement *)
  let race_first path =
    match
      List.find_map
        (fun (k, loc) ->
          match (id k, access `Before loc, access `Past loc) with
          | Some w, Some pos, None -> Some (k, w, pos)
          | _ -> None)
        last_steps
    with
    | None -> Error "no thread stands before the check of an access"
    | Some (k, w, pos) ->
        note
          (Printf.sprintf
             "the violating thread from its position (no error line): thread %d"
             k);
        Ok (path, waypoint Target w pos)
  in
  let pending e =
    List.filter_map
      (fun (k, loc) ->
        if k = e then None
        else
          match (id k, access `Past loc) with
          | Some w, Some pos -> Some (w, pos)
          | _ -> None)
      last_steps
  in
  match
    match go [] lines with
    | Error e -> Error e
    | Ok (path, None) -> if race then race_first path else by_threads path
    | Ok (path, Some target) -> Ok (path, target)
  with
  | Error e -> Error e
  | Ok (path, target) when race -> (
      let e = target.Witness.thread_id in
      let ks =
        List.filter_map
          (fun (k, _) -> if id k = e then Some k else None)
          last_steps
      in
      match pending (match ks with k :: _ -> k | [] -> -1) with
      | [] ->
          Error
            "no other thread stands with an access pending: the race's second \
             access is not known"
      | (w, pos) :: others ->
          if others <> [] then
            note
              (Printf.sprintf
                 "guessed the other access: %d threads have one pending, took \
                  thread %d's at line %d"
                 (1 + List.length others)
                 w pos.Record.line);
          let other = waypoint Target w pos in
          (* a thread's arrival at its own access is what its target says:
             the last waypoint of each racing thread is dropped when it is at
             that access *)
          let drop (t : Witness.waypoint) path =
            let rec go seen = function
              | [] -> []
              | wp :: rest when (not seen) && wp.Witness.thread_id = t.thread_id
                ->
                  if wp.wp_location = t.wp_location then go true rest
                  else wp :: go true rest
              | wp :: rest -> wp :: go seen rest
            in
            List.rev (go false (List.rev path))
          in
          let path = drop other (drop target path) in
          if !left_out > 0 then
            note (Printf.sprintf "%d thread steps give no waypoint" !left_out);
          note
            (Printf.sprintf
               "%d waypoints from the interleaving, %d threads registered, the \
                race between threads %d and %d"
               (List.length path) (!next - 1)
               (Option.value ~default:(-1) e)
               w);
          Ok (List.map (fun w -> [ w ]) path @ [ [ target; other ] ]))
  | Ok (path, target) ->
      (* the violating thread's arrival at the target statement is what
         the target already says *)
      let path =
        match List.rev path with
        | last :: before when last.Witness.thread_id = target.thread_id && last.wp_location = target.wp_location ->
            List.rev before
        | _ -> path
      in
      if !left_out > 0 then note (Printf.sprintf "%d thread steps give no waypoint" !left_out);
      note
        (Printf.sprintf "%d waypoints from the interleaving, %d threads registered" (List.length path) (!next - 1));
      Ok (List.map (fun w -> [ w ]) path @ [ [ target ] ])

(* The location invariants of a TRUE result of a program that creates
   threads (format 2.1), from the thread-invariant lines: one per input
   statement that some line's instruction is the first evaluation of, by
   the rules a step line follows (not inside a statement, not a loop or its
   condition, a statement of the input).  The evaluation point of a location
   invariant is the sequence point before the statement, whichever thread
   reaches it; a thread standing there next makes the line's instruction's
   access with the same globals, since what it does before is local, so
   what the line says of those globals holds there.  Every line whose
   instruction is a first evaluation of the statement is one way a thread
   reaches it (another thread, or another copy of an inlined function), so
   the invariant is the disjunction of theirs, and there is none when one of
   them says nothing (skipped, or no conjunct written in C).  The globals a
   line names are those no other thread writes unordered with that point
   (Cinvariant), so evaluating the invariant there adds no data race.  An
   instruction that lies inside a statement gives no evidence about the
   statement's start, so its line is left out rather than counted as a way
   of reaching it; the statement's first evaluation in the same copy has
   its own line.  Assumed, not checked: the copies of one input statement
   agree on which of their instructions is the first evaluation.  Returns
   the invariants and the number of statements considered; the conjuncts
   left out go to [note]. *)
let invariants (record : Record.t) ~input_file note (lines : Invariants.line list) =
  let loops = loop_positions record in
  let input_at loc = Option.bind (statement_at record loc) (fun (s : Record.statement) -> s.input) in
  let firsts =
    List.filter_map
      (function
        | Invariants.Thread_invariant { loc; before; inv; _ } -> (
            match statement_at record loc with
            | Some ({ input = Some pos; _ } as s)
              when s.role <> Record.Loop_head
                   && (not (List.mem pos loops))
                   && not (List.exists (fun b -> input_at b = Some pos) before) ->
                Some (pos, (loc, inv))
            | _ -> None)
        | _ -> None)
      lines
  in
  let positions = List.sort_uniq compare (List.map fst firsts) in
  let result =
    List.filter_map
      (fun (pos : Record.input_position) ->
        let parts =
          List.map
            (fun (_, (loc, inv)) ->
              match inv with
              | Error _ -> None
              | Ok (vars, expr) ->
                  Invariants.c_of_line record note
                    (Invariants.Line { kind = Invariant; place = Loop loc; func = ""; vars; expr }))
            (List.filter (fun (p, _) -> p = pos) firsts)
        in
        if List.exists Option.is_none parts then None
        else
          let parts = List.sort_uniq compare (List.map Option.get parts) in
          Some
            {
              Witness.inv_type = Location_invariant;
              inv_location = { file_name = input_file; line = pos.line; column = pos.column; function_ = pos.func };
              inv_value = (match parts with [ c ] -> c | cs -> String.concat " || " (List.map (fun c -> "(" ^ c ^ ")") cs));
              inv_format = C_expression;
            })
      positions
  in
  (result, List.length positions)

(* Whether [lines] are those of a program that creates threads. *)
let concurrent (lines : Invariants.line list) =
  List.exists
    (function
      | Invariants.Thread_create _ | Thread_step _ | Thread_error _
      | Thread_at _ | Thread_decl _ | Thread_invariant _ ->
          true
      | _ -> false)
    lines
