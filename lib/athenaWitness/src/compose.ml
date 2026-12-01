(* What witness a result gets, decided from the property, the result and the
   transformation record's source map. No file is read or written here.

   What is produced, and why each refusal is one:
   - TRUE for unreach-call and no-overflow: an invariant set holding the loop
     invariants of the result's invariant lines at loop heads and the
     location invariants of those at other points, before the input
     statement each stands before (Invariants), when there are any (the
     location invariants only for unreach-call); for
     termination, the loop transition invariants of its transition
     lines and the loop invariants of its invariant lines; when there are
     none, an invariant set with no invariant. An empty set is a correct
     correctness witness (it claims nothing beyond the result); it is
     confirmed only when a validator proves the program on its own.
   - TRUE for the memory-safety sub-properties, valid-memcleanup and
     no-data-race: none. The SV-COMP 2027 rules require no correctness witness
     for them (valid-memsafety's is a demonstration of format 2.4).
   - FALSE for unreach-call, no-overflow, valid-deref and valid-free: a
     violation sequence ending in a segment holding one target waypoint, at
     the input statement whose evaluation directly contains the violation,
     after one segment per assumption waypoint of the result's state lines
     (the loop-head visits of one violating execution, in order). Such a
     sequence represents the executions that pass those visits with those
     values and reach the violation there, so it is correct whenever the
     execution the lines come from does.
   - FALSE of a program that creates threads (the result carries thread
     lines): a violation sequence of format 2.2, whatever the requested
     version, since only 2.2 names threads: one segment per move of the
     violating interleaving, then the target of the violating thread
     (Threads).  None when the lines cannot name the violating thread.
   - FALSE for valid-memtrack and valid-memcleanup: none, since those
     violations need format 2.3; for termination: none, since a
     non-termination witness needs a cycle the result does not carry.
   - FALSE for no-data-race: a violation sequence of format 2.2 like the one
     above, whose last segment holds two targets, the two conflicting
     accesses (Threads); none when the lines cannot name both.

   When the source map holds several targets for the property, the result
   says which one the violation is reached at only through the function its
   path ends in (the end line), when it has one: the targets in that
   function are preferred, and when there are none, the targets that call it
   (a path that ends inside a generated check function, such as an overflow
   check, ends at a call of that function, and the operation it checks is
   determined by its name), narrowed to those in the function the end line
   names as the helper's caller when it names one and some are, then to
   those after the path's last state, then to those on the caller's
   [target_line] when it gives one and some are. Among those left, the one at the smallest input
   position is taken: a witness at a target the violation is not reached at
   is merely not confirmed, which scores as no witness at all. *)

type request = {
  input_file : string;  (** the input file's name as the verifier was given it *)
  input_lines : string array;  (** the input file's text, line by line *)
  input_sha256 : string;
  record : Record.t;
  properties : Property.t list;  (** the property file's, in file order *)
  result : bool;
  violated : Property.kind option;  (** --violated *)
  data_model : Witness.data_model;
  producer : Witness.producer;
  format_version : string;
  uuid : string;
  creation_time : string;
  invariant_lines : Invariants.line list;  (** --invariants; empty without it *)
  target_line : int option;
      (** --target-line: among several candidate targets, those on this input
          line; the caller learnt it from a run that checked that line alone *)
}

type outcome =
  | Write of Witness.t
  | No_witness of string  (** why this result gets none *)
  | Invalid of string  (** the request is inconsistent *)

exception Stop of outcome

let invalid fmt = Printf.ksprintf (fun s -> raise (Stop (Invalid s))) fmt
let no_witness fmt = Printf.ksprintf (fun s -> raise (Stop (No_witness s))) fmt

let metadata r (p : Property.t) =
  {
    Witness.format_version = r.format_version;
    uuid = r.uuid;
    creation_time = r.creation_time;
    producer = r.producer;
    task =
      {
        input_files = [ r.input_file ];
        input_file_hashes = [ (r.input_file, r.input_sha256) ];
        specification = p.formula;
        data_model = r.data_model;
        language = "C";
      };
  }

let compare_position (a : Record.input_position) (b : Record.input_position) =
  compare (a.line, Option.value ~default:0 a.column) (b.line, Option.value ~default:0 b.column)

(* The distinct input positions of the source map's targets whose property
   satisfies [keep], with that property, smallest first. Several printed
   statements commonly come from one input statement; a target the
   transformation made, with no input position, cannot be written. *)
let targets r keep =
  List.filter_map
    (fun (s : Record.statement) ->
      match (s.role, s.input, s.property) with
      | Record.Target, Some pos, Some prop when keep prop -> Some (pos, prop)
      | _ -> None)
    r.record.source_map
  |> List.sort_uniq (fun (a, p) (b, q) ->
         match compare_position a b with 0 -> compare p q | c -> c)

(* As [targets], restricted to the calls of [f]. *)
let targets_calling r f keep =
  List.filter_map
    (fun (s : Record.statement) ->
      match (s.role, s.input, s.property, s.callee) with
      | Record.Target, Some pos, Some prop, Some g when keep prop && String.equal g f -> Some (pos, prop)
      | _ -> None)
    r.record.source_map
  |> List.sort_uniq (fun (a, p) (b, q) ->
         match compare_position a b with 0 -> compare p q | c -> c)

(* The one property a FALSE result is about: the file's single property, or
   for valid-memsafety the sub-property given by --violated or, without it,
   the one of the first memory-safety target in the source map. *)
let violated_property r note =
  match (r.properties, r.violated) with
  | [ p ], None -> p
  | [ p ], Some v ->
      if p.kind = v then p
      else invalid "--violated %s is not the property file's %s" (Property.name v) (Property.name p.kind)
  | ps, Some v -> (
      match List.find_opt (fun (p : Property.t) -> p.kind = v) ps with
      | Some p -> p
      | None -> invalid "--violated %s is not in the property file" (Property.name v))
  | ps, None -> (
      let names = List.map (fun (p : Property.t) -> Property.name p.kind) ps in
      match targets r (fun prop -> List.mem prop names) with
      | [] -> no_witness "no target of a memory-safety property in the source map, and no --violated"
      | (_, prop) :: rest ->
          let p = List.find (fun (p : Property.t) -> Property.name p.kind = prop) ps in
          note
            (Printf.sprintf "violated sub-property: %s (%s)" prop
               (if List.exists (fun (_, q) -> q <> prop) rest then "guessed: the first target of several properties"
                else "the only property with a target"));
          p)

(* Whether the input statement at [pos] is a for loop with an initialiser:
   the state before the statement, which an assumption waypoint there
   constrains, is then not the state at the loop's head. *)
let initialised_for lines (pos : Record.input_position) =
  let n = Array.length lines in
  if pos.line < 1 || pos.line > n then false
  else
    let text = lines.(pos.line - 1) in
    let from = match pos.column with Some c when c >= 1 && c <= String.length text -> c - 1 | _ -> 0 in
    let rest = String.trim (String.sub text from (String.length text - from)) in
    let is_ident c = c = '_' || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') in
    if String.length rest >= 3 && String.sub rest 0 3 = "for" && (String.length rest = 3 || not (is_ident rest.[3])) then
      let after = String.trim (String.sub rest 3 (String.length rest - 3)) in
      let after =
        if String.length after > 0 && after.[0] = '(' then String.trim (String.sub after 1 (String.length after - 1))
        else after
      in
      not (String.length after > 0 && after.[0] = ';')
    else false

(* Why no location invariant may stand at [pos], a position of the input
   that a location invariant would be written at, if there is a reason:
   - [pos] lies inside the parenthesised header of a for statement (its
     condition or its increment, which the transformation turns into
     statements of their own): CPAchecker 4.2.2 reads such a location as the
     start of the whole for statement, before its initialiser, so an
     invariant true before the increment is checked where the loop variable
     is not yet set;
   - the statement starting at [pos] calls a function (any identifier
     followed by an opening parenthesis, other than a keyword, up to the
     statement's end): CPAchecker 4.2.2 checks an invariant at a call
     statement also where the call returns, after the callee ran, so one
     true only before the call is refuted.
   A function's first statement is not refused: CPAchecker 4.2.2 confirms
   any location invariant there under unreach-call and refutes every
   non-trivial one under no-overflow, wherever it stands, while UAutomizer
   checks it correctly.
   The statement's text is scanned from [pos] to the first ';' or '{' at
   parenthesis depth 0, over at most 40 lines; string and character
   literals are skipped.  Dropping an invariant only weakens the witness. *)
let location_refusal lines (pos : Record.input_position) =
  let n = Array.length lines in
  if pos.line < 1 || pos.line > n then None
  else
    let col = match pos.column with Some c when c >= 1 -> c - 1 | _ -> 0 in
    let is_ident c =
      c = '_'
      || (c >= 'a' && c <= 'z')
      || (c >= 'A' && c <= 'Z')
      || (c >= '0' && c <= '9')
    in
    (* inside a for header: a "for (" before [pos] whose parenthesis is
       still open at [pos], looked for on [pos]'s line and the 5 before *)
    let in_for_header =
      let text = Buffer.create 256 in
      let first = max 1 (pos.line - 5) in
      for l = first to pos.line - 1 do
        Buffer.add_string text lines.(l - 1);
        Buffer.add_char text '\n'
      done;
      let cur = lines.(pos.line - 1) in
      Buffer.add_string text (String.sub cur 0 (min col (String.length cur)));
      let t = Buffer.contents text in
      let len = String.length t in
      (* the open parentheses at the end of [t], each with whether a "for"
         keyword precedes it *)
      let stack = ref [] in
      let i = ref 0 in
      while !i < len do
        let c = t.[!i] in
        if c = '"' || c = '\'' then (
          let q = c in
          incr i;
          while !i < len && t.[!i] <> q do
            if t.[!i] = '\\' then incr i;
            incr i
          done)
        else if c = '(' then (
          let j = ref (!i - 1) in
          while !j >= 0 && (t.[!j] = ' ' || t.[!j] = '\t' || t.[!j] = '\n') do
            decr j
          done;
          let is_for =
            !j >= 2
            && String.sub t (!j - 2) 3 = "for"
            && (!j - 3 < 0 || not (is_ident t.[!j - 3]))
          in
          stack := is_for :: !stack)
        else if c = ')' then stack := match !stack with _ :: r -> r | [] -> []
        else if c = ';' || c = '{' || c = '}' then
          if
            (* a statement boundary outside a for header closes nothing *)
            not (List.mem true !stack)
          then stack := [];
        incr i
      done;
      List.mem true !stack
    in
    if in_for_header then Some "inside a for statement's header"
    else
      let keywords =
        [
          "if";
          "while";
          "for";
          "switch";
          "return";
          "sizeof";
          "_Alignof";
          "__alignof__";
          "__extension__";
          "typeof";
          "__typeof__";
          "__builtin_offsetof";
          "_Generic";
          "do";
          "else";
          "case";
          "goto";
        ]
      in
      let rec scan l c depth word =
        if l > n || l >= pos.line + 40 then None
        else
          let text = lines.(l - 1) in
          if c >= String.length text then scan (l + 1) 0 depth word
          else
            let ch = text.[c] in
            if is_ident ch then scan l (c + 1) depth (word ^ String.make 1 ch)
            else
              let called =
                ch = '(' && word <> ""
                && (not (List.mem word keywords))
                && (not (ch >= '0' && ch <= '9'))
                && not (word.[0] >= '0' && word.[0] <= '9')
              in
              if called then Some (Printf.sprintf "the statement calls %s" word)
              else if ch = ' ' || ch = '\t' then
                (* "f (x)" is a call too: keep the word across blanks *)
                scan l (c + 1) depth word
              else if ch = '"' || ch = '\'' then
                let rec skip k =
                  if k >= String.length text then k
                  else if text.[k] = '\\' then skip (k + 2)
                  else if text.[k] = ch then k + 1
                  else skip (k + 1)
                in
                scan l (skip (c + 1)) depth ""
              else if ch = '(' then scan l (c + 1) (depth + 1) ""
              else if ch = ')' then scan l (c + 1) (max 0 (depth - 1)) ""
              else if (ch = ';' || ch = '{') && depth = 0 then None
              else scan l (c + 1) depth ""
      in
      scan pos.line col 0 ""

(* A FALSE result of termination: the stem's assumption waypoints (the first
   visit of each loop, as for a safety path) as follow segments, then one
   cycle segment per cycle line; when that cycle would be one waypoint [1],
   the branching forms of Branching instead.  A non-termination sequence needs a cycle
   segment, so without one there is no witness. *)
let non_termination r note p =
  let cycles =
    Invariants.cycle_waypoints r.record ~input_file:r.input_file
      ~initialised_for:(initialised_for r.input_lines)
      note r.invariant_lines
  in
  if cycles = [] then no_witness "a non-termination witness needs a cycle, which the result does not carry";
  let indexed =
    Invariants.path_waypoints_indexed r.record ~input_file:r.input_file
      ~initialised_for:(initialised_for r.input_lines)
      note r.invariant_lines
  in
  let stem = List.map snd indexed in
  let write stem cycles =
    Write [ Violation_sequence { metadata = metadata r p; segments = List.map (fun w -> [ w ]) (stem @ cycles) } ]
  in
  (* A cycle that is one waypoint [1] (the round written as any visit of one
     place) is what CPAchecker 4.2.2 can never confirm (Branching): the
     round as a branching waypoint without a stem when the program's loops
     allow it, else the stem's loop evaluations as branching waypoints. *)
  let single_one =
    match cycles with [ { Witness.constraint_ = Some { value = "1"; _ }; _ } ] -> true | _ -> false
  in
  match
    if single_one then
      Branching.stemless r.record ~input_file:r.input_file ~input_lines:r.input_lines note r.invariant_lines
    else None
  with
  | Some cycle ->
      note (Printf.sprintf "0 waypoints in the stem and %d cycle segments" (List.length cycle));
      write [] cycle
  | None when single_one -> (
      match Branching.stem r.record ~input_file:r.input_file ~input_lines:r.input_lines note r.invariant_lines with
      | [], _ ->
          note (Printf.sprintf "%d assumption waypoints in the stem and %d cycle segments" (List.length stem) (List.length cycles));
          write stem cycles
      | branches, handled ->
          let kept =
            List.filter
              (fun (_, (w : Witness.waypoint)) ->
                not (List.exists (fun (l, c) -> w.wp_location.line = l && w.wp_location.column = Some c) handled))
              indexed
          in
          let stem = List.map snd (List.stable_sort (fun (i, _) (j, _) -> compare i j) (kept @ branches)) in
          note
            (Printf.sprintf "%d waypoints in the stem (%d branching) and %d cycle segments" (List.length stem)
               (List.length branches) (List.length cycles));
          write stem cycles)
  | None ->
      note (Printf.sprintf "%d assumption waypoints in the stem and %d cycle segments" (List.length stem) (List.length cycles));
      write stem cycles

(* A FALSE result of a program that creates threads (Threads). *)
let concurrent_violation r note (p : Property.t) =
  let name = Property.name p.kind in
  let targets = List.map fst (targets r (String.equal name)) in
  match
    Threads.segments ~race:(p.kind = No_data_race) r.record
      ~input_file:r.input_file ~input_lines:r.input_lines ~targets note
      r.invariant_lines
  with
  | Error why -> no_witness "%s" why
  | Ok segments ->
      Write [ Violation_sequence { metadata = { (metadata r p) with format_version = "2.2" }; segments } ]

let violation r note =
  let p = violated_property r note in
  (match p.kind with
  | Unreach_call "reach_error" | No_overflow | Valid_deref | Valid_free -> ()
  | Unreach_call f ->
      no_witness "the source map marks calls of reach_error only, and the property is about %s" f
  | Valid_memtrack | Valid_memcleanup ->
      no_witness "a %s violation witness needs format 2.3" (Property.name p.kind)
  | Termination -> ()
  | No_data_race ->
      if not (Threads.concurrent r.invariant_lines) then
        no_witness "no thread lines: the violating interleaving is not known");
  if p.kind = Termination then non_termination r note p
  else if Threads.concurrent r.invariant_lines then concurrent_violation r note p
  else
  let name = Property.name p.kind in
  let candidates =
    let all = targets r (String.equal name) in
    match Invariants.end_function r.invariant_lines with
    | None -> all
    | Some f -> (
        match List.filter (fun ((pos : Record.input_position), _) -> pos.func = Some f) all with
        | [] -> (
            (* The path ends inside a generated check function (an overflow
               check): the violation is at a call of it. *)
              match targets_calling r f (String.equal name) with
              | [] ->
                  note (Printf.sprintf "no target in %s, where the path ends" f);
                  all
              | calling -> (
                  note
                    (Printf.sprintf
                       "%d of %d targets call %s, where the path ends"
                       (List.length calling) (List.length all) f);
                  (* The path's chain of calls names the function the helper
                   was called from: keep the calls in it, unless none is. *)
                  match Invariants.end_caller r.invariant_lines with
                  | None -> calling
                  | Some g -> (
                      match
                        List.filter
                          (fun ((pos : Record.input_position), _) ->
                            pos.func = Some g)
                          calling
                      with
                      | [] ->
                          note
                            (Printf.sprintf
                               "no call of %s in %s, its caller on the path" f g);
                          calling
                      | from_caller ->
                          if List.length from_caller < List.length calling then
                            note
                              (Printf.sprintf
                                 "%d of them in %s, the caller on the path"
                                 (List.length from_caller) g);
                          from_caller)))
          | inside ->
              if List.length inside < List.length all then
                note
                  (Printf.sprintf "%d of %d targets in %s, where the path ends"
                     (List.length inside) (List.length all) f);
              inside)
    in
    (* Several candidates: the error is reached after the path's last state
       without passing another loop head, so a candidate in that loop's
       function at or after it in the text is preferred, the nearest first.
       On forester-heap/dll-sorted-1 the path's last state is the second
       traversal loop, whose body holds the violated assertion; the first
       candidate in the text, a null check of a block from an allocator that
       never returns null, is unreachable and both validators rejected it. *)
    let candidates =
      match (candidates, Invariants.last_state_position r.record r.invariant_lines) with
      | _ :: _ :: _, Some (last : Record.input_position) -> (
          match
            List.filter
              (fun ((pos : Record.input_position), _) ->
                pos.func = last.func && compare_position pos last >= 0)
              candidates
          with
          | [] -> candidates
          | after ->
              note
                (Printf.sprintf
                   "%d of %d targets at or after line %d, the path's last state"
                   (List.length after) (List.length candidates) last.line);
              after)
      | _ -> candidates
    in
    (* A target line the caller determined (a run that checked only that
       line's operations and found a violation) decides among several. *)
    let candidates =
      match (candidates, r.target_line) with
      | _ :: _ :: _, Some l -> (
          match
            List.filter
              (fun ((pos : Record.input_position), _) -> pos.line = l)
              candidates
          with
          | [] ->
              note (Printf.sprintf "no target on line %d, the given target line" l);
              candidates
          | on_line ->
              note
                (Printf.sprintf "%d of %d targets on line %d, the given target line"
                   (List.length on_line) (List.length candidates) l);
              on_line)
      | _ -> candidates
    in
    let pos =
      match candidates with
      | [] -> no_witness "no target of %s in the source map" name
      | [ (pos, _) ] -> pos
      | (pos, _) :: rest ->
          (* the lines, in the order given, without repeats: a caller reads
             them to find which line the violation is at *)
          let lines =
            List.fold_left
              (fun acc ((p : Record.input_position), _) ->
                if List.mem p.line acc then acc else acc @ [ p.line ])
              [] candidates
          in
          note
            (Printf.sprintf
               "guessed the target: %d candidates for %s on lines %s, took the \
                first (line %d)"
               (1 + List.length rest)
               name
               (String.concat ", " (List.map string_of_int lines))
               pos.line);
          pos
    in
    let location =
      {
        Witness.file_name = r.input_file;
        line = pos.line;
        column = pos.column;
        function_ = pos.func;
      }
    in
    let target =
      {
        Witness.wp_type = Target;
        action = Follow;
        wp_location = location;
        constraint_ = None;
        thread_id = None;
      }
    in
    let path =
      Invariants.path_waypoints r.record ~input_file:r.input_file
        ~initialised_for:(initialised_for r.input_lines)
        note r.invariant_lines
      |> List.map (fun w -> [ w ])
    in
    if path <> [] then
      note
        (Printf.sprintf "%d assumption waypoints from the path"
           (List.length path));
    Write
      [
        Violation_sequence
          { metadata = metadata r p; segments = path @ [ [ target ] ] };
      ]

let correctness r note =
  if r.violated <> None then invalid "--violated is for --result false";
  match r.properties with
  | [ ({ kind = Unreach_call _ | No_overflow; _ } as p) ] when Threads.concurrent r.invariant_lines ->
      let dropped = ref [] in
      let invariants, statements =
        Threads.invariants r.record ~input_file:r.input_file
          (fun why -> if not (List.mem why !dropped) then dropped := why :: !dropped)
          r.invariant_lines
      in
      List.iter (fun why -> note ("dropped: " ^ why)) (List.rev !dropped);
      note
        (Printf.sprintf "%d location invariants at %d input statements a thread line starts" (List.length invariants)
           statements);
      Write [ Invariant_set { metadata = metadata r p; invariants } ]
  | [ ({ kind = Unreach_call _ | No_overflow; _ } as p) ] ->
      let dropped = ref [] in
      let invariants =
        Invariants.to_witness r.record ~input_file:r.input_file
          (fun why -> if not (List.mem why !dropped) then dropped := why :: !dropped)
          r.invariant_lines
      in
      let locations =
        Invariants.location_invariants r.record ~input_file:r.input_file
          ~refusal:(location_refusal r.input_lines)
          (fun why -> if not (List.mem why !dropped) then dropped := why :: !dropped)
          r.invariant_lines
      in
      (* Under no-overflow the location invariants are left out: CPAchecker
         4.2.2's no-overflow validation refutes every non-trivial one
         ("invalid invariant"), even [i < n] in the body of [while (i < n)],
         and confirms the same witness without them.  Leaving an invariant
         out only weakens the witness. *)
      let locations =
        match (p.kind, locations) with
        | No_overflow, _ :: _ ->
            note (Printf.sprintf "%d location invariants left out under no-overflow" (List.length locations));
            []
        | _ -> locations
      in
      List.iter (fun why -> note ("dropped: " ^ why)) (List.rev !dropped);
      if r.invariant_lines <> [] then
        note
          (Printf.sprintf "%d loop invariants and %d location invariants from %d lines" (List.length invariants)
             (List.length locations) (List.length r.invariant_lines));
      Write [ Invariant_set { metadata = metadata r p; invariants = invariants @ locations } ]
  | [ ({ kind = Termination; _ } as p) ] ->
      let dropped = ref [] in
      let note_drop why = if not (List.mem why !dropped) then dropped := why :: !dropped in
      let transitions =
        Invariants.to_witness ~kind:Transition r.record ~input_file:r.input_file note_drop r.invariant_lines
      in
      let invariants = Invariants.to_witness r.record ~input_file:r.input_file note_drop r.invariant_lines in
      List.iter (fun why -> note ("dropped: " ^ why)) (List.rev !dropped);
      if r.invariant_lines <> [] then
        note
          (Printf.sprintf "%d loop transition invariants and %d loop invariants from %d lines"
             (List.length transitions) (List.length invariants) (List.length r.invariant_lines));
      (* With a transition invariant, the loop invariants are left out: CPAchecker
         4.2.2's termination validator checks them as supporting invariants in an
         analysis that fails ("Please specify a program to analyze") whenever one
         is present, even a trivially true one, and the transition invariant
         alone was confirmed.  A loop invariant is not needed to show
         termination. *)
      let invariants =
        if transitions <> [] && invariants <> [] then (
          note (Printf.sprintf "%d loop invariants left out beside the transition invariants" (List.length invariants));
          [])
        else invariants
      in
      Write [ Invariant_set { metadata = metadata r p; invariants = transitions @ invariants } ]
  | [ { kind = Valid_memcleanup | No_data_race; _ } as p ] ->
      no_witness "SV-COMP requires no correctness witness for %s" (Property.name p.kind)
  | _ -> no_witness "SV-COMP requires no correctness witness for valid-memsafety"

(* The outcome, and the notes for stderr (what was chosen without the result
   saying so), in the order they were made; the notes stand whatever the
   outcome. *)
let compose r =
  let notes = ref [] in
  let note n = notes := n :: !notes in
  let outcome = try if r.result then correctness r note else violation r note with Stop o -> o in
  (outcome, List.rev !notes)
