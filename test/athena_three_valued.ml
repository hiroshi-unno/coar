(* Athena's three-valued verdict for undefined behaviour
   ([undefined_behaviour] [Three_valued]), without running anything:

   - [Athena.Pipeline.three_valued_verdict] on every pair of the two runs'
     states (still going, YES, NO, anything else): the verdict of each pair
     against the table it implements (a YES with undefined behaviour read as
     anything at all is a YES; a NO with it read as stopping is a NO; NO and
     YES are UB-DEPENDENT; YES and NO are a contradiction; two other ends are
     undecided; anything with a run still going that the run could change is
     a wait);
   - that a decided verdict never changes when a run still going ends, with
     any answer: the driver stops the other run as soon as a verdict is
     decided, so a verdict that a later answer could overturn would be
     wrong;
   - [Athena.Pipeline.ub_reading_override]: it states the reading once,
     whatever the members before it said;
   - the configurations [Athena.Config.reading] refuses with [Three_valued]
     (the llvm2lts route) and those it accepts ([Arbitrary_value] overflow
     among them);
   - [Athena.Pipeline.run_overrides]: the angelic value choice in the run
     with undefined behaviour read as stopping under [Arbitrary_value] only;
   - the same for [progress_rule]: read with [Is_violation] or [Three_valued]
     on the direct route only;
   - [run_overrides ~witness]: both runs print their certificates and only
     the run reading undefined behaviour as anything labels its guards;
   - [verdict_line], [after_verdict_lines] and [ub_events_reached] on a
     run's output with certificate lines after the verdict, and without,
     MuVal's own [error-reached] line among them (one site, not repeated);
   - [input_position]: a prepared program's position mapped to the input
     statement holding it through the rewriting's source map.

   One line per case, then the count; exits 1 when a case differs.
   Run with ./_build/default/test/athena_three_valued.exe *)
open Core
open Athena.Pipeline

let side_name = function
  | None -> "running"
  | Some Side_yes -> "YES"
  | Some Side_no -> "NO"
  | Some Side_other -> "other"

let verdict_name = function
  | Error _ -> "contradiction"
  | Ok None -> "wait"
  | Ok (Some Robust_yes) -> "YES"
  | Ok (Some Robust_no) -> "NO"
  | Ok (Some Ub_dependent) -> "UB-DEPENDENT"
  | Ok (Some Undecided) -> "MAYBE"

let sides = [ None; Some Side_yes; Some Side_no; Some Side_other ]

(* the table, written out independently of the function's match:
   (chaos, stop) -> verdict *)
let expected chaos stop =
  match (side_name chaos, side_name stop) with
  | "YES", "NO" -> "contradiction"
  | "YES", _ -> "YES"
  | _, "NO" -> "NO"
  | "NO", "YES" -> "UB-DEPENDENT"
  | ("NO" | "other"), ("YES" | "other") -> "MAYBE"
  | _ -> "wait"

let () =
  let bad = ref 0 and cases = ref 0 in
  let check what ok detail =
    incr cases;
    if not ok then incr bad;
    printf "%s\t%s\t%s\n" (if ok then "ok" else "WRONG") what detail
  in
  (* the table *)
  List.iter sides ~f:(fun chaos ->
      List.iter sides ~f:(fun stop ->
          let got = verdict_name (three_valued_verdict ~chaos ~stop) in
          let want = expected chaos stop in
          check
            (sprintf "verdict chaos=%s stop=%s" (side_name chaos) (side_name stop))
            (String.equal got want)
            (sprintf "want %s, got %s" want got)));
  (* a decided verdict is final: every way the running sides can end keeps it *)
  List.iter sides ~f:(fun chaos ->
      List.iter sides ~f:(fun stop ->
          match three_valued_verdict ~chaos ~stop with
          | Ok (Some v) ->
              let ends side =
                match side with
                | None -> List.filter_opt sides |> List.map ~f:Option.some
                | Some _ -> [ side ]
              in
              List.iter (ends chaos) ~f:(fun chaos' ->
                  List.iter (ends stop) ~f:(fun stop' ->
                      let later = three_valued_verdict ~chaos:chaos' ~stop:stop' in
                      let ok =
                        match later with
                        | Ok (Some v') -> Stdlib.( = ) v v'
                        | Error _ ->
                            (* a contradiction surfaces only if the run that
                               decided is still read; the driver stops the
                               other run then, so it is not a change of
                               verdict *)
                            true
                        | Ok None -> false
                      in
                      check
                        (sprintf "final chaos=%s stop=%s then chaos=%s stop=%s"
                           (side_name chaos) (side_name stop) (side_name chaos')
                           (side_name stop'))
                        ok
                        (sprintf "%s then %s"
                           (verdict_name (Ok (Some v)))
                           (verdict_name later))))
          | Ok None | Error _ -> ()));
  (* the override states the reading once *)
  let o =
    ub_reading_override "Literal_c"
      [ ("ub_reading", `List [ `String "Stop_path" ]); ("float_reading", `List [ `String "Havoc" ]) ]
  in
  check "override replaces"
    (List.count o ~f:(fun (k, _) -> String.equal k "ub_reading") = 1
    && List.exists o ~f:(fun (k, v) ->
           String.equal k "ub_reading"
           && Yojson.Safe.equal v (`List [ `String "Literal_c" ]))
    && List.exists o ~f:(fun (k, _) -> String.equal k "float_reading"))
    (Yojson.Safe.to_string (`Assoc o));
  (* the per-run members: the angelic choice in the stop run under
     Arbitrary_value only, the reading once in each *)
  List.iter
    [ (true, "Stop_path", true); (true, "Literal_c", false);
      (false, "Stop_path", false); (false, "Literal_c", false) ]
    ~f:(fun (arbitrary, reading, angelic) ->
      let o =
        run_overrides ~arbitrary reading
          [ ("ub_reading", `List [ `String "Literal_c" ]);
            ("value_choice", `List [ `String "Demonic" ]) ]
      in
      let count k = List.count o ~f:(fun (k', _) -> String.equal k k') in
      let has k v =
        List.exists o ~f:(fun (k', v') ->
            String.equal k k' && Yojson.Safe.equal v' (`List [ `String v ]))
      in
      check
        (sprintf "run members %b %s" arbitrary reading)
        (count "ub_reading" = 1 && has "ub_reading" reading
        && count "value_choice" <= 1
        && Bool.equal (has "value_choice" "Angelic") angelic)
        (Yojson.Safe.to_string (`Assoc o)));
  (* the configurations *)
  List.iter
    [ ("Direct", None, true);
      ("Direct", Some "Undefined", true);
      ("Direct", Some "Wraps", true);
      ("Direct", Some "Arbitrary_value", true);
      ("Llvm2lts", None, false) ]
    ~f:(fun (route, overflow, accepted) ->
      let json =
        `Assoc
          ([ ("route", `List [ `String route ]);
             ("integers", `List [ `String "Wrapping" ]);
             ("undefined_behaviour", `List [ `String "Three_valued" ]) ]
          @ Option.value_map overflow ~default:[] ~f:(fun o ->
                [ ("signed_overflow", `List [ `String o ]) ]))
      in
      let got =
        match Athena.Config.of_yojson json with
        | Error e -> "unreadable: " ^ e
        | Ok cfg -> (
            match Athena.Config.reading cfg with
            | Ok _ -> "accepted"
            | Error _ -> "refused")
      in
      let want = if accepted then "accepted" else "refused" in
      check
        (sprintf "config %s %s" route (Option.value overflow ~default:"-"))
        (String.equal got want)
        (sprintf "want %s, got %s" want got));
  (* the progress rule: read with Is_violation or Three_valued on the direct
     route, refused otherwise *)
  List.iter
    [ ("Direct", "Three_valued", "Silent_divergence_is_ub", true);
      ("Direct", "Is_violation", "Silent_divergence_is_ub", true);
      ("Direct", "Path_stops", "Silent_divergence_is_ub", false);
      ("Llvm2lts", "Path_stops", "Silent_divergence_is_ub", false);
      ("Direct", "Path_stops", "Off", true);
      ("Llvm2lts", "Path_stops", "Off", true) ]
    ~f:(fun (route, ub, progress, accepted) ->
      let json =
        `Assoc
          [ ("route", `List [ `String route ]);
            ("integers", `List [ `String "Wrapping" ]);
            ("undefined_behaviour", `List [ `String ub ]);
            ("progress_rule", `List [ `String progress ]) ]
      in
      let got =
        match Athena.Config.of_yojson json with
        | Error e -> "unreadable: " ^ e
        | Ok cfg -> (
            match Athena.Config.reading cfg with
            | Ok _ -> "accepted"
            | Error _ -> "refused")
      in
      let want = if accepted then "accepted" else "refused" in
      check
        (sprintf "progress %s %s %s" route ub progress)
        (String.equal got want)
        (sprintf "want %s, got %s" want got));
  (* with Athena's [witness]: both runs map their predicates and print their
     certificates, and only the run reading undefined behaviour as anything
     names each guard's failure; the members stated once *)
  List.iter
    [ (true, "Literal_c", true); (true, "Stop_path", false);
      (false, "Literal_c", false); (false, "Stop_path", false) ]
    ~f:(fun (witness, reading, events) ->
      let o =
        run_overrides ~witness ~arbitrary:false reading
          [ ("ub_events", `Bool false); ("witness", `Bool false) ]
      in
      let count k = List.count o ~f:(fun (k', _) -> String.equal k k') in
      let is k v =
        List.exists o ~f:(fun (k', v') ->
            String.equal k k' && Yojson.Safe.equal v' (`Bool v))
      in
      check
        (sprintf "witness members %b %s" witness reading)
        (count "ub_events" <= 1 && count "witness" = 1
        && count "ub_only_errors" <= 1
        && Bool.equal (is "witness" true) witness
        && Bool.equal (is "ub_events" true) events
        && Bool.equal (is "ub_only_errors" true) events)
        (Yojson.Safe.to_string (`Assoc o)));
  (* the verdict line of a run that writes certificate lines after it, and
     those lines; a run without a verdict line *)
  let file = Stdlib.Filename.temp_file "athena_three_valued" ".out" in
  let with_lines lines f =
    Out_channel.write_lines file lines;
    f ()
  in
  List.iter
    [ ([ "NO"; "(error-event \"ub_add_12_7\")"; "(end (function \"main\"))" ],
       "NO", 2, [ "add at line 12, column 7" ]);
      ([ "YES" ], "YES", 0, []);
      ([ "noise"; "MAYBE" ], "MAYBE", 0, []);
      ([ "NO"; "(error-event \"ub_llvm_ubsantrap_0_0\")" ], "NO", 1,
       [ "llvm_ubsantrap at line 0, column 0" ]);
      ([ "NO"; "(error-event \"overflow\")" ], "NO", 1, []);
      ([ "NO"; "(error-reached Error_event_ub_add_6_9__8 (evidence ground-leaf))";
         "(error-event \"ub_add_6_9\")" ], "NO", 2, [ "add at line 6, column 9" ]);
      ([ "NO"; "(error-reached Error_event_overflow__2 (evidence ground-leaf))" ],
       "NO", 1, []);
      ([ "partial" ], "partial", 0, []) ]
    ~f:(fun (lines, want, after, sites) ->
      with_lines lines (fun () ->
          let got = verdict_line file in
          let rest = after_verdict_lines file in
          let reached = ub_events_reached rest in
          check
            (sprintf "verdict line of %s" (String.concat ~sep:"|" lines))
            (String.equal got want
            && List.length rest = after
            && List.equal String.equal reached sites)
            (sprintf "got %s, %d after, sites %s" got (List.length rest)
               (String.concat ~sep:";" reached))));
  Stdlib.Sys.remove file;
  (* a prepared program's position mapped to the input statement holding it
     through the rewriting's source map: the last statement at or before
     it; none for a statement the rewriting made, before every statement,
     or without a record *)
  let record = Stdlib.Filename.temp_file "athena_three_valued" ".p2a.json" in
  let stmt ol oc input =
    `Assoc
      [ ("output_line", `Int ol); ("output_column", `Int oc);
        ( "input",
          match input with
          | Some (l, c) -> `Assoc [ ("line", `Int l); ("column", `Int c) ]
          | None -> `Null ) ]
  in
  Yojson.Safe.to_file record
    (`Assoc
       [ ( "source_map",
           `Assoc
             [ ( "statements",
                 `List
                   [ stmt 5 3 (Some (3, 18)); stmt 6 3 (Some (3, 41));
                     stmt 7 1 None ] ) ] ) ]);
  List.iter
    [ ((6, 12), Some (3, 41)); ((5, 9), Some (3, 18)); ((7, 4), None);
      ((4, 1), None) ]
    ~f:(fun ((line, col), want) ->
      let got = input_position record ~line ~col in
      check
        (sprintf "input position of %d:%d" line col)
        (Option.equal (fun (a, b) (c, d) -> a = c && b = d) got want)
        (match got with
        | Some (l, c) -> sprintf "%d:%d" l c
        | None -> "none"));
  check "input position without a record"
    (Option.is_none (input_position (record ^ ".missing") ~line:6 ~col:12))
    "a position";
  Stdlib.Sys.remove record;
  printf "%d cases, %d not as expected\n" !cases !bad;
  exit (if !bad = 0 then 0 else 1)
