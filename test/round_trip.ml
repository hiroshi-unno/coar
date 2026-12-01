(* Does the tool read back what it prints?

   Every parser here has a printer facing it, and nothing checked that the pair
   agree: a file is read, printed, and read again, and the two readings must be
   the same problem.  The regression this guards against is the worst one the
   system admits -- a silently accepted misparse, after which the tool answers
   confidently about a different problem than the one on disk and every
   downstream check agrees with it -- and the printers are not decorative
   either: one writes the file `./horsat2` reads and another the file PolyQEnt
   reads, so a printer that drifts breaks an external tool rather than an
   internal assertion.

   The property is [parse (print (parse f)) = parse f], compared through the
   printer because the problem types contain closures and sets that structural
   equality cannot be asked about.  A round trip that loses information shows up
   as two different strings.

   Run with:  dune build test/round_trip.exe && ./_build/default/test/round_trip.exe *)

module Reader_os = Unix

open Core
module Silent = Common.Debug.Make ((val Common.Debug.Config.disable))

let print_none = Silent.print
let failures = ref 0
let checks = ref 0

(* when a round trip fails, the two printed forms are the evidence and they are
   too big to print, so they are left where they can be diffed *)
let keep_evidence name s1 s2 =
  let slug =
    String.map name ~f:(fun c -> if Char.is_alphanum c then c else '_')
  in
  let a = "/tmp/round_trip_" ^ slug ^ ".1" in
  let b = "/tmp/round_trip_" ^ slug ^ ".2" in
  Out_channel.write_all a ~data:s1;
  Out_channel.write_all b ~data:s2;
  sprintf "printed forms differ; see %s and %s" a b

let known_failures = []

let report name ok detail =
  Stdlib.incr checks;
  let known = List.Assoc.find known_failures name ~equal:String.equal in
  match (ok, known) with
  | true, Some _ ->
      printf "%-5s %-52s %s\n" "NEW?" name
        (detail ^ " -- recorded as a known failure; if it passes, remove it")
  | true, None -> printf "%-5s %-52s %s\n" "ok" name detail
  | false, Some why ->
      (* the recorded reason *and* what it does now, so that a known failure
         that has changed its behaviour is visible rather than absorbed *)
      printf "%-5s %-52s %s\n       now: %s\n" "known" name why detail
  | false, None ->
      Stdlib.incr failures;
      printf "%-5s %-52s %s\n" "FAIL" name detail

(* ------------------------------------------------------------------ muCLP *)

(* [.hes]: the fixpoint-logic input, and the format MuVal, MuCyc and MuStrat
   all read. *)
let muclp_round_trip file =
  let name = sprintf "hes %s" (Filename.basename file) in
  match MuCLP.Util.from_file ~print:print_none file with
  | Error e -> report name false ("cannot read: " ^ Error.to_string_hum e)
  | Ok p1 -> (
      let s1 = MuCLP.Problem.str_of p1 in
      match MuCLP.Util.from_string ~print:print_none s1 with
      | Error e ->
          report name false
            ("printed form does not parse: " ^ Error.to_string_hum e)
      | Ok p2 ->
          let s2 = MuCLP.Problem.str_of p2 in
          report name (String.equal s1 s2)
            (if String.equal s1 s2 then sprintf "%d chars" (String.length s1)
             else keep_evidence name s1 s2))

(* The SMT-LIB2 fixpoint form ([Printer.Smtlib2.of_muclp_fix], read by
   [MuCLP.FixSmt2]): a problem printed in it reads back, and from the second
   printed form on the text repeats with period two: the second and the
   fourth are the same.  Not every pass: the SMT-LIB reader builds [and] and
   [or] from their operands in reverse order, so each read reverses them; and
   the first read may reorder the binders of one quantifier, after which
   they stay (measured on law_function_increasing_mu_valid.hes: seven passes,
   the second, fourth and sixth forms equal, the third, fifth and seventh
   equal).  The input
   may be a [.hes] file or a [.smt2] file of that form, a datatype's included:
   the reader keeps a datatype's constructors in their declared order and the
   printer writes them in it, so the second read registers the datatype the
   first read registered, which the process-wide environment requires. *)
let muclp_fix_smt2_round_trip file =
  let name = sprintf "smt2 fix %s" (Filename.basename file) in
  let read f =
    if String.is_suffix f ~suffix:".smt2" then
      MuCLP.FixSmt2.from_file ~print:print_none f
    else MuCLP.Util.from_file ~print:print_none f
  in
  let print p = Printer.Smtlib2.of_muclp_fix ~id:None p in
  let reread s =
    let tmp = Filename_unix.temp_file "round_trip_fix" ".smt2" in
    Out_channel.write_all tmp ~data:s;
    let res =
      try MuCLP.FixSmt2.from_file ~print:print_none tmp
      with Common.Refusal.Refused m -> Result.fail (Error.of_string m)
    in
    Sys_unix.remove tmp;
    res
  in
  match read file with
  | Error e -> report name false ("cannot read: " ^ Error.to_string_hum e)
  | Ok p1 -> (
      match print p1 with
      | exception Common.Refusal.Refused m ->
          report name false ("the printer refuses it: " ^ m)
      | s1 -> (
          match reread s1 with
          | Error e ->
              report name false
                ("printed form does not read: " ^ Error.to_string_hum e)
          | Ok p2 -> (
              let s2 = print p2 in
              match Result.bind (reread s2) ~f:(fun p3 -> reread (print p3)) with
              | Error e ->
                  report name false
                    ("reprinted form does not read: " ^ Error.to_string_hum e)
              | Ok p4 ->
                  let s4 = print p4 in
                  report name (String.equal s2 s4)
                    (if String.equal s2 s4 then
                       sprintf "%d chars" (String.length s2)
                     else keep_evidence name s2 s4))))

(* a quantified subformula occurring more than once is printed in place:
   Z3 names it with a [let] even with aliasing turned off, and the reader
   refuses a [let] between a definition's [forall] and its [=] *)
let muclp_fix_smt2_no_let file =
  let name = sprintf "smt2 fix writes no let for %s" (Filename.basename file) in
  match MuCLP.FixSmt2.from_file ~print:print_none file with
  | Error e -> report name false ("cannot read: " ^ Error.to_string_hum e)
  | Ok p ->
      let s = Printer.Smtlib2.of_muclp_fix ~id:None p in
      report name
        (not (String.is_substring s ~substring:"(let "))
        (sprintf "%d chars" (String.length s))

(* [Printer.Smtlib2.expand_aliases] on hand-written text: Z3's aliases
   expanded in place, any other [let] kept, and an alias that would be
   captured by a later binder refused rather than substituted *)
let expand_aliases_cases () =
  let expand = Printer.Smtlib2.expand_aliases in
  let expect name input output =
    let got = expand input in
    report name (String.equal got output) got
  in
  let refused name input =
    match expand input with
    | exception Common.Refusal.Refused m ->
        report name (String.is_substring m ~substring:"binder") m
    | got -> report name false ("expanded to " ^ got)
  in
  expect "expand_aliases: an alias used twice is written out twice"
    "(assert (let ((a!1 (> y 0))) (and a!1 (forall ((x Int)) (> x 0)) a!1)))"
    "(assert (and (> y 0) (forall ((x Int)) (> x 0)) (> y 0)))";
  expect "expand_aliases: a let of other names is kept"
    "(assert (let ((y 1)) (> y 0)))" "(assert (let ((y 1)) (> y 0)))";
  expect "expand_aliases: an alias defined from an earlier one"
    "(assert (let ((a!1 (> y 0))) (let ((a!2 (and a!1 a!1))) (or a!2 a!2))))"
    "(assert (or (and (> y 0) (> y 0)) (and (> y 0) (> y 0))))";
  refused "expand_aliases: an alias under a later binder of a name it uses is refused"
    "(assert (forall ((x Int)) (let ((a!1 (> x 0))) (forall ((x Int)) a!1))))";
  refused "expand_aliases: so is one whose earlier alias uses the rebound name"
    "(assert (let ((a!1 (> x 0))) (let ((a!2 (and a!1 true))) (exists ((x Int)) a!2))))";
  expect "expand_aliases: a later binder of another name is no capture"
    "(assert (let ((a!1 (> x 0))) (forall ((z Int)) a!1)))"
    "(assert (forall ((z Int)) (> x 0)))";
  (* a [let]'s bindings are read outside the names it binds *)
  expect "expand_aliases: an alias in a binding of a let of a name it uses"
    "(assert (let ((a!1 (> y 0))) (let ((y a!1)) (and y y))))"
    "(assert (let ((y (> y 0))) (and y y)))";
  refused "expand_aliases: but not in that let's body"
    "(assert (let ((a!1 (> y 0))) (let ((y true)) (and y a!1))))"

(* a problem applying a recursive function is refused by the SMT-LIB2
   fixpoint printer, which does not write [define-fun-rec], with a message
   naming the function *)
let muclp_fix_smt2_refuses_recursive_function file =
  let name = sprintf "smt2 fix refuses %s" (Filename.basename file) in
  match MuCLP.FixSmt2.from_file ~print:print_none file with
  | Error e -> report name false ("cannot read: " ^ Error.to_string_hum e)
  | Ok p -> (
      match Printer.Smtlib2.of_muclp_fix ~id:None p with
      | exception Common.Refusal.Refused m ->
          report name
            (String.is_substring m ~substring:"recursive function")
            m
      | _ -> report name false "printed, though it applies a recursive function")

(* a predicate applied inside a term (here an [ite] condition) of a problem
   with a universally quantified function is refused by name when the reader
   threads the function: only atoms are rewritten, and the application would
   keep its arity without the function *)
let muclp_fix_smt2_refuses_predicate_in_term file =
  let name = sprintf "smt2 fix reader refuses %s" (Filename.basename file) in
  match MuCLP.FixSmt2.from_file ~print:print_none file with
  | exception Common.Refusal.Refused m ->
      report name (String.is_substring m ~substring:"applied inside a term") m
  | Error e -> report name false ("an error, not the refusal: " ^ Error.to_string_hum e)
  | Ok _ -> report name false "read, though a predicate is applied inside a term"

let muclp_datatype_scope_round_trips () =
  let open Ast.LogicOld in
  let saved_dt = get_dtenv () and saved_fn = get_fenv () in
  let parse text =
    set_dtenv (DTEnv.mk_empty ());
    set_fenv (FunEnv.mk_empty ());
    MuCLP.Util.from_string ~print:print_none text
  in
  let cases =
    [ ("quoted prelude constructor", "(declare-datatype A ((|ctor space|)))\nforall (a:A). a = a s.t. P :bool =nu true;");
      ("quoted prelude selector", "(declare-datatype A ((mkA (|field space| Int))))\nforall (a:A). a = a s.t. P :bool =nu true;");
      ("quoted field-only datatype", "(declare-datatype |B space| ((mkB)))\n(declare-datatype A ((mkA (field |B space|))))\nforall (a:A). a = a s.t. P :bool =nu true;");
      ("already quoted numeric and reserved symbols", "(declare-datatype A ((|3|) (mkA (|let| Int))))\nforall (a:A). a = a s.t. P :bool =nu true;");
      ("ordinary prelude names stay stable", "(declare-datatype A ((mkA (field Int))))\nforall (a:A). a = a s.t. P :bool =nu true;");
      ("unused quantified datatype variable", "(declare-datatype A ((mkA)))\nforall (a:A). true s.t. P :bool =nu true;");
      ("unused datatype argument", "(declare-datatype A ((mkA)))\ntrue s.t. P (a:A):bool =nu true;");
      ("datatype field dependency", "(declare-datatype B ((mkB)))\n(declare-datatype A ((mkA (field B))))\ntrue s.t. P (a:A):bool =nu true;");
      ("datatype declaration dependency order", "(declare-datatype B ((mkB)))\n(declare-datatype A ((mkA (field B))))\ntrue s.t. P (a:A) (b:B):bool =nu true;");
      ("mutually recursive datatype group", "(declare-datatypes ((A 0) (B 0)) (((endA) (mkA (fieldB B))) ((endB) (mkB (fieldA A)))))\ntrue s.t. P (a:A):bool =nu true;") ]
  in
  let collision_refusal () =
    let datatype cons =
      Datatype.add_cons
        (Datatype.make "Clash" [ Datatype.mk_dt "Clash" [] ] Datatype.FDt)
        (Datatype.mk_cons cons)
    in
    let query = Formula.mk_forall
        [ (Ast.Ident.Tvar "a", T_dt.SDT (datatype "left"));
          (Ast.Ident.Tvar "b", T_dt.SDT (datatype "right")) ]
        (Formula.mk_true ()) in
    let refused =
      try ignore (MuCLP.Problem.str_of (MuCLP.Problem.make [] query)); false
      with Failure msg -> String.is_substring msg ~substring:"share the printed sort name"
    in
    report "hes structural datatype names refuse ambiguity" refused
      "two typed datatype groups cannot silently share a printed name"
  in
  Exn.protect
    ~f:(fun () -> collision_refusal (); List.iter cases ~f:(fun (label, text) ->
        let name = "hes fresh scope: " ^ label in
        try
          match parse text with
          | Error e -> report name false (Error.to_string_hum e)
          | Ok original ->
              let printed = MuCLP.Problem.str_of original in
              match parse printed with
              | Error e -> report name false (Error.to_string_hum e)
              | Ok reread ->
                  report name (String.equal printed (MuCLP.Problem.str_of reread))
                    "fresh-environment round trip"
        with exn -> report name false (Exn.to_string exn)))
    ~finally:(fun () -> set_dtenv saved_dt; set_fenv saved_fn)

(* The conditional term [T_bool.IfThenElse] reads back.  The term printer
   writes it [if c then t else e], parenthesised as an operand, and an export
   of an LLVM program to [.hes] (unsigned wrap-around of a 32-bit value, as an
   operand of [=]) was refused at the [if] because the reader had no such
   phrase.  The cases are the printer's own output for a constructed problem,
   and texts in the printer's spelling: nested conditionals in both branches,
   a Boolean variable as the condition, and a conditional as a predicate's
   argument. *)
let muclp_conditional_term_round_trips () =
  let open Ast.LogicOld in
  let check name text =
    match MuCLP.Util.from_string ~print:print_none text with
    | Error e -> report name false ("cannot read: " ^ Error.to_string_hum e)
    | Ok p1 -> (
        let s1 = MuCLP.Problem.str_of p1 in
        match MuCLP.Util.from_string ~print:print_none s1 with
        | Error e ->
            report name false
              ("printed form does not parse: " ^ Error.to_string_hum e)
        | Ok p2 ->
            let s2 = MuCLP.Problem.str_of p2 in
            report name
              (String.equal s1 s2
              && String.is_substring s1 ~substring:"if ")
              (if String.equal s1 s2 then "conditional term read back"
               else keep_evidence name s1 s2))
  in
  let printed =
    let x = Term.mk_var (Ast.Ident.Tvar "x") T_int.SInt in
    let cond = T_bool.of_formula (Formula.mk_atom (T_int.mk_lt x (T_int.zero ()))) in
    let ite = T_bool.mk_if_then_else cond (T_int.mk_add x (T_int.one ())) x in
    (* the query as [MuCLP.Problem.str_of] prints it, beside one predicate *)
    Formula.str_of
      (Formula.mk_forall [ (Ast.Ident.Tvar "x", T_int.SInt) ]
         (Formula.mk_or (Formula.eq ite x)
            (Formula.mk_atom (T_int.mk_geq ite (T_int.zero ())))))
    ^ "\ns.t.\nP :bool =nu true;"
  in
  check "hes conditional term: printer output" printed;
  List.iter
    [ ("operand of =", "forall (x:int) (y:int). (if (<x + 4 < 0>) then x + 4 + 4294967296 else x + 4) = (if (<y < 0>) then y + 4294967296 else y) \\/ true s.t. P :bool =nu true;");
      ("nested branches", "forall (x:int). (if (<x > 0>) then if (<x > 5>) then 1 else 2 else if (<x = 0>) then 3 else 4) >= 1 s.t. P :bool =nu true;");
      ("Boolean variable condition", "forall (x:int) (b:bool). (if b then x else 0 - x) >= 0 \\/ x < 0 s.t. P :bool =nu true;");
      ("predicate argument", "forall (x:int). Q (if (<x < 0>) then 0 - x else x) s.t. Q (y:int): bool =nu y >= 0;") ]
    ~f:(fun (label, text) -> check ("hes conditional term: " ^ label) text)

(* ------------------------------------------------------------------- CHC *)

(* [.smt2] read as a constraint problem, printed back as SMT-LIB2 by the
   printer that feeds the external Horn solvers.

   **A textual round trip is not available on this path, and the reason is
   structural rather than a defect.**  The printer builds a Z3 fixedpoint and
   prints that, so the variable letters are Z3's, assigned in the order it meets
   them; the conjuncts are ordered by our internal names, drawn from a
   process-global counter in the order the *input text* introduces them.
   Reading a file and reading its own printed form therefore give the same
   problem written differently -- and not merely renamed: on
   [simple/sum.smt2] one form ends [(p B A) (> B A)] and the other
   [(p A B) (< B A)], which are the same constraint with two variables
   exchanged **and the comparison operator therefore reversed**.  So no
   comparison that erases variable names can work either, because the operators
   differ once the names are gone.  Putting the fresh-name counter back to zero
   before each parse does not help, and a second trip does not converge.

   What is asserted instead is what a renaming cannot change: that the printed
   form is accepted by the reader at all -- the printer/parser contract, and the
   one that breaks an external tool when it drifts -- and that the problem's
   shape survives, its number of assertions and its predicate signature.  A
   round trip that drops a clause or loses a predicate fails here; one that
   permutes a predicate's arguments does not, and catching that needs a
   canonical form for these problems, which is the next step.
*)
let chc_round_trip ?(skolem_pred = false) file =
  let name = sprintf "chc %s" (Filename.basename file) in
  (* the readers here raise rather than return a result, so a failure to read
     the *printed* form has to be caught to be reported as the round trip's
     failure rather than as the test's *)
  (* The datatype and function environments are process-global and every parse
     adds to them, so files read in one process contaminate each other: reading
     a printed form whose constructor names were made distinct, against an
     environment that still holds the originals, fails in a map merge.  Each
     parse here starts from an empty environment and a fresh name counter,
     which is what a run of the tool gives it. *)
  let parse f =
    Ast.LogicOld.set_dtenv @@ Ast.LogicOld.DTEnv.mk_empty ();
    Ast.LogicOld.set_fenv @@ Ast.LogicOld.FunEnv.mk_empty ();
    Atomic.set Ast.Ident.tvar_count 0;
    Atomic.set Ast.Ident.pvar_count 0;
    try
      Ok
        (PCSP.Parser.from_smt2_file ~print:print_none ~inline:true
           ~skolem_pred f)
    with e -> Error (Exn.to_string e)
  in
  let shape text =
    let lines = String.split_lines text in
    let count p = List.count lines ~f:(fun l -> String.is_prefix l ~prefix:p) in
    (* a declaration as one line with its whitespace collapsed: Z3's printer
       breaks a long declaration over several lines depending on the width of
       its sort names, which is layout and not signature.  The declaration
       ends where its parentheses balance (sort names here are quoted symbols,
       which hold no parenthesis Z3 would not quote) *)
    let decls =
      let rec take_decl acc depth = function
        | [] -> (acc, [])
        | l :: rest ->
            let depth =
              String.fold l ~init:depth ~f:(fun d c ->
                  match c with '(' -> d + 1 | ')' -> d - 1 | _ -> d)
            in
            let acc = acc ^ " " ^ String.strip l in
            if depth <= 0 then (acc, rest) else take_decl acc depth rest
      in
      let rec go acc = function
        | [] -> acc
        | l :: rest when String.is_prefix l ~prefix:"(declare-fun" ->
            let d, rest = take_decl "" 0 (l :: rest) in
            let d =
              String.split d ~on:' '
              |> List.filter ~f:(Fn.non String.is_empty)
              |> String.concat ~sep:" "
            in
            go (d :: acc) rest
        | _ :: rest -> go acc rest
      in
      go [] lines |> List.sort ~compare:String.compare
    in
    (* the sort names the file declares, without their constructors: a
       datatype's constructors may come back in another order, which no reader
       distinguishes, while a sort name that changed on a reprint would make
       the predicate signatures above differ for no reason in the problem *)
    let sorts =
      List.filter_map lines ~f:(fun l ->
          match String.chop_prefix l ~prefix:"(declare-datatypes ((" with
          | Some rest when String.is_prefix rest ~prefix:"|" ->
              Option.map
                (String.index (String.drop_prefix rest 1) '|')
                ~f:(fun i -> String.sub rest ~pos:1 ~len:i)
          | Some rest -> Option.map (String.lsplit2 rest ~on:' ') ~f:fst
          | None -> None)
      |> List.sort ~compare:String.compare
    in
    (count "(assert", decls, sorts)
  in
  let trip s =
    let tmp = Filename_unix.temp_file "round_trip" ".smt2" in
    Out_channel.write_all tmp ~data:s;
    let res = parse tmp in
    Sys_unix.remove tmp;
    Result.map res ~f:(Printer.Smtlib2.of_pcsp ~id:None)
  in
  match parse file with
  | Error e -> report name false ("cannot read: " ^ e)
  | Ok p1 -> (
      (* a refusal to print is the round trip's failure, not the test's: an
         input this list holds is one the printer is expected to write *)
      match
        try Ok (Printer.Smtlib2.of_pcsp ~id:None p1)
        with PCSP.Problem.NoTemplate m -> Error m
      with
      | Error m -> report name false ("the printer refuses it: " ^ m)
      | Ok s1 -> (
      match trip s1 with
      | Error e ->
          let slug =
            String.map name ~f:(fun c -> if Char.is_alphanum c then c else '_')
          in
          let path = "/tmp/round_trip_" ^ slug ^ ".printed" in
          Out_channel.write_all path ~data:s1;
          report name false
            (sprintf "printed form does not parse: %s; see %s" e path)
      | Ok s2 -> (
          match trip s2 with
          | Error e ->
              let slug =
                String.map name ~f:(fun c ->
                    if Char.is_alphanum c then c else '_')
              in
              let path = "/tmp/round_trip_" ^ slug ^ ".printed2" in
              Out_channel.write_all path ~data:s2;
              report name false
                (sprintf "twice-printed form does not parse: %s; see %s" e path)
          | Ok s3 ->
              let a1, d1, t1 = shape s1 in
              let a2, d2, t2 = shape s2 in
              let a3, d3, t3 = shape s3 in
              (* The count may fall once: the printer emits a clause set as a
                 list and the reader collects it into a set, so clauses that
                 print identically collapse.  It may not fall twice -- that
                 would be a round trip that loses something every time it is
                 run -- and the predicate signature may not change at all. *)
              let preds_ok =
                List.equal String.equal d1 d2
                && List.equal String.equal d2 d3
                && List.equal String.equal t1 t2
                && List.equal String.equal t2 t3
              in
              let count_ok = a2 = a3 && a2 <= a1 in
              report name (preds_ok && count_ok)
                (if preds_ok && count_ok then
                   if a1 = a2 then
                     sprintf "%d assertions, %d predicates, %d sorts" a1
                       (List.length d1) (List.length t1)
                   else
                     sprintf
                       "%d assertions collapse to %d, then stable; %d \
                        predicates"
                       a1 a2 (List.length d1)
                 else
                   sprintf
                     "assertions %d/%d/%d, predicates %d/%d/%d, sorts [%s] / \
                      [%s] / [%s]"
                     a1 a2 a3 (List.length d1) (List.length d2) (List.length d3)
                     (String.concat ~sep:"; " t1)
                     (String.concat ~sep:"; " t2)
                     (String.concat ~sep:"; " t3)))))

(* ------------------------------------------------------------------ HORS *)

(* A higher-order recursion scheme with its tree automaton.  This printer is one
   of the two in the tree whose output is read by something other than this
   tool: [HOMC.Problem.pr] writes the file `./horsat2` is handed, so a drift
   here is not an internal assertion but an external solver reading a different
   problem -- which is exactly what a datatype printer was found doing on its
   first round trip. *)
let hors_round_trip file =
  let name = sprintf "hors %s" (Filename.basename file) in
  let parse f =
    try Ok (HOMC.Problem.from_hors_file ~print:print_none f)
    with e -> Error (Exn.to_string e)
  in
  let print p = Format.asprintf "%a" HOMC.Problem.pr p in
  match parse file with
  | Error e -> report name false ("cannot read: " ^ e)
  | Ok p1 -> (
      let s1 = print p1 in
      let tmp = Filename_unix.temp_file "round_trip" ".hrs" in
      Out_channel.write_all tmp ~data:s1;
      let res = parse tmp in
      Sys_unix.remove tmp;
      match res with
      | Error e -> report name false ("printed form does not parse: " ^ e)
      | Ok p2 ->
          let s2 = print p2 in
          report name (String.equal s1 s2)
            (if String.equal s1 s2 then sprintf "%d chars" (String.length s1)
             else keep_evidence name s1 s2))

(* -------------------------------------------------------------------- T2 *)

(* **There is no round trip to check here, and that is the finding.**  T2's
   reader has no printer facing it: [LTS.Problem.str_of_lts] exists, but all
   four of its callers wrap it in [print @@ lazy], and what it writes is a
   diagnostic rather than T2 -- `x := nondet_uint()` comes back as
   `x : int := #nondet4_32_u`, with a type annotation the grammar does not
   accept and the internal name of a variable the file never declares.  So the
   thirteen "parser/printer pairs" are fewer pairs than that, and this one is a
   reader.

   What a reader can still be held to is that it does not quietly lose part of
   the file: every [FROM:] in the source must become a transition. *)
let lts_reads_all ?(bv_mode = false) file =
  let name = sprintf "t2 %s" (Filename.basename file) in
  let froms =
    In_channel.read_lines file
    |> List.count ~f:(fun l ->
        String.is_prefix (String.lstrip l) ~prefix:"FROM:")
  in
  match LTS.Parser.from_file
    ~integers:(Ast.IntegerReading.of_bit_vector bv_mode) file with
  | Error e -> report name false ("cannot read: " ^ Error.to_string_hum e)
  | Ok (_, _, _, _, trans, _) ->
      let got = List.length trans in
      report name (got = froms)
        (if got = froms then sprintf "%d transitions" got
         else sprintf "%d transitions from %d FROM: lines" got froms)

(* An LTS printed as muCLP (the Printer's [lts_format MuCLP]) must read back
   with the [.hes] reader in every mode.  The conversion marks a location that
   is not a cut point with a fixpoint kind of no concrete syntax, and printing
   it as it is gave a file the reader refused at its first such equation.
   In bit-vector mode the problem is over bit-vector sorts, literals and
   operators, and the reread problem must also print as the first print did,
   so that a width or a signedness lost on the way shows as a difference;
   [~reprint] asks the same of an integer-mode case. *)
let lts_muclp_reads_back_of ?(bv_mode = false) ?(reprint = bv_mode) label lts =
  List.iter
    [ ("term", LTS.Problem.Term); ("nterm", LTS.Problem.NonTerm);
      ("safe", LTS.Problem.Safe); ("nsafe", LTS.Problem.NonSafe) ]
    ~f:(fun (mode_name, mode) ->
      let name =
        sprintf "t2->hes %s %s%s" label mode_name
          (if bv_mode then " bv" else "")
      in
      match
        MuCLP.Util.of_lts ~print:(fun _ -> ()) (lts, mode)
        |> Printer.Solver.printable_muclp |> MuCLP.Problem.str_of
      with
      | exception e -> report name false ("not printed: " ^ Exn.to_string e)
      | text -> (
          match MuCLP.Util.from_string ~print:print_none text with
          | Ok p when reprint ->
              let text' = MuCLP.Problem.str_of p in
              report name (String.equal text text')
                (if String.equal text text' then
                   sprintf "%d chars, reprinted the same" (String.length text)
                 else keep_evidence name text text')
          | Ok _ -> report name true (sprintf "%d chars" (String.length text))
          | exception e when not (Common.Timer.is_async e) ->
              report name false
                ("printed form does not read back: " ^ Exn.to_string e)
          | Error e ->
              report name false
                ("printed form does not parse: " ^ Error.to_string_hum e)))

let lts_muclp_reads_back ?(bv_mode = false) file =
  match LTS.Parser.from_file
    ~integers:(Ast.IntegerReading.of_bit_vector bv_mode) file with
  | Error e ->
      report (sprintf "t2->hes %s" (Filename.basename file)) false
        ("cannot read: " ^ Error.to_string_hum e)
  | Ok lts -> lts_muclp_reads_back_of ~bv_mode (Filename.basename file) lts

(* T2 spells names the [.hes] lexer does not read as names: a variable
   [x.0] or [y!1] (LLVM's SSA names) and a location [main.entry] (so a
   predicate [state_main.entry]); '.' is the token ending a quantifier's
   binder list there.  The printer renames them; [x_0] is also a variable of
   the program, so the renaming must not merge [x.0] into it. *)
let lts_muclp_dotted_names () =
  let text =
    "START: main.entry;\n\
     FROM: main.entry;\n\
     x.0 := nondet();\n\
     x_0 := nondet();\n\
     y!1 := 0;\n\
     TO: loop.head;\n\
     FROM: loop.head;\n\
     assume(x.0 > x_0);\n\
     x.0 := x.0 - 1;\n\
     y!1 := y!1 + x_0;\n\
     TO: loop.head;\n\
     FROM: loop.head;\n\
     assume(x.0 <= x_0);\n\
     TO: done.ret;\n"
  in
  match LTS.Parser.from_string ~integers:(Ast.IntegerReading.of_bit_vector false) text with
  | Error e ->
      report "t2->hes dotted names" false
        ("cannot read: " ^ Error.to_string_hum e)
  | Ok lts ->
      lts_muclp_reads_back_of ~reprint:true "dotted names" lts;
      (* injective: [x.0] and [x_0] stay two parameters with two names *)
      let p =
        MuCLP.Util.of_lts ~print:(fun _ -> ()) (lts, LTS.Problem.Term)
        |> Printer.Solver.printable_muclp
      in
      let ok =
        List.for_all p.MuCLP.Problem.preds ~f:(fun pred ->
            let names = List.map pred.MuCLP.Pred.args ~f:(fun (x, _) -> Ast.Ident.name_of_tvar x) in
            List.for_all names ~f:MuCLP.Util.lexes_as_name
            && not (List.contains_dup names ~compare:String.compare))
        && List.for_all p.MuCLP.Problem.preds ~f:(fun pred ->
               MuCLP.Util.lexes_as_name (Ast.Ident.name_of_pvar pred.MuCLP.Pred.name))
      in
      report "t2->hes dotted names: renaming injective and readable" ok
        (String.concat ~sep:"; "
           (List.map p.MuCLP.Problem.preds ~f:(fun pred ->
                sprintf "%s(%s)" (Ast.Ident.name_of_pvar pred.MuCLP.Pred.name)
                  (String.concat ~sep:","
                     (List.map pred.MuCLP.Pred.args ~f:(fun (x, _) -> Ast.Ident.name_of_tvar x))))))

(* An SMT problem ([-p smt]) printed as an SMT-LIB2 script must read back as
   the problem it came from: read, print, read the print, print again, and
   the two prints hold the same atoms -- symbols, numerals, operators.  Order
   and multiplicity are not compared: the reader reorders the operands of a
   conjunction and of a sum and the constructors of a datatype on every read,
   and reads a Boolean bound by Z3's [let] ([a!1]) as [(= a!1 true)]; so the
   [let] names, [=] and [true] are left out of the comparison.  This printer once
   wrote the internal notation under the SMT2 format, which no SMT-LIB2 reader
   takes. *)
let smt_round_trip name text =
  let name = sprintf "smt %s" name in
  let path = Filename_unix.temp_file "round_trip_smt" ".smt2" in
  let read text =
    Ast.LogicOld.set_dtenv @@ Ast.LogicOld.DTEnv.mk_empty ();
    Ast.LogicOld.set_fenv @@ Ast.LogicOld.FunEnv.mk_empty ();
    Out_channel.write_all path ~data:text;
    SMT.Smtlib2.of_smt2_sexps ~print:print_none ~inline:true
      (SMT.Smtlib2.read_smt2_sexps path)
  in
  Exn.protect
    ~finally:(fun () -> Sys_unix.remove path)
    ~f:(fun () ->
      match Printer.Smtlib2.of_smt ~id:None (read text) with
      | exception e -> report name false ("not printed: " ^ Exn.to_string e)
      | s1 -> (
          match Printer.Smtlib2.of_smt ~id:None (read s1) with
          | exception e ->
              report name false ("printed form does not read back: " ^ Exn.to_string e)
          | s2 ->
              let atoms s =
                let rec go = function
                  | Common.Smtlib.Atom (a, b) -> [ String.sub s ~pos:a ~len:(b - a) ]
                  | Common.Smtlib.List (_, _, cs) -> List.concat_map cs ~f:go
                in
                List.concat_map (Common.Smtlib.parse s) ~f:go
                |> List.filter ~f:(fun a ->
                       not
                         (List.mem [ "="; "true" ] a ~equal:String.equal
                         || String.is_prefix a ~prefix:"a!"))
                |> String.Set.of_list
              in
              let same = Set.equal (atoms s1) (atoms s2) in
              report name same
                (if same then sprintf "%d chars" (String.length s1)
                 else keep_evidence name s1 s2)))

(* ------------------------------------------------------------------- QFL *)

(* The probabilistic side's [.qhes].  Its printer looks like a serialiser -- the
   same [query / s.t. / definitions] shape the reader takes -- and is not one:
   the terms come out in the internal notation, [real(1/1000) <=. \X (real(1))]
   where the file said [X 1.0 1.0 1.0 >= 0.001], and the reader stops at the
   first token.  So this is a reader too, and what it is held to is that it
   keeps every query the file carries: a [.qhes] file is a list of problems, one
   per query, and losing one loses an answer. *)
let qfl_reads_all file expected =
  let name = sprintf "qhes %s" (Filename.basename file) in
  match QFL.Util.from_file ~print:print_none file with
  | Error e -> report name false ("cannot read: " ^ Error.to_string_hum e)
  | Ok ps ->
      let got = List.length ps in
      report name (got = expected)
        (if got = expected then sprintf "%d queries" got
         else sprintf "%d queries, expected %d" got expected)

(* ------------------------------------------------------------------- CLP *)

(* The [.clp] frontend reads into the same constraint problem the SMT-LIB2
   reader does, so what can be asked of it is what the CHC case asks: that the
   problem it produces survives being written as SMT-LIB2 and read back. That
   crosses two formats, which is the point -- a reader that loses a clause and a
   printer that drops one are the same defect from the outside. *)
let clp_round_trip file =
  let name = sprintf "clp %s" (Filename.basename file) in
  let reset () =
    Ast.LogicOld.set_dtenv @@ Ast.LogicOld.DTEnv.mk_empty ();
    Ast.LogicOld.set_fenv @@ Ast.LogicOld.FunEnv.mk_empty ();
    Atomic.set Ast.Ident.tvar_count 0;
    Atomic.set Ast.Ident.pvar_count 0
  in
  reset ();
  match
    try Ok (PCSP.Parser.from_clp_file ~print:print_none file)
    with e -> Error (Exn.to_string e)
  with
  | Error e -> report name false ("cannot read: " ^ e)
  | Ok p1 -> (
      (* SMT-LIB2's Horn logic has no disjunctive head, so a pfwnCSP that has
         one cannot be written in it at all -- a limit of the format rather
         than of the printer *)
      match
        try Ok (Printer.Smtlib2.of_pcsp ~id:None p1)
        with PCSP.Problem.NoTemplate m -> Error m
      with
      | Error m -> report name true ("not expressible in SMT-LIB2: " ^ m)
      | Ok s1 -> (
          let tmp = Filename_unix.temp_file "round_trip" ".smt2" in
          Out_channel.write_all tmp ~data:s1;
          reset ();
          let res =
            try
              Ok (PCSP.Parser.from_smt2_file ~print:print_none ~inline:true tmp)
            with e -> Error (Exn.to_string e)
          in
          Sys_unix.remove tmp;
          match res with
          | Error e -> report name false ("printed form does not parse: " ^ e)
          | Ok p2 ->
              (* a freshly parsed problem is not in clause form, so the comparison
             is on what was written: assertions in, assertions out *)
              let count text =
                String.split_lines text
                |> List.count ~f:(String.is_prefix ~prefix:"(assert")
              in
              let s2 = Printer.Smtlib2.of_pcsp ~id:None p2 in
              let n1 = count s1 and n2 = count s2 in
              report name
                (n2 > 0 && n2 <= n1)
                (if n2 = n1 then sprintf "%d assertions" n1
                 else sprintf "%d assertions become %d" n1 n2)))

(* ----------------------------------------------------------------- SyGuS *)

(* [.sl].  This reader has a printer module facing it, and it prints *solutions*
   rather than problems -- `SyGuS.Printer.str_of_solution`, which is the
   competition's output format and a contract with whatever harness reads the
   answer, not a serialiser for the input.  So the problem side is a reader, and
   what it is held to is that it keeps the constraints the file states: a lost
   constraint is a synthesis problem with fewer obligations, which is answered
   confidently and wrongly. *)
let sygus_reads_all file =
  let name = sprintf "sygus %s" (Filename.basename file) in
  match try SyGuS.Parser.from_file file with e -> Error (Error.of_exn e) with
  | Error e -> report name false ("cannot read: " ^ Error.to_string_hum e)
  | Ok (synth_funs, _vars, constraints) ->
      (* a file that declares nothing to synthesise has been misread, whatever
         else survived *)
      let funs = Map.Poly.length synth_funs in
      report name (funs > 0)
        (sprintf "%d to synthesise, %d constraints" funs
           (List.length constraints))

(* ---------------------------------------------------------- QSAT / HOSAT *)

(* DIMACS states its own size -- `p cnf <vars> <clauses>` -- so a reader can be
   held to the file's own word: every clause the header promises must arrive.
   This is the strongest fidelity check available anywhere in this test, and it
   is available only because the format carries its size. *)
let dqsat_reads_all file =
  let name = sprintf "qdimacs %s" (Filename.basename file) in
  let declared =
    In_channel.read_lines file
    |> List.find_map ~f:(fun l ->
        match
          String.split l ~on:' ' |> List.filter ~f:(Fn.non String.is_empty)
        with
        | [ "p"; "cnf"; _; c ] -> Stdlib.int_of_string_opt c
        | _ -> None)
  in
  match
    try Ok (DQSAT.Problem.from_dqdimacs_file file)
    with e -> Error (Exn.to_string e)
  with
  | Error e -> report name false ("cannot read: " ^ e)
  | Ok (DQSAT.Problem.DQSAT (_quants, clauses)) -> (
      let got = List.length clauses in
      match declared with
      | None -> report name false "no `p cnf` header to check against"
      | Some n ->
          report name (got = n)
            (if got = n then sprintf "%d clauses, as the header says" got
             else sprintf "%d clauses, header says %d" got n))

(* [.hosat] is read by the [rtype] lexer and parser, so this exercises that pair
   too -- the one whose printer is a diagnostic used in [RCaml]'s tracing.  Its
   own printer is `failwith "not implemented"`, so what can be asked is that a
   formula comes back at all. *)
let hosat_reads file =
  let name = sprintf "hosat %s" (Filename.basename file) in
  match
    try Ok (HOSAT.Problem.from_hosat_file file)
    with e -> Error (Exn.to_string e)
  with
  | Error e -> report name false ("cannot read: " ^ e)
  | Ok p ->
      let t = HOSAT.Problem.term_of p in
      let size = String.length (Ast.Logic.ExtTerm.str_of t) in
      report name (size > 0) (sprintf "%d chars of formula" size)

(* --------------------------------------------------------------- negative *)

(* A parser that accepts what it should reject is the same defect as one that
   misreads what it accepts, so each of these asserts an *error* rather than a
   value.  They are written as strings because no file should ship broken. *)
let muclp_rejects name input =
  let name = sprintf "hes rejects %s" name in
  (* a sort error leaves type inference as [Failure], not as [Error]: it is a
     refusal all the same *)
  match
    try MuCLP.Util.from_string ~print:print_none input
    with Failure msg -> Error (Error.of_string msg)
  with
  | Error _ -> report name true "rejected"
  | Ok p ->
      report name false
        (sprintf "accepted, read as: %s"
           (String.prefix (MuCLP.Problem.str_of p) 60))

let qfl_rejects name input =
  let name = sprintf "qhes rejects %s" name in
  match QFL.Util.from_string ~print:print_none input with
  | Error _ -> report name true "rejected"
  | Ok _ -> report name false "accepted"

(* these two readers have no printer contract to check -- what they write is a
   diagnostic -- so what is asked of them is that they refuse what they should *)
let sgcl_rejects name input =
  let name = sprintf "sgcl rejects %s" name in
  match SGCL.Util.from_string ~print:print_none input with
  | Error _ -> report name true "rejected"
  | Ok _ -> report name false "accepted"

let pgcl_rejects name input =
  let name = sprintf "pgcl rejects %s" name in
  match PGCL.Util.from_string ~print:print_none input with
  | Error _ -> report name true "rejected"
  | Ok _ -> report name false "accepted"

(* [smt2_rejects] accepts ANY exception as a refusal, which is the right test for
   a broken file and the wrong one for an ill-sorted one: the ill-sorted inputs
   below used to die in an uncaught [Z3.Error] naming sorts the file never
   mentions, and that is an exception too, so the plain test would have passed
   before the repair.  This variant asks that the refusal SAY what is wrong. *)
let smt2_rejects_saying name needle input =
  let name = sprintf "smt2 rejects %s" name in
  let tmp = Filename_unix.temp_file "round_trip_neg" ".smt2" in
  Out_channel.write_all tmp ~data:input;
  let res =
    try Ok (PCSP.Parser.from_smt2_file ~print:print_none ~inline:true tmp)
    with e -> Error (Exn.to_string e)
  in
  Sys_unix.remove tmp;
  match res with
  | Error msg when String.is_substring msg ~substring:needle ->
      report name true (sprintf "rejected, saying %S" needle)
  | Error msg ->
      report name false
        (sprintf "rejected for another reason: %s" (String.prefix msg 70))
  | Ok p ->
      report name false
        (match PCSP.Problem.clauses_of_opt p with
        | Some cs -> sprintf "accepted, read as %d clauses" (Set.length cs)
        | None -> "accepted, read as a problem not yet in CNF")

(* the control beside a refusal: the well-sorted sibling must still be read *)
let smt2_accepts ?(fresh_counter = false) name input =
  let name = sprintf "smt2 accepts %s" name in
  let tmp = Filename_unix.temp_file "round_trip_pos" ".smt2" in
  Out_channel.write_all tmp ~data:input;
  (* some inputs are about the names the reader mints, which depend on where
     the counter stands; a run of the tool starts it at zero *)
  if fresh_counter then Atomic.set Ast.Ident.tvar_count 0;
  let res =
    try Ok (PCSP.Parser.from_smt2_file ~print:print_none ~inline:true tmp)
    with e -> Error (Exn.to_string e)
  in
  Sys_unix.remove tmp;
  (* a freshly read problem need not be in CNF, so the count is taken only
     where there is one *)
  match res with
  | Ok p ->
      report name true
        (match PCSP.Problem.clauses_of_opt p with
        | Some cs -> sprintf "read as %d clauses" (Set.length cs)
        | None -> "read")
  | Error msg -> report name false (sprintf "refused: %s" (String.prefix msg 70))

(* A predicate kind written in the reader's extended syntax must survive the
   printer: read, print, read again, and each unknown keeps its kind -- for an
   NWF or parity member its family, which must be the same family on both
   readings, and its tag pair.  Plain SMT-LIB has nowhere to put a kind, so a
   printer that dropped one would hand out a weaker problem, and nothing else
   in this test compares kinds: the CHC round trip above compares only
   [declare-fun] lines. *)
let smt2_kind_round_trip name input =
  let name = sprintf "smt2 kinds survive printing: %s" name in
  let read text =
    let tmp = Filename_unix.temp_file "round_trip_kind" ".smt2" in
    Out_channel.write_all tmp ~data:text;
    let res =
      try Ok (PCSP.Parser.from_smt2_file ~print:print_none ~inline:true tmp)
      with e -> Error (Exn.to_string e)
    in
    Sys_unix.remove tmp;
    res
  in
  let kinds p =
    Map.Poly.filter_keys (PCSP.Problem.kind_map_of p)
      ~f:(Map.Poly.mem (PCSP.Problem.senv_of p))
    |> Map.Poly.filter ~f:(fun k -> not (Ast.Kind.is_ord k))
  in
  let desc = function
    | Ast.Kind.NWF (n, (l, r)) ->
        sprintf "NWF %s %s %s"
          (Ast.Ident.name_of_tvar n.name)
          (Ast.Ident.name_of_tvar l) (Ast.Ident.name_of_tvar r)
    | Ast.Kind.Parity (n, (l, r)) ->
        sprintf "Parity %s %s %s"
          (Ast.Ident.name_of_tvar n.name)
          (Ast.Ident.name_of_tvar l) (Ast.Ident.name_of_tvar r)
    | k -> Ast.Kind.short_str_of k
  in
  let family = function
    | Ast.Kind.NWF (n, _) | Ast.Kind.Parity (n, _) -> Some n
    | _ -> None
  in
  match read input with
  | Error e -> report name false ("cannot read the input: " ^ String.prefix e 90)
  | Ok p1 -> (
      match
        try Ok (Printer.Smtlib2.of_pcsp ~id:None p1)
        with e -> Error (Exn.to_string e)
      with
      | Error e -> report name false ("cannot print: " ^ String.prefix e 90)
      | Ok s1 -> (
          match read s1 with
          | Error e ->
              report name false ("printed form does not read: " ^ String.prefix e 90)
          | Ok p2 ->
              let k1 = kinds p1 and k2 = kinds p2 in
              let same_names = Set.equal (Map.key_set k1) (Map.key_set k2) in
              let bad =
                Map.Poly.to_alist k1
                |> List.filter ~f:(fun (v, a) ->
                    match Map.Poly.find k2 v with
                    | None -> true
                    | Some b -> (
                        (not (String.equal (desc a) (desc b)))
                        ||
                        match (family a, family b) with
                        | Some n1, Some n2 -> not (SMT.Smtlib2.same_nwf n1 n2)
                        | _ -> false))
              in
              if same_names && List.is_empty bad && not (Map.is_empty k1) then
                report name true
                  (sprintf "%d kinded unknowns kept: %s" (Map.length k1)
                     (String.concat ~sep:", "
                     @@ List.map (Map.Poly.data k1) ~f:desc))
              else
                report name false
                  (sprintf "kinds before: [%s]; after: [%s]"
                     (String.concat ~sep:", " @@ List.map (Map.Poly.data k1) ~f:desc)
                     (String.concat ~sep:", " @@ List.map (Map.Poly.data k2) ~f:desc))))

(* the SMT-LIB2 reader takes a file and raises, so a negative test writes one *)
let smt2_rejects name input =
  let name = sprintf "smt2 rejects %s" name in
  let tmp = Filename_unix.temp_file "round_trip_neg" ".smt2" in
  Out_channel.write_all tmp ~data:input;
  let res =
    try Ok (PCSP.Parser.from_smt2_file ~print:print_none ~inline:true tmp)
    with e -> Error (Exn.to_string e)
  in
  Sys_unix.remove tmp;
  match res with
  | Error _ -> report name true "rejected"
  | Ok p ->
      report name false
        (match PCSP.Problem.clauses_of_opt p with
        | Some cs -> sprintf "accepted, read as %d clauses" (Set.length cs)
        | None -> "accepted, read as a problem not yet in CNF")

let test_lts_input_file_lifetime () =
  if Stdlib.Sys.file_exists "/proc/self/fd" then begin
    let descriptors () = Array.length (Stdlib.Sys.readdir "/proc/self/fd") in
    let file = Stdlib.Filename.temp_file "coar-lts-lifetime-" ".t2" in
    let saved_gc = Stdlib.Gc.get () in
    Exn.protect
      ~finally:(fun () ->
        Stdlib.Gc.set saved_gc;
        Stdlib.Sys.remove file)
      ~f:(fun () ->
        Stdlib.Gc.set
          { saved_gc with minor_heap_size = max saved_gc.minor_heap_size (2 * 1024 * 1024) };
        let valid = "START: start;\nFROM: start;\nskip;\nTO: finish;\n" in
        let cases =
          [ ("valid", valid);
            ("parser-error", "START:");
            ("lexer-error", "@");
            ("io-error", "") ]
        in
        List.iter [ false; true ] ~f:(fun bv_mode ->
            let reference =
              match LTS.Parser.from_string
                      ~integers:(Ast.IntegerReading.of_bit_vector bv_mode) valid with
              | Ok lts -> LTS.Problem.str_of_lts lts
              | Error e -> failwith (Error.to_string_hum e)
            in
            List.iter cases ~f:(fun (name, source) ->
                Out_channel.write_all file ~data:source;
                Stdlib.Gc.full_major ();
                let before = descriptors () in
                let first_outcome = ref "" in
                for call = 1 to 12 do
                  let input =
                    if String.equal name "io-error" then Stdlib.Filename.dirname file
                    else file
                  in
                  let outcome, correct =
                    try
                      match LTS.Parser.from_file
                        ~integers:(Ast.IntegerReading.of_bit_vector bv_mode) input with
                      | Ok lts ->
                          ("ok", String.equal name "valid"
                                 && String.equal reference (LTS.Problem.str_of_lts lts))
                      | Error e ->
                          let message = Error.to_string_hum e in
                          ("error:" ^ message,
                           (String.equal name "parser-error"
                            || String.equal name "lexer-error")
                           && String.is_substring message ~substring:"syntax error")
                    with exn ->
                      let message = Exn.to_string exn in
                      ("exception:" ^ message,
                       String.equal name "io-error"
                       && String.is_substring message ~substring:"Is a directory")
                  in
                  if call = 1 then first_outcome := outcome;
                  report (sprintf "LTS file %s bv=%b call=%d outcome" name bv_mode call)
                    correct outcome
                done;
                let growth = descriptors () - before in
                printf "lts-file-lifetime: %s bv=%b growth=%d first-outcome=%s\n%!"
                  name bv_mode growth !first_outcome;
                report (sprintf "LTS file %s bv=%b closes immediately" name bv_mode)
                  (growth = 0) (sprintf "descriptor growth=%d" growth))))
  end else printf "lts-file-lifetime: skipped (requires /proc/self/fd)\n%!"

let test_lts_concurrent_modes () =
  let assignments =
    List.init 128 ~f:(fun i -> sprintf "x%d := x%d + 1;" i i)
    |> String.concat ~sep:"\n"
  in
  let source =
    sprintf "START: start;\nFROM: start;\n%s\nTO: finish;\n" assignments
  in
  let read bv_mode =
    match
      LTS.Parser.from_string
        ~integers:(Ast.IntegerReading.of_bit_vector bv_mode)
        source
    with
    | Ok lts -> LTS.Problem.str_of_lts lts
    | Error error -> "ERROR: " ^ Error.to_string_hum error
  in
  let expected_int = read false and expected_bv = read true in
  let start = Atomic.make false in
  let worker bv_mode expected =
    while not (Atomic.get start) do
      Domain.cpu_relax ()
    done;
    List.init 40 ~f:(fun _ -> String.equal expected (read bv_mode))
    |> List.for_all ~f:Fn.id
  in
  let int_worker = Domain.spawn (fun () -> worker false expected_int) in
  let bv_worker = Domain.spawn (fun () -> worker true expected_bv) in
  Atomic.set start true;
  let int_ok = Domain.join int_worker and bv_ok = Domain.join bv_worker in
  report "LTS concurrent parser modes stay isolated"
    (int_ok && bv_ok && not (String.equal expected_int expected_bv))
    (sprintf "int=%b bv=%b distinct=%b" int_ok bv_ok
       (not (String.equal expected_int expected_bv)))

let test_lts_qelim_memo_isolation () =
  let parent = LTS.Problem.qelim_records () in
  let child = Domain.join (Domain.spawn LTS.Problem.qelim_records) in
  report "LTS qelim memo is domain-local" (not (phys_equal parent child))
    "a child starts with its own memo"

let test_lts_nondet_names_concurrent () =
  let workers =
    List.init 4 ~f:(fun _ ->
        Domain.spawn (fun () ->
            List.init 100 ~f:(fun _ ->
                LTS.Problem.mk_nondet None |> Ast.Ident.name_of_tvar)))
  in
  let names = List.concat_map workers ~f:Domain.join in
  let unique = String.Set.of_list names in
  report "LTS concurrent nondet names are unique"
    (List.length names = Set.length unique)
    (sprintf "%d allocations, %d distinct" (List.length names)
       (Set.length unique))

let test_probabilistic_input_file_lifetime () =
  if Stdlib.Sys.file_exists "/proc/self/fd" then begin
    let descriptors () = Array.length (Stdlib.Sys.readdir "/proc/self/fd") in
    let file = Stdlib.Filename.temp_file "coar-prob-lifetime-" ".input" in
    let saved_gc = Stdlib.Gc.get () in
    Exn.protect
      ~finally:(fun () ->
        Stdlib.Gc.set saved_gc;
        Stdlib.Sys.remove file)
      ~f:(fun () ->
        Stdlib.Gc.set
          { saved_gc with minor_heap_size = max saved_gc.minor_heap_size (2 * 1024 * 1024) };
        let apis =
          [ ( "pgcl-program", "real x; x := 1; ?Ex [x]",
              (fun ~print file -> Result.map (PGCL.Util.from_file ~print file)
                  ~f:(fun ps -> String.concat ~sep:"\n" (List.map ps ~f:PGCL.PgclSyntax.Program.str_of))),
              (fun source -> Result.map (PGCL.Util.from_string ~print:print_none source)
                  ~f:(fun ps -> String.concat ~sep:"\n" (List.map ps ~f:PGCL.PgclSyntax.Program.str_of))) );
            ( "sgcl-program", "x := 1; return x",
              (fun ~print file -> Result.map (SGCL.Util.from_file ~print file)
                  ~f:SGCL.SgclSyntax.Program.str_of),
              (fun source -> Result.map (SGCL.Util.from_string ~print:print_none source)
                  ~f:SGCL.SgclSyntax.Program.str_of) );
            ( "pgcl-expr", "1 + 2",
              (fun ~print file -> Result.map (PGCL.Util.expr_from_file ~print file)
                  ~f:Ast.LogicOld.Term.str_of),
              (fun source -> Result.map (PGCL.Util.expr_from_string ~print:print_none source)
                  ~f:Ast.LogicOld.Term.str_of) );
            ( "sgcl-expr", "1 + 2",
              (fun ~print file -> Result.map (SGCL.Util.expr_from_file ~print file)
                  ~f:Ast.LogicOld.Term.str_of),
              (fun source -> Result.map (SGCL.Util.expr_from_string ~print:print_none source)
                  ~f:Ast.LogicOld.Term.str_of) ) ]
        in
        List.iter apis ~f:(fun (api, valid, read_file, read_string) ->
            let reference =
              match read_string valid with
              | Ok diagnostic -> diagnostic
              | Error e -> failwith (Error.to_string_hum e)
            in
            let cases =
              [ ("valid", valid); ("parser-error", "(");
                ("lexer-error", "@"); ("callback-error", valid);
                ("io-error", "") ]
            in
            List.iter cases ~f:(fun (name, source) ->
                Out_channel.write_all file ~data:source;
                Stdlib.Gc.full_major ();
                let before = descriptors () in
                let first_outcome = ref "" in
                for call = 1 to 12 do
                  let input =
                    if String.equal name "io-error" then Stdlib.Filename.dirname file
                    else file
                  in
                  let print =
                    if String.equal name "callback-error" then fun _ ->
                      failwith "prob-reader-callback"
                    else fun message -> print_none message
                  in
                  let outcome, correct =
                    try
                      match read_file ~print input with
                      | Ok diagnostic ->
                          ("ok", String.equal name "valid"
                                 && String.equal reference diagnostic)
                      | Error e ->
                          let message = Error.to_string_hum e in
                          ("error:" ^ message,
                           (String.equal name "parser-error"
                            || String.equal name "lexer-error")
                           && String.is_substring message ~substring:"syntax error")
                    with exn ->
                      let message = Exn.to_string exn in
                      ("exception:" ^ message,
                       (String.equal name "io-error"
                        && String.is_substring message ~substring:"Is a directory")
                       || (String.equal name "callback-error"
                           && String.is_substring message ~substring:"prob-reader-callback"))
                  in
                  if call = 1 then first_outcome := outcome;
                  report (sprintf "Prob file %s %s call=%d outcome" api name call)
                    correct outcome
                done;
                let growth = descriptors () - before in
                printf "prob-file-lifetime: %s %s growth=%d first-outcome=%s\n%!"
                  api name growth !first_outcome;
                report (sprintf "Prob file %s %s closes immediately" api name)
                  (growth = 0) (sprintf "descriptor growth=%d" growth))))
  end else printf "prob-file-lifetime: skipped (requires /proc/self/fd)\n%!"

let test_fixpoint_input_file_lifetime () =
  if Stdlib.Sys.file_exists "/proc/self/fd" then begin
    let descriptors () = Array.length (Stdlib.Sys.readdir "/proc/self/fd") in
    let file = Stdlib.Filename.temp_file "coar-fixpoint-lifetime-" ".input" in
    let saved_gc = Stdlib.Gc.get () in
    Exn.protect
      ~finally:(fun () ->
        Stdlib.Gc.set saved_gc;
        Stdlib.Sys.remove file)
      ~f:(fun () ->
        Stdlib.Gc.set
          { saved_gc with minor_heap_size = max saved_gc.minor_heap_size (2 * 1024 * 1024) };
        let apis =
          [ ( "muclp", "P 0 where P (x: int): bool =mu x >= 0;",
              (fun ~print file -> Result.map (MuCLP.Util.from_file ~print file)
                  ~f:MuCLP.Problem.str_of),
              (fun source -> Result.map (MuCLP.Util.from_string ~print:print_none source)
                  ~f:MuCLP.Problem.str_of) );
            ( "qfl", "F 0.0 <= 1.0 where F (x: real): real =mu x;",
              (fun ~print file -> Result.map (QFL.Util.from_file ~print file)
                  ~f:(fun problems -> sprintf "%d:%s" (List.length problems)
                        (String.concat ~sep:"\n" (List.map problems ~f:QFL.Problem.str_of)))),
              (fun source -> Result.map (QFL.Util.from_string ~print:print_none source)
                  ~f:(fun problems -> sprintf "%d:%s" (List.length problems)
                        (String.concat ~sep:"\n" (List.map problems ~f:QFL.Problem.str_of)))) ) ]
        in
        List.iter apis ~f:(fun (api, valid, read_file, read_string) ->
            let cases =
              [ ("valid", valid); ("parser-error", "(");
                ("lexer-error", "@"); ("callback-error", valid);
                ("io-error", "") ]
              @ if String.equal api "qfl" then
                  [("tuple-fallback", "F 0.0 <= [1.0; 2.0] where F (x: real): real =mu x;")]
                else []
            in
            List.iter cases ~f:(fun (name, source) ->
                let reference =
                  if String.equal name "valid" || String.equal name "tuple-fallback" then
                    match read_string source with
                    | Ok diagnostic -> diagnostic
                    | Error e -> failwith (Error.to_string_hum e)
                  else ""
                in
                let callbacks = ref 0 in
                Out_channel.write_all file ~data:source;
                Stdlib.Gc.full_major ();
                let before = descriptors () in
                let first_outcome = ref "" in
                for call = 1 to 12 do
                  let input =
                    if String.equal name "io-error" then Stdlib.Filename.dirname file
                    else file
                  in
                  let print =
                    if String.equal name "callback-error" then fun _ ->
                      incr callbacks;
                      failwith "fixpoint-reader-callback"
                    else fun message -> print_none message
                  in
                  let outcome, correct =
                    try
                      match read_file ~print input with
                      | Ok diagnostic ->
                          ("ok", (String.equal name "valid" || String.equal name "tuple-fallback")
                                 && String.equal reference diagnostic
                                 && (not (String.equal api "qfl")
                                     || String.is_prefix diagnostic
                                          ~prefix:(if String.equal name "tuple-fallback" then "2:" else "1:")))
                      | Error e ->
                          let message = Error.to_string_hum e in
                          ("error:" ^ message,
                           (String.equal name "parser-error"
                            || String.equal name "lexer-error")
                           && String.is_substring message ~substring:"syntax error")
                    with exn ->
                      let message = Exn.to_string exn in
                      ("exception:" ^ message,
                       (String.equal name "io-error"
                        && String.is_substring message ~substring:"Is a directory")
                       || (String.equal name "callback-error"
                           && String.is_substring message ~substring:"fixpoint-reader-callback"
                           && !callbacks > 0))
                  in
                  if call = 1 then first_outcome := outcome;
                  report (sprintf "Fixpoint file %s %s call=%d outcome" api name call)
                    correct outcome
                done;
                let growth = descriptors () - before in
                printf "fixpoint-file-lifetime: %s %s growth=%d first-outcome=%s\n%!"
                  api name growth !first_outcome;
                printf "fixpoint-file-callbacks: %s %s count=%d\n%!" api name !callbacks;
                report (sprintf "Fixpoint file %s %s closes immediately" api name)
                  (growth = 0) (sprintf "descriptor growth=%d" growth))))
  end else printf "fixpoint-file-lifetime: skipped (requires /proc/self/fd)\n%!"

let test_graph_input_file_lifetime () =
  if Stdlib.Sys.file_exists "/proc/self/fd" then begin
    let descriptors () = Array.length (Stdlib.Sys.readdir "/proc/self/fd") in
    let file = Stdlib.Filename.temp_file "coar-graph-lifetime-" ".input" in
    let saved_gc = Stdlib.Gc.get () in
    let plts_input =
      "(declare-const L0 Int)\n(declare-const L1 Int)\n\
       (define-fun cfg_init ((pc Int) (src Int) (rel Bool)) Bool true)\n\
       (define-fun cfg_trans2 ((pc1 Int) (src Int) (pc2 Int) (dst Int) (rel Bool)) Bool true)\n\
       (define-fun init_run ((pc Int) (x Int)) Bool (= (cfg_init pc L0 (= x 0)) true))\n\
       (define-fun next_run ((pc1 Int) (x1 Int) (pc2 Int) (x2 Int)) Bool\n\
         (= (cfg_trans2 pc1 L0 pc2 L1 (= x2 (+ x1 1))) true))"
    in
    let ba_input =
      "never { s_init: if :: 1 -> goto accept_end fi; accept_end: skip }"
    in
    let plts_shape (locs, (proc, args, src, rel), nexts) =
      let open Ast.LogicOld in
      let names args = List.map args ~f:(fun (v, _) -> Ast.Ident.name_of_tvar v) in
      let ints args = List.for_all args ~f:(fun (_, sort) -> Term.is_int_sort sort) in
      let shape =
        Set.length locs = 2
        && Set.mem locs (Ast.Ident.Tvar "L0") && Set.mem locs (Ast.Ident.Tvar "L1")
        && String.equal proc "run" && String.equal src "L0"
        && Poly.equal (names args) ["x"] && ints args
        && match nexts with
           | [(proc, before, after, edges)] ->
               String.equal proc "run" && Poly.equal (names before) ["x1"]
               && Poly.equal (names after) ["x2"] && ints before && ints after
               && (match Set.to_list edges with
                   | [(src, dst, _)] -> String.equal src "L0" && String.equal dst "L1"
                   | _ -> false)
           | _ -> false
      in
      let diagnostics =
        Formula.str_of rel :: List.concat_map nexts ~f:(fun (_, _, _, edges) ->
            List.map (Set.to_list edges) ~f:(fun (_, _, rel) -> Formula.str_of rel))
      in
      (if shape then "shape-ok:" else "shape-bad:")
      ^ String.concat ~sep:";" diagnostics
    in
    let ba_shape ba =
      let open C.CSyntax.BuchiAutomaton in
      let states, init, finals, graph = let_ba ba in
      let shape =
        states = 2 && Array.length graph = 2 && Set.length finals = 1
        && not (Set.mem finals init)
        && (match Set.to_list finals with
            | [final] ->
                (match graph.(init), graph.(final) with
                 | [(dst, cond)], [(dst', cond')] ->
                     dst = final && dst' = final
                     && Ast.LogicOld.Formula.is_true cond
                     && Ast.LogicOld.Formula.is_true cond'
                 | _ -> false)
            | _ -> false)
      in
      (if shape then "shape-ok:" else "shape-bad:")
      ^ string_of ~printer:(fun phi -> Ast.LogicOld.Formula.str_of phi) ba
    in
    Exn.protect
      ~finally:(fun () -> Stdlib.Gc.set saved_gc; Stdlib.Sys.remove file)
      ~f:(fun () ->
        Stdlib.Gc.set
          { saved_gc with minor_heap_size = max saved_gc.minor_heap_size (2 * 1024 * 1024) };
        let apis =
          [ ("plts", plts_input,
             (fun ~print file -> Result.map (PLTS.Parser.from_file ~print file) ~f:plts_shape),
             (fun source -> Result.map (PLTS.Parser.from_string ~print:print_none source) ~f:plts_shape));
            ("ba", ba_input,
             (fun ~print:_ file -> Result.map_error (C.BaParser.from_file file) ~f:Error.of_string
                                  |> fun result -> Result.map result ~f:ba_shape),
             (fun source -> Result.map_error (C.BaParser.from_string source) ~f:Error.of_string
                            |> fun result -> Result.map result ~f:ba_shape)) ]
        in
        List.iter apis ~f:(fun (api, valid, read_file, read_string) ->
            let reference = match read_string valid with
              | Ok value -> value
              | Error e -> failwith (Error.to_string_hum e)
            in
            let cases =
              [ ("valid", valid); ("parser-error", "("); ("io-error", "") ]
              @ if String.equal api "plts" then
                  [("semantic-error", ""); ("callback-error", valid)]
                else
                  [("lexer-error", "@"); ("missing-initial", "never { state: skip }");
                   ("ambiguous-initial", "never { a_init: skip b_init: skip }")]
            in
            List.iter cases ~f:(fun (name, source) ->
                Out_channel.write_all file ~data:source;
                Stdlib.Gc.full_major ();
                let before = descriptors () in
                let major_before = (Stdlib.Gc.quick_stat ()).major_collections in
                let first_outcome = ref "" in
                for call = 1 to 12 do
                  let input = if String.equal name "io-error" then Stdlib.Filename.dirname file else file in
                  let print = if String.equal name "callback-error" then fun _ -> failwith "graph-reader-callback"
                              else fun message -> print_none message in
                  let outcome, correct =
                    try match read_file ~print input with
                    | Ok value -> ("ok", String.equal name "valid"
                                          && String.is_prefix value ~prefix:"shape-ok:"
                                          && String.equal reference value)
                    | Error e ->
                        let message = Error.to_string_hum e in
                        ("error:" ^ message,
                         String.equal api "ba"
                         && (match name with
                             | "parser-error" | "lexer-error" -> String.is_substring message ~substring:"syntax error"
                             | "missing-initial" -> String.equal message "can't find an initial state"
                             | "ambiguous-initial" -> String.equal message "initial state is anbiguous"
                             | _ -> false))
                    with exn ->
                      let message = Exn.to_string exn in
                      let correct = match exn with
                        | SMT.Parser.Error -> String.equal api "plts" && String.equal name "parser-error"
                        (* the empty "semantic-error" input parses as a program
                           with no definitions, so the reader must refuse it for
                           having no [init_] relation, not return a system *)
                        | Failure detail -> String.equal api "plts"
                            && ((String.equal name "semantic-error"
                                 && String.equal detail "exactly one init_ definition is expected")
                                || (String.equal name "callback-error" && String.equal detail "graph-reader-callback"))
                        | Sys_error _ -> String.equal name "io-error" && String.is_substring message ~substring:"Is a directory"
                        | _ -> false
                      in ("exception:" ^ message, correct)
                  in
                  if call = 1 then first_outcome := outcome;
                  report (sprintf "Graph file %s %s call=%d outcome" api name call) correct outcome
                done;
                let growth = descriptors () - before in
                let major = (Stdlib.Gc.quick_stat ()).major_collections - major_before in
                printf "graph-file-lifetime: %s %s growth=%d first-outcome=%s\n%!" api name growth !first_outcome;
                printf "graph-file-gc: %s %s major-collections=%d\n%!" api name major;
                report (sprintf "Graph file %s %s closes immediately" api name)
                  (growth = 0) (sprintf "descriptor growth=%d" growth))))
  end else printf "graph-file-lifetime: skipped (requires /proc/self/fd)\n%!"

let test_c_input_file_lifetime () =
  if Stdlib.Sys.file_exists "/proc/self/fd" then begin
    let descriptors () = Array.length (Stdlib.Sys.readdir "/proc/self/fd") in
    let file = Stdlib.Filename.temp_file "coar-c-lifetime-" ".input" in
    let saved_gc = Stdlib.Gc.get () in
    Exn.protect
      ~finally:(fun () -> Stdlib.Gc.set saved_gc; Stdlib.Sys.remove file)
      ~f:(fun () ->
        Stdlib.Gc.set
          { saved_gc with minor_heap_size = max saved_gc.minor_heap_size (2 * 1024 * 1024) };
        let apis =
          [ ("cltl", C.Parser.from_cltl_file, C.Parser.parse_cltl);
            ("cctl", C.Parser.from_cctl_file, C.Parser.parse_cctl) ]
        in
        let cases =
          [ ("empty", "", "");
            ("parser-error", "int main(", "int main(\n");
            ("lexer-error", "@", "@\n");
            ("io-error", "", "") ]
        in
        List.iter apis ~f:(fun (api, read_file, read_string) ->
            List.iter cases ~f:(fun (name, source, normalized) ->
                let expected =
                  if String.equal name "io-error" then ""
                  else match read_string ~print:print_none normalized with
                    | Error e -> Error.to_string_hum e
                    | Ok _ -> failwith "C reader negative fixture accepted"
                in
                Out_channel.write_all file ~data:source;
                Stdlib.Gc.full_major ();
                let before = descriptors () in
                let first_outcome = ref "" in
                for call = 1 to 12 do
                  let input = if String.equal name "io-error" then Stdlib.Filename.dirname file else file in
                  let outcome, correct =
                    try match read_file ~print:print_none input with
                    | Ok _ -> ("ok", false)
                    | Error e ->
                        let message = Error.to_string_hum e in
                        ("error:" ^ message,
                         not (String.equal name "io-error") && String.equal message expected)
                    with exn ->
                      let message = Exn.to_string exn in
                      ("exception:" ^ message,
                       String.equal name "io-error"
                       && (match exn with
                           | Sys_error _ -> String.is_substring message ~substring:"Is a directory"
                           | _ -> false))
                  in
                  if call = 1 then first_outcome := outcome;
                  report (sprintf "C file %s %s call=%d outcome" api name call) correct outcome
                done;
                let growth = descriptors () - before in
                printf "c-file-lifetime: %s %s growth=%d first-outcome=%s\n%!" api name growth !first_outcome;
                report (sprintf "C file %s %s closes immediately" api name)
                  (growth = 0) (sprintf "descriptor growth=%d" growth))))
  end else printf "c-file-lifetime: skipped (requires /proc/self/fd)\n%!"

let test_hosat_input_file_lifetime () =
  if Stdlib.Sys.file_exists "/proc/self/fd" then begin
    let descriptors () = Array.length (Stdlib.Sys.readdir "/proc/self/fd") in
    let file = Stdlib.Filename.temp_file "coar-hosat-lifetime-" ".hosat" in
    let saved_gc = Stdlib.Gc.get () in
    let open Ast.Logic in
    let x = Ast.Ident.Tvar "x" and y = Ast.Ident.Tvar "y" in
    let f = Ast.Ident.Tvar "f" and g = Ast.Ident.Tvar "g" in
    let bool_sort = BoolTerm.SBool in
    let arrow_sort = Sort.mk_arrow bool_sort bool_sort in
    let bool_expected =
      Term.mk_bind Forall x bool_sort
        (Term.mk_bind Exists y bool_sort
           (BoolTerm.neq_of bool_sort (Term.mk_var x) (Term.mk_var y)))
    in
    let arrow_expected =
      Term.mk_bind Forall f arrow_sort
        (Term.mk_bind Exists g arrow_sort
           (Term.mk_bind Forall x bool_sort
              (BoolTerm.neq_of bool_sort
                 (Term.mk_app (Term.mk_var f) (Term.mk_var x))
                 (Term.mk_app (Term.mk_var g) (Term.mk_var x)))))
    in
    Exn.protect
      ~finally:(fun () -> Stdlib.Gc.set saved_gc; Stdlib.Sys.remove file)
      ~f:(fun () ->
        Stdlib.Gc.set
          { saved_gc with minor_heap_size = max saved_gc.minor_heap_size (2 * 1024 * 1024) };
        let cases =
          [ ("valid-bool", "_forall x : bool. _exists y : bool. (x () <> y ())", Some bool_expected);
            ("valid-arrow", "_forall f : bool -> bool. _exists g : bool -> bool. _forall x : bool. (f(x) <> g(x))", Some arrow_expected);
            ("parser-error", "_forall", None);
            ("lexer-error", "@", None);
            ("comment-error", "(*", None);
            ("semantic-error", "$audit_missing(1) = 1", None);
            ("io-error", "", None) ]
        in
        List.iter cases ~f:(fun (name, source, expected) ->
            Out_channel.write_all file ~data:source;
            Stdlib.Gc.full_major ();
            let before = descriptors () in
            let first_outcome = ref "" in
            for call = 1 to 12 do
              let input = if String.equal name "io-error" then Stdlib.Filename.dirname file else file in
              let outcome, correct =
                try
                  let term = HOSAT.Problem.term_of (HOSAT.Problem.from_hosat_file input) in
                  ("ok:" ^ ExtTerm.str_of term,
                   match expected with Some target -> Poly.equal term target | None -> false)
                with exn ->
                  let message = Exn.to_string exn in
                  let correct = match exn with
                    | Ast.RtypeParser.Error -> String.equal name "parser-error"
                    | Failure detail ->
                        (String.equal name "lexer-error" && String.equal detail "Lexical error")
                        || (String.equal name "comment-error" && String.equal detail "unterminated comment")
                        || (String.equal name "semantic-error" && String.equal detail "unbound function variable: audit_missing")
                    | Sys_error _ -> String.equal name "io-error" && String.is_substring message ~substring:"Is a directory"
                    | _ -> false
                  in ("exception:" ^ message, correct)
              in
              if call = 1 then first_outcome := outcome;
              report (sprintf "HOSAT file %s call=%d outcome" name call) correct outcome
            done;
            let growth = descriptors () - before in
            printf "hosat-file-lifetime: %s growth=%d first-outcome=%s\n%!" name growth !first_outcome;
            report (sprintf "HOSAT file %s closes immediately" name)
              (growth = 0) (sprintf "descriptor growth=%d" growth)))
  end else printf "hosat-file-lifetime: skipped (requires /proc/self/fd)\n%!"

let test_dimacs_input_file_lifetime () =
  if Stdlib.Sys.file_exists "/proc/self/fd" then begin
    let descriptors () = Array.length (Stdlib.Sys.readdir "/proc/self/fd") in
    let file = Stdlib.Filename.temp_file "coar-dimacs-lifetime-" ".input" in
    let saved_gc = Stdlib.Gc.get () in
    let write_gzip source =
      let channel = Gzip.open_out file in
      Exn.protect ~finally:(fun () -> Gzip.close_out channel)
        ~f:(fun () -> Gzip.output_substring channel source 0 (String.length source))
    in
    let clauses = [ ([ "2" ], [ "1" ]); ([], [ "2" ]) ] in
    let quantifiers = [ Either.First [ "1" ]; Either.Second ([ "2" ], Some [ "1" ]) ] in
    let apis =
      [ ("sat-plain", false, [], "",
         (fun ~print path -> ([], SAT.Problem.clauses_of (SAT.Problem.from_dimacs_file ~print path))));
        ("sat-gzip", true, [], "",
         (fun ~print path -> ([], SAT.Problem.clauses_of (SAT.Problem.from_gzipped_dimacs_file ~print path))));
        ("dqsat-plain", false, quantifiers, "a 1 0\nd 2 1 0\n",
         (fun ~print path -> let DQSAT.Problem.DQSAT (qs, cs) = DQSAT.Problem.from_dqdimacs_file ~print path in (qs, cs)));
        ("dqsat-gzip", true, quantifiers, "a 1 0\nd 2 1 0\n",
         (fun ~print path -> let DQSAT.Problem.DQSAT (qs, cs) = DQSAT.Problem.from_gzipped_dqdimacs_file ~print path in (qs, cs))) ]
    in
    Exn.protect
      ~finally:(fun () -> Stdlib.Gc.set saved_gc; Stdlib.Sys.remove file)
      ~f:(fun () ->
        Stdlib.Gc.set
          { saved_gc with minor_heap_size = max saved_gc.minor_heap_size (2 * 1024 * 1024) };
        List.iter apis ~f:(fun (api, gzip, qs, prefix, read_file) ->
            let valid = "p cnf 2 2\n" ^ prefix ^ "1 -2 0\n2 0" in
            let cases =
              [ ("valid-unterminated", valid, Some (qs, clauses));
                ("valid-terminated", valid ^ "\n", Some (qs, clauses));
                ("empty-clause", "p cnf 0 1\n0", Some ([], [ ([], []) ]));
                ("parser-error", "-0 0", None);
                ("eof-error", "1", None);
                ("callback-error", "p cnf 2 9\n" ^ prefix ^ "1 -2 0\n2 0", None);
                ("io-error", "", None) ]
              @ if gzip then [ ("gzip-header-error", "not gzip", None); ("gzip-crc-error", valid, None) ] else []
            in
            List.iter cases ~f:(fun (name, source, expected) ->
                if gzip && not (String.equal name "gzip-header-error") then write_gzip source
                else Out_channel.write_all file ~data:source;
                if String.equal name "gzip-crc-error" then begin
                  let bytes = Stdlib.Bytes.of_string (In_channel.read_all file) in
                  let offset = Stdlib.Bytes.length bytes - 8 in
                  Stdlib.Bytes.set bytes offset (Char.of_int_exn (Char.to_int (Stdlib.Bytes.get bytes offset) lxor 1));
                  Out_channel.write_all file ~data:(Stdlib.Bytes.to_string bytes)
                end;
                Stdlib.Gc.full_major ();
                let before = descriptors () in
                let callbacks = ref 0 and diagnostic_ok = ref true in
                let first_outcome = ref "" in
                for call = 1 to 12 do
                  let input = if String.equal name "io-error" then Stdlib.Filename.dirname file else file in
                  let print message =
                    if String.equal name "callback-error" then begin
                      incr callbacks;
                      diagnostic_ok := !diagnostic_ok && String.equal (Lazy.force message) "the header declares 9 clauses and the file has 2";
                      failwith "dimacs-reader-callback"
                    end else print_none message
                  in
                  let outcome, correct =
                    try
                      let value = read_file ~print input in
                      ("ok:explicit-shape", match expected with Some target -> Poly.equal value target | None -> false)
                    with exn ->
                      let message = Exn.to_string exn in
                      let correct = match exn with
                        | Failure detail ->
                            (String.equal name "parser-error" && String.equal detail "-0 is not a literal: -0 0")
                            || (String.equal name "eof-error" && String.equal detail "the last clause is not terminated by 0: 1")
                            || (String.equal name "callback-error" && String.equal detail "dimacs-reader-callback" && !callbacks = call && !diagnostic_ok)
                        | Sys_error _ -> String.equal name "io-error" && String.is_substring message ~substring:"Is a directory"
                        | Gzip.Error _ -> gzip && (String.equal name "gzip-header-error" || String.equal name "gzip-crc-error")
                        | _ -> false
                      in ("exception:" ^ message, correct)
                  in
                  if call = 1 then first_outcome := outcome;
                  report (sprintf "DIMACS file %s %s call=%d outcome" api name call) correct outcome
                done;
                let growth = descriptors () - before in
                printf "dimacs-file-lifetime: %s %s growth=%d first-outcome=%s\n%!" api name growth !first_outcome;
                printf "dimacs-file-callbacks: %s %s count=%d\n%!" api name !callbacks;
                report (sprintf "DIMACS file %s %s closes immediately" api name)
                  (growth = 0) (sprintf "descriptor growth=%d" growth))))
  end else printf "dimacs-file-lifetime: skipped (requires /proc/self/fd)\n%!"

(* A diagnostic can fail before a manual close.  Run each group in its own
   process so a deliberately closed stderr and parser globals cannot affect
   the other tests.  Parent reports receive only materialized observations. *)
let test_diagnostic_input_file_lifetime () =
  if Stdlib.Sys.file_exists "/proc/self/fd" then begin
    let apis =
      [ ("hors", "%BEGING\n%ENDG\n%BEGINA\n%ENDA\n", "%BEGING", "@",
         (fun path ->
           let p = HOMC.Problem.from_hors_file ~print:print_none path in
           Poly.equal p (HOMC.Problem.RSFD ([], [], Automata.TreeAutomaton.TTA []))));
        ("ehmtt", "%BEGING\n%ENDG\n%BEGINA\n%ENDA\n%BEGINT\nS : q.\n%ENDT\n", "%BEGING", "@",
         (fun path ->
           let p = HOMC.Problem.from_ehmtt_file ~print:print_none path in
           Poly.equal p (HOMC.Problem.EHMTT ([], [], (Ast.Ident.Tvar "S", HOMC.RefType.Base (Ast.Ident.Tvar "q"))))));
        ("pcsp-smt", "(set-logic HORN)", "(", "\"unterminated",
         (fun path ->
           Set.is_empty (PCSP.Problem.formulas_of (PCSP.Parser.from_smt2_file ~print:print_none ~inline:true path))));
        ("pcsp-clp", "", "p(", "@",
         (fun path ->
           Set.is_empty (PCSP.Problem.formulas_of (PCSP.Parser.from_clp_file ~print:print_none path)))) ]
    in
    List.iter apis ~f:(fun (api, valid, malformed, lexical, read_file) ->
        List.iter [ ("valid", valid, false); ("parser-error", malformed, false);
                    ((if String.equal api "pcsp-smt" then "semantic-error" else "lexer-error"), lexical, false); ("io-error", "", false);
                    ("diagnostic-parser-error", malformed, true);
                    ("diagnostic-io-error", "", true) ]
          ~f:(fun (name, source, broken_stderr) ->
            let file = Stdlib.Filename.temp_file "coar-diagnostic-lifetime-" ".input" in
            Exn.protect ~finally:(fun () -> Stdlib.Sys.remove file) ~f:(fun () ->
                Out_channel.write_all file ~data:source;
                Stdlib.flush_all ();
                let input, output = Reader_os.pipe () in
                let pid = Reader_os.fork () in
                if pid = 0 then begin
                  Reader_os.close input;
                  let channel = Reader_os.out_channel_of_descr output in
                  let observations =
                    try
                      if broken_stderr then Stdlib.close_out Stdlib.stderr;
                      let diagnostic_probe =
                        if not broken_stderr then true
                        else
                          try
                            Common.Util.LexingHelper.print_error_information (Lexing.from_string ""); false
                          with Sys_error detail -> String.is_substring detail ~substring:"Bad file descriptor"
                      in
                      let gc = Stdlib.Gc.get () in
                      Stdlib.Gc.set { gc with minor_heap_size = max gc.minor_heap_size (2 * 1024 * 1024) };
                      Stdlib.Gc.full_major ();
                      let descriptors () = Array.length (Stdlib.Sys.readdir "/proc/self/fd") in
                      let before = descriptors () in
                      let outcomes = List.init 12 ~f:(fun _ ->
                          let path = if String.is_suffix name ~suffix:"io-error" then Stdlib.Filename.dirname file else file in
                          try
                            let shape = read_file path in
                            (String.equal name "valid" && shape, "ok:explicit-shape")
                          with exn ->
                            let correct =
                              if broken_stderr then
                                match exn with Sys_error detail -> String.is_substring detail ~substring:"Bad file descriptor" | _ -> false
                              else if String.equal name "io-error" then
                                match exn with Sys_error detail -> String.is_substring detail ~substring:"Is a directory" | _ -> false
                              else if String.equal name "parser-error" then
                                match exn with HOMC.Parser.Error | PCSP.LPParser.Error | SMT.Parser.Error -> true | _ -> false
                              else if String.equal name "lexer-error" || String.equal name "semantic-error" then
                                match exn with Failure _ -> true | _ -> false
                              else false
                            in (correct, "exception:" ^ Exn.to_string exn))
                      in
                      Ok (diagnostic_probe, descriptors () - before, outcomes)
                    with exn -> Error (Exn.to_string exn)
                  in
                  Marshal.to_channel channel observations [];
                  Stdlib.flush channel;
                  Reader_os._exit 0
                end else begin
                  Reader_os.close output;
                  let channel = Reader_os.in_channel_of_descr input in
                  let observations =
                    try Marshal.from_channel channel
                    with exn -> Error ("worker protocol: " ^ Exn.to_string exn)
                  in
                  Stdlib.close_in channel;
                  let _, status = Reader_os.waitpid [] pid in
                  report (sprintf "diagnostic file %s %s worker" api name)
                    (match status with Reader_os.WEXITED 0 -> true | _ -> false) "isolated child exit";
                  match observations with
                  | Error detail -> report (sprintf "diagnostic file %s %s observations" api name) false detail
                  | Ok (probe, growth, outcomes) ->
                      report (sprintf "diagnostic file %s %s probe" api name) probe
                        (if broken_stderr then "stderr diagnostic raises Bad file descriptor" else "ordinary stderr");
                      List.iteri outcomes ~f:(fun i (correct, detail) ->
                          report (sprintf "diagnostic file %s %s call=%d outcome" api name (i + 1)) correct detail);
                      printf "diagnostic-file-lifetime: %s %s growth=%d first-outcome=%s\n%!"
                        api name growth (snd (List.hd_exn outcomes));
                      report (sprintf "diagnostic file %s %s closes immediately" api name)
                        (growth = 0) (sprintf "descriptor growth=%d" growth)
                end)))
  end else printf "diagnostic-file-lifetime: skipped (requires /proc/self/fd)\n%!"

(* Compressed parser faults are isolated before solver work, like the plain readers. *)
let test_pcsp_gzip_input_file_lifetime () =
  if Stdlib.Sys.file_exists "/proc/self/fd" then begin
    List.iter [false; true] ~f:(fun inline ->
        let api = sprintf "pcsp-gzip inline=%b" inline in
        List.iter [ ("valid-empty", "(set-logic HORN)", false);
                    ("valid-false", "(assert false)", false);
                    ("parser-error", "(", false);
                    ("semantic-error", "\"unterminated", false);
                    ("header-error", "not gzip", false);
                    ("crc-error", "(set-logic HORN)", false);
                    ("io-error", "", false);
                    ("diagnostic-parser-error", "(", true);
                    ("diagnostic-crc-error", "(set-logic HORN)", true);
                    ("diagnostic-header-error", "not gzip", true);
                    ("diagnostic-io-error", "", true) ]
          ~f:(fun (name, source, broken_stderr) ->
            let file = Stdlib.Filename.temp_file "coar-pcsp-gzip-lifetime-" ".input" in
            Exn.protect ~finally:(fun () -> Stdlib.Sys.remove file) ~f:(fun () ->
                if String.is_suffix name ~suffix:"header-error" then
                  Out_channel.write_all file ~data:source
                else begin
                  let compressed = Gzip.open_out file in
                  Exn.protect ~finally:(fun () -> Gzip.close_out compressed)
                    ~f:(fun () -> Gzip.output_substring compressed source 0 (String.length source));
                  if String.is_suffix name ~suffix:"crc-error" then begin
                    let bytes = Bytes.of_string (In_channel.read_all file) in
                    let offset = Bytes.length bytes - 8 in
                    Bytes.set bytes offset (Char.of_int_exn (Char.to_int (Bytes.get bytes offset) lxor 1));
                    Out_channel.write_all file ~data:(Bytes.to_string bytes)
                  end
                end;
                Stdlib.flush_all ();
                let input, output = Reader_os.pipe () in
                let pid = Reader_os.fork () in
                if pid = 0 then begin
                  Reader_os.close input;
                  let channel = Reader_os.out_channel_of_descr output in
                  let observations =
                    try
                      if broken_stderr then Stdlib.close_out Stdlib.stderr;
                      let diagnostic_probe =
                        if not broken_stderr then true
                        else
                          try
                            Common.Util.LexingHelper.print_error_information (Lexing.from_string ""); false
                          with Sys_error detail -> String.is_substring detail ~substring:"Bad file descriptor"
                      in
                      let gc = Stdlib.Gc.get () in
                      Stdlib.Gc.set { gc with minor_heap_size = max gc.minor_heap_size (2 * 1024 * 1024) };
                      Stdlib.Gc.full_major ();
                      let descriptors () = Array.length (Stdlib.Sys.readdir "/proc/self/fd") in
                      let before = descriptors () in
                      let outcomes = List.init 12 ~f:(fun _ ->
                          let path = if String.is_suffix name ~suffix:"io-error" then Stdlib.Filename.dirname file else file in
                          try
                            let phis = PCSP.Problem.formulas_of
                                (PCSP.Parser.from_gzipped_smt2_file ~print:print_none ~inline path) in
                            let shape =
                              if String.equal name "valid-empty" then Set.is_empty phis
                              else if String.equal name "valid-false" then
                                match Set.to_list phis with
                                | [(env, term)] -> Map.is_empty env && Ast.Logic.BoolTerm.is_false term
                                | _ -> false
                              else false
                            in
                            (shape, "ok:explicit-shape")
                          with exn ->
                            let correct =
                              if broken_stderr && (String.is_suffix name ~suffix:"parser-error" || String.is_suffix name ~suffix:"crc-error") then
                                match exn with Sys_error detail -> String.is_substring detail ~substring:"Bad file descriptor" | _ -> false
                              else if String.is_suffix name ~suffix:"io-error" then
                                match exn with Sys_error detail -> String.is_substring detail ~substring:"Is a directory" | _ -> false
                              else if String.equal name "parser-error" then
                                match exn with SMT.Parser.Error -> true | _ -> false
                              else if String.equal name "semantic-error" then
                                match exn with Failure _ -> true | _ -> false
                              else if String.is_suffix name ~suffix:"header-error" || String.equal name "crc-error" then
                                match exn with Gzip.Error _ -> true | _ -> false
                              else false
                            in (correct, "exception:" ^ Exn.to_string exn))
                      in
                      Ok (diagnostic_probe, descriptors () - before, outcomes)
                    with exn -> Error (Exn.to_string exn)
                  in
                  Marshal.to_channel channel observations [];
                  Stdlib.flush channel;
                  Reader_os._exit 0
                end else begin
                  Reader_os.close output;
                  let channel = Reader_os.in_channel_of_descr input in
                  let observations =
                    try Marshal.from_channel channel
                    with exn -> Error ("worker protocol: " ^ Exn.to_string exn)
                  in
                  Stdlib.close_in channel;
                  let _, status = Reader_os.waitpid [] pid in
                  report (sprintf "pcsp gzip file %s %s worker" api name)
                    (match status with Reader_os.WEXITED 0 -> true | _ -> false) "isolated child exit";
                  match observations with
                  | Error detail -> report (sprintf "pcsp gzip file %s %s observations" api name) false detail
                  | Ok (probe, growth, outcomes) ->
                      report (sprintf "pcsp gzip file %s %s probe" api name) probe
                        (if broken_stderr then "stderr diagnostic raises Bad file descriptor" else "ordinary stderr");
                      List.iteri outcomes ~f:(fun i (correct, detail) ->
                          report (sprintf "pcsp gzip file %s %s call=%d outcome" api name (i + 1)) correct detail);
                      printf "pcsp-gzip-file-lifetime: %s %s growth=%d first-outcome=%s\n%!"
                        api name growth (snd (List.hd_exn outcomes));
                      report (sprintf "pcsp gzip file %s %s closes immediately" api name)
                        (growth = 0) (sprintf "descriptor growth=%d" growth)
                end)))
  end else printf "pcsp-gzip-file-lifetime: skipped (requires /proc/self/fd)\n%!"

(* Compiler path, configs and Cgen functors are initialized only inside each child. *)
let test_ml_diagnostic_input_file_lifetime () =
  if Stdlib.Sys.file_exists "/proc/self/fd" then begin
    let apis =
      [ ("rcaml", (fun () ->
            let config =
              match Yojson.Safe.from_file "config/solver/rcaml.json" with
              | `List [_; json] -> Result.ok_or_failwith (RCaml.Config.of_yojson json)
              | _ -> failwith "expected RCaml configuration"
            in
            let module Cgen = RCaml.Cgen.Make (struct let config = config end) in
            fun path ->
              match Cgen.from_ml_file config.cgen_config path with
              | Ok problems -> List.is_empty problems
              | Error error -> failwith ("unexpected reader Error: " ^ Error.to_string_hum error)));
        ("effcaml", (fun () ->
            let config =
              match Yojson.Safe.from_file "config/solver/effcaml.json" with
              | `List [_; json] -> Result.ok_or_failwith (EffCaml.Config.of_yojson json)
              | _ -> failwith "expected EffCaml configuration"
            in
            let module Cgen = EffCaml.Cgen.Make (struct let config = config end) in
            fun path ->
              match Cgen.from_ml_file path with
              | Ok problems -> List.is_empty problems
              | Error error -> failwith ("unexpected reader Error: " ^ Error.to_string_hum error))) ]
    in
    List.iter apis ~f:(fun (api, make_reader) ->
        List.iter [ ("valid-empty", "", false); ("valid-value", "let x = ()", false);
                    ("parser-error", "let x =", false);
                    ("lexer-error", "(*", false);
                    ("env-error", "let x = nonexistent_value", false);
                    ("type-error", "let x : int = true", false);
                    ("scalar-control", "let x = 0", false);
                    ("io-error", "", false);
                    ("diagnostic-parser-error", "let x =", true);
                    ("diagnostic-lexer-error", "(*", true);
                    ("diagnostic-io-error", "", true) ]
          ~f:(fun (name, source, broken_stderr) ->
            let file = Stdlib.Filename.temp_file "coar-ml-diagnostic-lifetime-" ".input" in
            Exn.protect ~finally:(fun () -> Stdlib.Sys.remove file) ~f:(fun () ->
                Out_channel.write_all file ~data:source;
                Stdlib.flush_all ();
                let input, output = Reader_os.pipe () in
                let pid = Reader_os.fork () in
                if pid = 0 then begin
                  Reader_os.close input;
                  let channel = Reader_os.out_channel_of_descr output in
                  let observations =
                    try
                      Compmisc.init_path ();
                      let read_file = make_reader () in
                      if broken_stderr then Stdlib.close_out Stdlib.stderr;
                      let diagnostic_probe =
                        if not broken_stderr then true
                        else
                          try
                            Common.Util.LexingHelper.print_error_information (Lexing.from_string ""); false
                          with Sys_error detail -> String.is_substring detail ~substring:"Bad file descriptor"
                      in
                      let gc = Stdlib.Gc.get () in
                      Stdlib.Gc.set { gc with minor_heap_size = max gc.minor_heap_size (2 * 1024 * 1024) };
                      Stdlib.Gc.full_major ();
                      let descriptors () = Array.length (Stdlib.Sys.readdir "/proc/self/fd") in
                      let before = descriptors () in
                      let outcomes = List.init 12 ~f:(fun _ ->
                          let path = if String.is_suffix name ~suffix:"io-error" then Stdlib.Filename.dirname file else file in
                          try
                            let shape = read_file path in
                            ((String.equal name "valid-empty" || String.equal name "valid-value" || (String.equal api "rcaml" && String.equal name "scalar-control")) && shape, "ok:empty-problem-list")
                          with exn ->
                            let correct =
                              if broken_stderr then
                                match exn with Sys_error detail -> String.is_substring detail ~substring:"Bad file descriptor" | _ -> false
                              else if String.equal api "rcaml" then
                                (* RCaml refuses every input OCaml itself rejects, by name and with OCaml's own report,
                                   instead of letting the parser's, the lexer's, the environment's or the type
                                   checker's exception escape: the refusal is the contract, and its text must still
                                   say which of those failed. *)
                                let says =
                                  match name with
                                  | "parser-error" -> Some "Syntax error"
                                  | "lexer-error" -> Some "Comment not terminated"
                                  | "env-error" -> Some "Unbound value"
                                  | "type-error" -> Some "has type"
                                  | "io-error" -> Some "Is a directory"
                                  | _ -> None
                                in
                                match exn, says with
                                | Common.Refusal.Refused detail, Some text ->
                                    String.is_prefix detail ~prefix:"the input is not accepted by OCaml:"
                                    && String.is_substring detail ~substring:text
                                | _ -> false
                              else if String.equal name "io-error" then
                                match exn with Sys_error detail -> String.is_substring detail ~substring:"Is a directory" | _ -> false
                              else if String.equal name "parser-error" then
                                match exn with Syntaxerr.Error _ -> true | _ -> false
                              else if String.equal name "lexer-error" then
                                match exn with Lexer.Error _ -> true | _ -> false
                              else if String.equal name "env-error" then
                                match exn with Failure detail -> String.equal detail "Env.Error:" | _ -> false
                              else if String.equal name "scalar-control" && String.equal api "effcaml" then
                                match exn with Failure detail -> String.equal detail "[cgen_expr] 0 not supported" | _ -> false
                              else if String.equal name "type-error" then
                                match exn with Failure detail -> String.is_prefix detail ~prefix:"Typecore.Error:" | _ -> false
                              else false
                            in (correct, "exception:" ^ Exn.to_string exn))
                      in
                      Ok (diagnostic_probe, descriptors () - before, outcomes)
                    with exn -> Error (Exn.to_string exn)
                  in
                  Marshal.to_channel channel observations [];
                  Stdlib.flush channel;
                  Reader_os._exit 0
                end else begin
                  Reader_os.close output;
                  let channel = Reader_os.in_channel_of_descr input in
                  let observations =
                    try Marshal.from_channel channel
                    with exn -> Error ("worker protocol: " ^ Exn.to_string exn)
                  in
                  Stdlib.close_in channel;
                  let _, status = Reader_os.waitpid [] pid in
                  report (sprintf "ml diagnostic file %s %s worker" api name)
                    (match status with Reader_os.WEXITED 0 -> true | _ -> false) "isolated child exit";
                  match observations with
                  | Error detail -> report (sprintf "ml diagnostic file %s %s observations" api name) false detail
                  | Ok (probe, growth, outcomes) ->
                      report (sprintf "ml diagnostic file %s %s probe" api name) probe
                        (if broken_stderr then "stderr diagnostic raises Bad file descriptor" else "ordinary stderr");
                      List.iteri outcomes ~f:(fun i (correct, detail) ->
                          report (sprintf "ml diagnostic file %s %s call=%d outcome" api name (i + 1)) correct detail);
                      printf "ml-diagnostic-file-lifetime: %s %s growth=%d first-outcome=%s\n%!"
                        api name growth (snd (List.hd_exn outcomes));
                      report (sprintf "ml diagnostic file %s %s closes immediately" api name)
                        (growth = 0) (sprintf "descriptor growth=%d" growth)
                end)))
  end else printf "ml-diagnostic-file-lifetime: skipped (requires /proc/self/fd)\n%!"

let () =
  List.iter
    [ "(assert (P \"#dt_61\"))";
      "; #dt_61 in a comment\n(assert true)";
      "(assert (P \"#sus_28696e7429\" \"x\"\"#dt_61\"))" ]
    ~f:(fun text ->
      report "sort spelling preserves non-symbol text"
        (String.equal text (Printer.Smtlib2.readable_sort_names text))
        "literal and comment bytes are unchanged");
  let () =
    let open Ast.LogicOld in
    let saved_dt = get_dtenv () and saved_fn = get_fenv () in
    let path = Filename_unix.temp_file "round_trip_nwf_sort_name" ".smt2" in
    Exn.protect
      ~finally:(fun () ->
        Sys_unix.remove path; set_dtenv saved_dt; set_fenv saved_fn)
      ~f:(fun () ->
        let parse text =
          set_dtenv (DTEnv.mk_empty ()); set_fenv (FunEnv.mk_empty ());
          Out_channel.write_all path ~data:text;
          PCSP.Parser.from_smt2_file ~print:print_none ~inline:true path
        in
        try
          let original = parse
              "(set-logic HORN)\n(declare-fun Fab (Int) Bool)\n(declare-nwfp (|F#dt_6162| (shared) (tags (a (Int)) (b (Int)))) a b |F#dt_6162_{a,b}| (Int Int) Bool)\n(assert (Fab 0))\n(assert (forall ((x Int) (y Int)) (=> (> x y) (|F#dt_6162_{a,b}| x y))))\n(check-sat)\n" in
          let printed = Printer.Smtlib2.of_pcsp ~id:None original in
          let reread = parse printed in
          report "sort spelling keeps canonical NWF family member names"
            (Map.existsi (PCSP.Problem.kind_map_of reread) ~f:(fun ~key ~data ->
                 Map.mem (PCSP.Problem.senv_of reread) key
                 && match data with Ast.Kind.NWF _ -> true | _ -> false))
            "fresh read admits the renamed family member and retains NWF"
        with exn when not (Common.Timer.is_async exn) ->
          report "sort spelling keeps canonical NWF family member names" false
            (Exn.to_string exn))
  in
  test_ml_diagnostic_input_file_lifetime ();
  test_pcsp_gzip_input_file_lifetime ();
  test_diagnostic_input_file_lifetime ();
  test_dimacs_input_file_lifetime ();
  test_hosat_input_file_lifetime ();
  test_c_input_file_lifetime ();
  test_graph_input_file_lifetime ();
  test_fixpoint_input_file_lifetime ();
  test_probabilistic_input_file_lifetime ();
  test_lts_input_file_lifetime ();
  test_lts_concurrent_modes ();
  test_lts_qelim_memo_isolation ();
  test_lts_nondet_names_concurrent ();
  let root = Sys_unix.getcwd () in
  let file p = Filename.concat root p in
  let exists p =
    match Sys_unix.file_exists (file p) with `Yes -> true | _ -> false
  in
  (* an input that is not there must say so: a filter that drops it silently
     turns a check into one that cannot fail *)
  (* [n] is the number of inputs a list is written to hold: a list longer
     than that was cut silently, and eleven .hes inputs added to the muCLP
     list over several changes were never round-tripped *)
  let take n l =
    List.iter l ~f:(fun p ->
        if not (exists p) then report (sprintf "input %s" p) false "not found");
    if List.length l > n then
      report (sprintf "input list of %d files capped at %d" (List.length l) n) false
        "the list holds more inputs than its cap; raise the cap";
    List.take (List.filter l ~f:exists) n
  in
  printf "round trips: parse, print, parse again\n\n";
  (* one input per shape the reader has a case for, rather than many of one
     shape: a fixpoint alternation, a nested definition, a parity condition, a
     disjunctive well-foundedness, an existential *)
  List.iter
    (take 30
       [
         (* a real-valued file: the printer writes its arithmetic as
            `a <=. real(10)` and `a /. real(2)`, and until the reader was given
            those tokens a problem over reals could be printed and not read
            back.  Every other file here is integer or boolean, which is why a
            whole numeric sort could stop round-tripping unnoticed.  It must be
            a TRACKED file -- the corpus's other real-valued .hes is not in the
            repository, so pointing at it made this check fail on a fresh
            checkout with `input ... not found` *)
         "benchmarks/muCLP/simple/rot90_quadrant_rank_real_valid.hes";
         "benchmarks/muCLP/simple/flip_term.hes";
         "benchmarks/muCLP/simple/indirect_rec.hes";
         "benchmarks/muCLP/simple/dwf_disj_bug_fix.hes";
         "benchmarks/muCLP/simple/dwf_exist_bug.hes";
         "benchmarks/muCLP/simple/mu_nu.hes";
         "benchmarks/muCLP/simple/nu_mu.hes";
         "benchmarks/muCLP/simple/mu_point_invalid.hes";
         "benchmarks/muCLP/simple/array_store_read_valid.hes";
         "benchmarks/muCLP/simple/array_set_member_valid.hes";
         "benchmarks/muCLP/simple/array_countdown_valid.hes";
         "benchmarks/muCLP/simple/array_const_zero_nu_valid.hes";
         "benchmarks/muCLP/simple/array_exists_in_body_valid.hes";
         "benchmarks/muCLP/simple/array_forall_in_body_invalid.hes";
         "benchmarks/muCLP/simple/uninterpreted_function_threaded_valid.hes";
         "benchmarks/muCLP/simple/array_all_zero_nu_valid.hes";
         "benchmarks/muCLP/simple/array_fill_mu_valid.hes";
         "benchmarks/muCLP/simple/uninterpreted_predicate_declared_valid.hes";
         "benchmarks/muCLP/simple/uninterpreted_function_declared_valid.hes";
         "benchmarks/muCLP/simple/nested_pred_names_valid.hes";
         "benchmarks/muCLP/simple/nu_safety_loop_valid.hes";
         "benchmarks/muCLP/simple/parity_nu_mu_accepting_valid.hes";
         (* integer division in two rounding modes, and a nullary predicate
            applied bare: the printer writes each division's mode and the
            application as [P ()], and both must read back as they were *)
         "benchmarks/muCLP/simple/euclidean_div_negative_valid.hes";
         "benchmarks/muCLP/simple/truncated_rem_cover_invalid.hes";
         "benchmarks/muCLP/simple/bare_nullary_application_valid.hes";
         (* datatypes: the printer writes the SMT-LIB declarations the reader
            takes as a prelude, constructors in their declared order, and
            constructor, selector and tester applications that read back as
            the same functions; a nested constructor term is an argument *)
         "benchmarks/muCLP/simple/datatype_list_push_positive_valid.hes";
         "benchmarks/muCLP/simple/semgus_unreified_inc_dec_spec_valid.hes";
         (* the explicit integer-to-real conversion, spelled [to_real] and
            [int_to_real] in the file; the printer writes [int_to_real], and
            the reprint must read back as the same conversion *)
         "benchmarks/muCLP/simple/to_real_int_bound_nu_valid.hes";
         (* a formula standing as a Boolean argument, which the printer
            writes [(<phi>)] *)
         "benchmarks/muCLP/simple/boolean_term_argument_countdown_valid.hes";
         "benchmarks/muCLP/simple/boolean_term_argument_countdown_invalid.hes";
       ])
    ~f:(fun p -> muclp_round_trip (file p));
  muclp_datatype_scope_round_trips ();
  muclp_conditional_term_round_trips ();
  List.iter
    [
      (* universally quantified functions with laws, in both readers *)
      "benchmarks/muCLP/simple/law_function_ground_nu_valid.hes";
      "benchmarks/muCLP/simple/law_function_increasing_mu_valid.hes";
      "benchmarks/muCLP/simple/smt2_law_function_ground_nu_valid.smt2";
      (* both markers and an unmarked definition, an array *)
      "benchmarks/muCLP/simple/smt2_marker_successor_loop_mu_invalid.smt2";
      "benchmarks/muCLP/simple/array_fill_mu_valid.hes";
      (* a datatype, read again in this process: the reprint must declare it
         as the first read registered it *)
      "benchmarks/muCLP/simple/smt2_datatype_option_nu_valid.smt2";
      "benchmarks/muCLP/simple/smt2_datatype_option_nu_invalid.smt2";
      (* a quantified subformula occurring three times *)
      "benchmarks/muCLP/simple/smt2_repeated_quantified_subformula_nu_valid.smt2";
    ]
    ~f:(fun p -> muclp_fix_smt2_round_trip (file p));
  muclp_fix_smt2_no_let
    (file "benchmarks/muCLP/simple/smt2_repeated_quantified_subformula_nu_valid.smt2");
  expand_aliases_cases ();
  muclp_fix_smt2_refuses_recursive_function
    (file "benchmarks/muCLP/simple/smt2_recursive_sum_nu_valid.smt2");
  muclp_fix_smt2_refuses_predicate_in_term
    (file "benchmarks/muCLP/simple/smt2_law_predicate_inside_term_unknown.smt2");
  List.iter
    (take 16
       [
         "benchmarks/CHC/simple/sum.smt2";
         "benchmarks/CHC/simple/eq.smt2";
         "benchmarks/CHC/simple/sad.smt2";
         "benchmarks/CHC/simple/bug_arr.smt2";
         "benchmarks/CHC/simple/bv_counter_inv_sat.smt2";
         "benchmarks/CHC/simple/resolution_chain_sat.smt2";
         "benchmarks/CHC/simple/param_datatype_two_instances_sat.smt2";
         (* the same at a mutually recursive pair, which one command
            declares: every member's constructors need telling apart *)
         "benchmarks/CHC/simple/param_mutual_datatype_two_instances_sat.smt2";
         "benchmarks/CHC/simple/single_cons_sel_unsat.smt2";
         "benchmarks/CHC/simple/datatype_size_function_unprinted_sat.smt2";
         "benchmarks/CHC/simple/datatype_printed_name_collision_sat.smt2";
         "benchmarks/CHC/simple/declare_sort_list_length_sat.smt2";
       ])
    ~f:(fun p -> chc_round_trip (file p));
  (* a head existential, read the way the tool reads it (skolemised into a
     functional predicate).  Its printed form binds quantified variables under
     the names this process mints ([#tvar13]); whether reading it back collides
     with a name the reader mints depends on where the counter stood when it
     was printed, which a run of the tool and this test do not share, so the
     collision itself is pinned by the smallest case below *)
  chc_round_trip ~skolem_pred:true
    (file "benchmarks/DQpfwCSP/handcrafted/e2_agreement_b_wire_sat.smt2");
  (* the smallest form of the same collision: the reader renames the [let]
     binder to the first name it mints, which is the name the quantifier
     binds, and the integer [|#tvar0|] under it became the boolean
     definition *)
  smt2_accepts ~fresh_counter:true
    "a let under a quantifier binding a name the reader mints"
    "(set-logic HORN)\n\
     (declare-fun P ((Array Int Bool)) Bool)\n\
     (assert (forall ((A (Array Int Bool)))\n\
    \  (=> (forall ((|#tvar0| Int))\n\
    \        (let ((a!1 (select A (+ |#tvar0| 1)))) (or a!1 (select A |#tvar0|))))\n\
    \      (P A))))\n\
     (check-sat)\n";
  List.iter
    (take 8
       [
         (* the one tracked file of the other dialect: a trivial automaton
            ([%BEGINA]) rather than an alternating one *)
         "benchmarks/HORS/simple/loop_br_sat.hors";
       ])
    ~f:(fun p -> hors_round_trip (file p));
  (* alternating automata ([%BEGINR] with [%BEGINATA]): the recursion schemes
     HOMCSat's reduction writes for five tracked HOSAT problems, one encoded
     quantified boolean formula per order from 1 to 4 -- a first-order QBF, a
     second-order one quantifying over [bool -> bool -> bool], a third-order
     one over [(bool -> bool) -> bool], and two encodings in
     continuation-passing style at orders 3 and 4.  They are made here, by the
     reduction the printer runs ([-p hosat] under a Printer configuration), and
     written to a temporary file, so the round trip does not depend on a
     generated file being present; every automaton has the two states [qT] and
     [qF] only, so a larger automaton is not covered here *)
  let module Reduction = HOMCSat.Solver.Make (struct
    let config = Common.Util.config_default HOMCSat.Config.of_yojson "{}"
  end) in
  let dir = Filename_unix.temp_dir "round_trip_hors" "" in
  List.iter
    (take 8
       [
         "benchmarks/HOSAT/AAAI2025/example1_ord1.hosat";
         "benchmarks/HOSAT/AAAI2025/aaai23-example1_ord2.hosat";
         "benchmarks/HOSAT/AAAI2025/f_h-neq-g_h_ord3.hosat";
         "benchmarks/HOSAT/AAAI2025/cps-arity1_ord3.hosat";
         "benchmarks/HOSAT/AAAI2025/cps-arity2_ord4.hosat";
       ])
    ~f:(fun p ->
      let hrs =
        Filename.concat dir (Filename.chop_extension (Filename.basename p) ^ ".hrs")
      in
      match HOSAT.Problem.from_hosat_file (file p) with
      | hosat ->
          Out_channel.write_all hrs
            ~data:(Format.asprintf "%a" HOMC.Problem.pr (Reduction.homc_of_hosat hosat));
          hors_round_trip hrs;
          Sys_unix.remove hrs
      | exception e when not (Common.Timer.is_async e) ->
          report (sprintf "hors of %s" (Filename.basename p)) false
            ("cannot read: " ^ Exn.to_string e));
  Caml_unix.rmdir dir;
  List.iter
    (take 8
       [
         "benchmarks/LTS/safety/simple/sized_nondet_safe.t2";
         "benchmarks/LTS/termination/simple/sized_nondet_term_eliminated.t2";
         "benchmarks/LTS/termination/simple/sized_nondet_term_live.t2";
       ])
    ~f:(fun p -> lts_reads_all (file p));
  List.iter
    (take 4
       [
         "benchmarks/LTS/termination/simple/sized_nondet_term_live.t2";
         "benchmarks/LTS/safety/simple/sized_nondet_safe.t2";
       ])
    ~f:(fun p -> lts_muclp_reads_back (file p));
  lts_muclp_dotted_names ();
  (* Euclidean division by a negative divisor, a negative real, an [ite]
     term, a [let]; a datatype with an array indexed by a selector *)
  smt_round_trip "arithmetic"
    "(set-logic ALL)\n(declare-fun x () Int)\n(declare-fun r () Real)\n\
     (assert (and (= (div x (- 2)) 3) (= r (- 0.5)) (= (ite (> x 0) x (- x)) 7)))\n\
     (check-sat)\n";
  smt_round_trip "datatype and array"
    "(set-logic ALL)\n(declare-datatypes ((L 0)) (((n) (c (h Int) (t L)))))\n\
     (declare-fun y () Int)\n(declare-fun l () L)\n(declare-fun a () (Array Int Bool))\n\
     (assert (and (= l (c y n)) (select a (h l)) (not (select a (- 3)))\n\
    \  (let ((z (* 2 y))) (= z (- 6)))))\n(check-sat)\n";
  (* the FloatingPoint theory: sorts by both spellings, literals by (fp s e m)
     and by the special constants, every operation with its rounding mode,
     the conversions, a chained comparison and the classifications *)
  smt_round_trip "floating point"
    "(set-logic QF_FPLRA)\n(declare-fun x () Float32)\n\
     (declare-fun y () (_ FloatingPoint 8 24))\n(declare-fun d () Float64)\n\
     (declare-fun b () (_ BitVec 32))\n(declare-fun r () Real)\n\
     (assert (and (fp.leq (fp #b0 #b01111011 #b10011001100110011001101) x y)\n\
    \  (fp.lt (fp.add RNE x y) (_ +oo 8 24)) (not (fp.isNaN (fp.mul RTZ x y)))\n\
    \  (fp.eq (fp.div RTP x y) (fp.sub RTN y x)) (fp.isNormal (fp.fma RNA x y x))\n\
    \  (fp.gt (fp.sqrt RNE (fp.abs x)) (_ -zero 8 24))\n\
    \  (fp.geq (fp.roundToIntegral RTZ (fp.neg x)) (fp.min x (fp.max y (fp.rem x y))))\n\
    \  (= d ((_ to_fp 11 53) RNE x)) (= x ((_ to_fp 8 24) RNE d))\n\
    \  (= x ((_ to_fp 8 24) b)) (= y ((_ to_fp 8 24) RNE 0.1))\n\
    \  (= y ((_ to_fp_unsigned 8 24) RNE b)) (= x ((_ to_fp 8 24) RNE b))\n\
    \  (= b ((_ fp.to_sbv 32) RTZ x)) (= b ((_ fp.to_ubv 32) RNE y))\n\
    \  (= r (fp.to_real x)) (not (fp.isSubnormal y)) (fp.isPositive (_ NaN 8 24))))\n\
     (check-sat)\n";
  (* the same reader in bit-vector mode, where a sized nondeterministic value
     is bounded by its width instead of being left open *)
  List.iter (take 4 [ "benchmarks/LTS/termination/simple/bv_sized_nondet_term.t2" ])
    ~f:(fun p -> lts_reads_all ~bv_mode:true (file p));
  (* and its printed muCLP, over bit-vector sorts and operators, reads back
     with the [.hes] reader as itself *)
  List.iter
    (take 4
       [
         "benchmarks/LTS/termination/simple/bv_sized_nondet_term.t2";
         "benchmarks/LTS/termination/simple/bv_byte_counter_wraps_to_target_term.t2";
       ])
    ~f:(fun p -> lts_muclp_reads_back ~bv_mode:true (file p));
  List.iter
    (take 6
       [
         "benchmarks/QFL/bounds/pldi2026/chatterjee22_fig14_lb.qhes";
         "benchmarks/QFL/bounds/pldi2026/chatterjee22_fig14_lb_branch_on_sum_decreasing_moves_only.qhes";
       ])
    ~f:(fun p -> qfl_reads_all (file p) 1);
  (* a bound query with existential parameters, constrained and
     unconstrained ([exists ps s.t. phi. F e >= 1.0 where E] and
     [exists ps. F e >= 1.0 where E]) *)
  List.iter
    (take 4
       [
         "benchmarks/QFL/omega_regular/cav2024/Temperature1.qhes";
         "benchmarks/QFL/omega_regular/cav2024/SafeRWalk1.qhes";
       ])
    ~f:(fun p -> qfl_reads_all (file p) 1);
  List.iter
    (take 4
       [
         (* a relational problem over two copies of a program, with a
            disjunctive head choosing the scheduler and disjunctive bodies.
            The head cannot be written in SMT-LIB2, so what this checks is
            that the reader accepts the file and the printer says why it
            cannot write it, rather than misprinting it *)
         "benchmarks/pfwnCSP/cav2021rel/ArrayInsert_sat.clp";
         "benchmarks/pfwnCSP/simple/max.clp";
       ])
    ~f:(fun p -> clp_round_trip (file p));
  List.iter
    (take 4
       [
         (* the invariant track's shape (synth-inv, define-fun pre/trans/post,
            inv-constraint) with a 40-deep let chain; SyGuS-IF 1.0's
            declare-primed-var; and let bindings with and without a sort *)
         "benchmarks/SyGuS/let_chain_doubling_sat.sl";
         "benchmarks/SyGuS/declare_primed_var_declares_primed_copy_sat.sl";
         "benchmarks/SyGuS/typed_let_does_not_capture_outer_var_sat.sl";
       ])
    ~f:(fun p -> sygus_reads_all (file p));
  List.iter
    (take 4
       [
         "benchmarks/QSAT/test.qdimacs";
         "benchmarks/QSAT/test.dqdimacs";
         (* a plain DIMACS CNF is a QDIMACS file with an empty prefix, here
            nine clauses with no comment line *)
         "benchmarks/SAT/easy1.dimacs";
         (* a comment line before the header and a three-block prefix *)
         "benchmarks/QSAT/alternation_aea_unsat.qdimacs";
       ])
    ~f:(fun p -> dqsat_reads_all (file p));
  List.iter
    (take 4
       [
         "benchmarks/HOSAT/x-neq-y_ord1.hosat";
         "benchmarks/HOSAT/f_x-neq-g_x_ord2.hosat";
       ])
    ~f:(fun p -> hosat_reads (file p));
  printf "\nnegative tests: a broken input must be refused, not misread\n\n";
  muclp_rejects "truncated input" "s.t.\nX x =mu ";
  muclp_rejects "unknown fixpoint keyword" "X 0\ns.t.\nX x =lfp x > 0;\n";
  muclp_rejects "missing separator" "X 0\nX x =mu x > 0;\n";
  muclp_rejects "unclosed parenthesis" "X 0\ns.t.\nX x =mu (x > 0;\n";
  (* the integer-to-real conversion is explicit only: an integer compared
     with a real, or a conversion applied to a real, is ill-sorted *)
  muclp_rejects "int compared with real without to_real"
    "forall (m: int) (x: real). X x m\ns.t.\nX (x: real) (m: int): bool =nu x >=. m;\n";
  muclp_rejects "to_real of a real"
    "forall (x: real). X x\ns.t.\nX (x: real): bool =nu to_real x >=. x;\n";
  smt2_rejects "truncated input"
    "(set-logic HORN)\n(declare-fun p (Int) Bool)\n(assert (forall";
  smt2_rejects "unknown command"
    "(set-logic HORN)\n(no-such-command 1)\n(check-sat)\n";
  qfl_rejects "truncated input" "X 1.0\ns.t.\nX (x : real) : real =mu ";
  qfl_rejects "unknown fixpoint keyword"
    "X 1.0\ns.t.\nX (x : real) : real =lfp 1.0;\n";
  (* the almost-sure query is the lower bound [F e >= 1.0]; the old [ASAT]
     notation is not part of the syntax *)
  qfl_rejects "the ASAT notation"
    "exists (p : real). ASAT (X 1.0) where\nX (x : real) : real =nu X (x + p);\n";
  (* [forall] and [exists] are different questions: universal parameters
     stay universal and existential ones existential, neither read as the
     other *)
  (let check name text ~eparams ~params =
     match QFL.Util.from_string ~print:print_none text with
     | Ok [ { QFL.Problem.query = QFL.Problem.Check q; _ } ] ->
         let names l = List.map l ~f:(fun (x, _) -> Ast.Ident.name_of_tvar x) in
         let ok =
           Stdlib.( = ) (names q.eparams) eparams
           && Stdlib.( = ) (names q.params) params
         in
         report name ok
           (sprintf "eparams=[%s] params=[%s]"
              (String.concat ~sep:"," (names q.eparams))
              (String.concat ~sep:"," (names q.params)))
     | Ok _ -> report name false "not one bound query"
     | Error e -> report name false (Error.to_string_hum e)
     | exception Common.Refusal.Refused why -> report name false why
   in
   check "qhes reads forall parameters as universal"
     "forall (p : real). X 1.0 >= 1.0 where\nX (x : real) : real =nu X (x + p);\n"
     ~eparams:[] ~params:[ "p" ];
   check "qhes reads exists parameters as existential"
     "exists (p : real) s.t. p >= 0.0 . forall (x : real). x >= 1.0 => X x >= 1.0 \
      where\nX (x : real) : real =nu X (x + p);\n"
     ~eparams:[ "p" ] ~params:[ "x" ]);
  (* [s.t.] constrains existential parameters only *)
  (let name = "qhes rejects s.t. after forall" in
   match
     QFL.Util.from_string ~print:print_none
       "forall (p : real) s.t. p >= 0.0 . X 1.0 >= 1.0 where\nX (x : real) : real =nu X (x + p);\n"
   with
   | Error _ -> report name true "rejected"
   | Ok _ -> report name false "accepted"
   | exception Common.Refusal.Refused _ -> report name true "refused");
  sgcl_rejects "unknown statement" "no_such_statement;";
  pgcl_rejects "unknown statement" "no_such_statement;";
  smt2_rejects "arity mismatch in an application"
    "(set-logic HORN)\n\
     (declare-fun p (Int Int) Bool)\n\
     (assert (forall ((x Int)) (p x)))\n\
     (check-sat)\n";
  (* Two universally quantified sorts are two sorts.  A `declare-forall-sort` is
     represented by the same [Sort.SVar] type inference uses for a sort it may
     instantiate, and until 2026-09-23 two of them meeting in unification were
     silently identified -- whichever sorted first became the other -- so an
     application disagreeing with its declaration answered a different, well-
     sorted problem, or died inside Z3 naming sorts the file never mentions.
     The refusal must name the fault; the well-sorted sibling must still read. *)
  smt2_rejects_saying "a single-valued position outside the arguments"
    "argument index"
    "(set-logic HORN)\n(declare-uniqp 2 declared U (Int Int) Bool)\n\
     (assert (forall ((x Int)) (U x x)))\n(check-sat)\n";
  smt2_rejects_saying "a single-valued predicate with an unknown provenance"
    "provenance"
    "(set-logic HORN)\n(declare-uniqp 0 assumed U (Int Int) Bool)\n\
     (assert (forall ((x Int)) (U x x)))\n(check-sat)\n";
  smt2_rejects_saying "two forall-sorts identified through an unknown"
    "ill-sorted"
    "(set-logic DQHORN)\n\
     (declare-forall-sort T1)\n(declare-forall-sort T2)\n\
     (declare-forall-fun p (T1) Bool)\n(declare-fun X (T1) Bool)\n\
     (assert (forall ((x T1)) (=> (p x) (X x))))\n\
     (assert (forall ((y T2)) (=> (X y) false)))\n(check-sat)\n";
  smt2_rejects_saying "two forall-sorts identified, reaching the solver"
    "ill-sorted"
    "(set-logic DQHORN)\n\
     (declare-forall-sort T1)\n(declare-forall-sort T2)\n\
     (declare-forall-fun p (T1) Bool)\n(declare-forall-fun q (T2) Bool)\n\
     (declare-fun X (T1) Bool)\n\
     (assert (forall ((x T1)) (=> (p x) (X x))))\n\
     (assert (forall ((y T2)) (=> (q y) (X y))))\n\
     (assert (forall ((x T1)) (=> (X x) (p x))))\n(check-sat)\n";
  smt2_accepts "the well-sorted sibling with two forall-sorts declared"
    "(set-logic DQHORN)\n\
     (declare-forall-sort T1)\n(declare-forall-sort T2)\n\
     (declare-forall-fun p (T1) Bool)\n(declare-fun X (T1) Bool)\n\
     (assert (forall ((x T1)) (=> (p x) (X x))))\n\
     (assert (forall ((y T1)) (=> (X y) false)))\n(check-sat)\n";
  (* an unknown named after an operator ([@], list append, in a problem RCaml
     generates) prints as a symbol SMT-LIB reserves for solvers, which the
     reader refuses; the printer renames every such symbol behind a prefix,
     consistently, so that the file reads back.  The text below is what the
     printer wrote before the renaming: refused as it is, read once renamed;
     a string literal (in a second, smaller text) is not a symbol and keeps
     its bytes; a symbol already
     spelled like a renamed one lengthens the prefix; a text with no reserved
     symbol is unchanged *)
  let reserved_text =
    "(set-logic HORN)\n\
     (declare-fun |@[:0]@57@234| (Int) Bool)\n\
     (declare-fun |.dot| (Int) Bool)\n\
     (declare-fun |coar!@[:0]@57@234| (Int) Bool)\n\
     (assert (forall ((x Int)) (=> (= x 0) (|@[:0]@57@234| x))))\n\
     (assert (forall ((x Int)) (=> (|@[:0]@57@234| x) (|.dot| x))))\n\
     (assert (forall ((x Int)) (=> (|.dot| x) (|coar!@[:0]@57@234| x))))\n\
     (assert (forall ((x Int)) (=> (|coar!@[:0]@57@234| x) false)))\n\
     (check-sat)\n"
  in
  smt2_rejects_saying "a declared @ symbol, as the printer wrote it unrenamed"
    "reserved" reserved_text;
  let renamed = Printer.Smtlib2.rename_reserved_symbols reserved_text in
  smt2_accepts "the printer's renaming of reserved symbols" renamed;
  let expect what ok =
    report ("reserved-symbol renaming: " ^ what) ok
      (if ok then "ok" else "renamed text:\n" ^ renamed)
  in
  expect "the prefix lengthened past an existing symbol"
    (String.is_substring renamed ~substring:"|coar!!@[:0]@57@234|"
    && String.is_substring renamed ~substring:"|coar!!.dot|"
    && String.is_substring renamed ~substring:"(|coar!@[:0]@57@234| x)");
  expect "a string literal kept"
    (String.is_substring ~substring:"\"@s\""
       (Printer.Smtlib2.rename_reserved_symbols
          "(declare-fun |@p| (String) Bool)\n(assert (|@p| \"@s\"))\n"));
  expect "no reserved symbol left"
    ((not (String.is_substring renamed ~substring:"|@"))
    && not (String.is_substring renamed ~substring:"|."));
  expect "a text with no reserved symbol unchanged"
    (String.equal (Printer.Smtlib2.rename_reserved_symbols renamed) renamed);
  List.iter [ "|3|"; "|let|"; "|rel space|"; "OrdinaryFN" ] ~f:(fun symbol ->
      smt2_kind_round_trip ("FN symbol " ^ symbol)
        (sprintf "(set-logic HORN)\n(declare-fnp %s (Int Int) Bool)\n(assert (%s 0 0))\n(assert (%s 0 1))\n(check-sat)\n"
           symbol symbol symbol));
  List.iter [ "|line\nbreak|"; "|3\nbreak|"; "|punct;(name)|"; "|line\r\nbreak|"; "|line\rbreak|" ] ~f:(fun symbol ->
      smt2_kind_round_trip ("structural declaration FN " ^ symbol)
        (sprintf "(set-logic HORN)\n(declare-fnp %s (Int Int) Bool)\n(assert (%s 0 0))\n(assert (%s 0 1))\n(check-sat)\n"
           symbol symbol symbol));
  smt2_kind_round_trip "multiline NWF family"
    "(set-logic HORN)\n(declare-nwfp (|F\nspace| (shared) (tags (a (Int)) (b (Int)))) a b |F\nspace_{a,b}| (Int Int) Bool)\n(assert (forall ((x Int) (y Int)) (=> (> x y) (|F\nspace_{a,b}| x y))))\n(check-sat)\n";
  smt2_kind_round_trip "numeric WF symbol"
    "(set-logic HORN)\n(declare-wfp |4| (Int Int) Bool)\n(assert (forall ((x Int) (y Int)) (=> (> x y) (|4| x y))))\n(check-sat)\n";
  smt2_kind_round_trip "the kinds with no data"
    "(set-logic HORN)\n\
     (declare-nep N1 (Int) Bool)\n(declare-dwfp D1 (Int Int) Bool)\n\
     (declare-integp I1 (Real Real) Bool)\n(declare-admp A1 (Real) Bool)\n\
     (declare-admcp A2 (Real) Bool)\n(declare-fnp F1 (Int Int) Bool)\n\
     (declare-wfp W1 (Int Int) Bool)\n(declare-fun P (Int) Bool)\n\
     (assert (forall ((x Int)) (=> (N1 x) (P x))))\n\
     (assert (forall ((x Int) (y Int)) (=> (and (P x) (> x 0) (= y (- x 1))) (D1 x y))))\n\
     (assert (forall ((x Int) (y Int)) (=> (and (P x) (> x 0) (= y (- x 1))) (W1 x y))))\n\
     (assert (forall ((x Int) (y Int)) (=> (and (P x) (F1 x y)) (P y))))\n\
     (assert (forall ((r Real)) (=> (A1 r) (A2 r))))\n\
     (assert (forall ((r Real) (s Real)) (=> (A2 r) (I1 r s))))\n(check-sat)\n";
  smt2_kind_round_trip "a total predicate, with its universal positions"
    "(set-logic HORN)\n\
     (declare-totp (0) T1 (Int Int) Bool)\n(declare-fun P (Int) Bool)\n\
     (assert (forall ((x Int) (y Int)) (=> (T1 x y) (P y))))\n(check-sat)\n";
  smt2_rejects_saying "a total predicate with a position out of range"
    "universal position"
    "(set-logic HORN)\n(declare-totp (2) T (Int Int) Bool)\n\
     (assert (forall ((x Int)) (T x x)))\n(check-sat)\n";
  smt2_rejects_saying "a total predicate with a repeated position"
    "repeated"
    "(set-logic HORN)\n(declare-totp (0 0) T (Int Int) Bool)\n\
     (assert (forall ((x Int)) (T x x)))\n(check-sat)\n";
  smt2_kind_round_trip "a single-valued predicate, with its position and provenance"
    "(set-logic HORN)\n\
     (declare-uniqp 1 least-model U1 (Int Int) Bool)\n(declare-fun P (Int) Bool)\n\
     (assert (forall ((x Int) (y Int)) (=> (and (P x) (= y (+ x 1))) (U1 x y))))\n\
     (assert (forall ((x Int) (y Int)) (=> (U1 x y) (P y))))\n(check-sat)\n";
  (* an NWF family is its shared and per-tag sorts only; priorities belong to
     a parity family, which in turn shares no sorts.  A member's name is the
     one its family gives it, since the cycle learner rebuilds that name *)
  let fam_f = "(F (shared) (tags (a (Int)) (b (Int Int))))" in
  let fam_g =
    "(G (tags (p (Int)) (q (Int Int))) (max-priority 1) (priority (p 1) (q \
     2)) (accepting 2) (truncation halve))"
  in
  smt2_kind_round_trip "NWF and parity families"
    (sprintf
       "(set-logic HORN)\n\
        (declare-nwfp %s a b |F_{a,b}| (Int Int Int) Bool)\n\
        (declare-nwfp %s b a |F_{b,a}| (Int Int Int) Bool)\n\
        (declare-parityp %s p q |G_{p@1,q@2}| (Int Int Int) Bool)\n\
        (assert (forall ((x Int) (y Int) (z Int)) (=> (and (> x 0) (= y (- x 1))) (|F_{a,b}| x y z))))\n\
        (assert (forall ((x Int) (y Int) (z Int)) (=> (and (> x 0) (= y (- x 1))) (|F_{b,a}| x y z))))\n\
        (assert (forall ((x Int) (y Int) (z Int)) (=> (and (> y 0) (= z (- y 1))) (|G_{p@1,q@2}| x y z))))\n\
        (check-sat)\n"
       fam_f fam_f fam_g);
  smt2_rejects_saying "two members defining one family differently"
    "defined differently"
    (sprintf
       "(set-logic HORN)\n\
        (declare-nwfp %s a b |F_{a,b}| (Int Int Int) Bool)\n\
        (declare-nwfp (F (shared Int) (tags (a (Int)) (b (Int Int)))) b a |F_{b,a}| (Int Int Int Int) Bool)\n\
        (assert (forall ((x Int) (y Int) (z Int)) (=> (> x 0) (|F_{a,b}| x y z))))\n\
        (check-sat)\n"
       fam_f);
  smt2_rejects_saying "an NWF family given priorities"
    "priorities belong to a parity family"
    "(set-logic HORN)\n\
     (declare-nwfp (F (shared) (tags (a (Int)) (b (Int Int))) (max-priority 1) \
     (priority (a 1)) (accepting) (truncation identity)) a b |F_{a,b}| (Int Int Int) Bool)\n\
     (assert (forall ((x Int) (y Int) (z Int)) (=> (> x 0) (|F_{a,b}| x y z))))\n\
     (check-sat)\n";
  smt2_rejects_saying "a member whose sorts are not the family's"
    "followed by the sorts of its two tags"
    (sprintf
       "(set-logic HORN)\n\
        (declare-nwfp %s a b |F_{a,b}| (Int Int) Bool)\n\
        (assert (forall ((x Int) (y Int)) (=> (> x 0) (|F_{a,b}| x y))))\n\
        (check-sat)\n"
       fam_f);
  smt2_rejects_saying "a member under a name its family does not give it"
    "the name the family gives it"
    (sprintf
       "(set-logic HORN)\n\
        (declare-nwfp %s a b Wab (Int Int Int) Bool)\n\
        (assert (forall ((x Int) (y Int) (z Int)) (=> (> x 0) (Wab x y z))))\n\
        (check-sat)\n"
       fam_f);
  smt2_rejects_saying "a parity family with shared sorts"
    "a parity relation shares no sorts"
    "(set-logic HORN)\n\
     (declare-parityp (G (shared Int) (tags (p (Int))) (max-priority 1) \
     (priority (p 1)) (accepting) (truncation identity)) p p |G_{p@1,p@1}| (Int Int Int) Bool)\n\
     (assert (forall ((x Int) (y Int) (z Int)) (=> (> y 0) (|G_{p@1,p@1}| x y z))))\n\
     (check-sat)\n";
  smt2_rejects_saying "a parity tag without a priority" "has no priority"
    "(set-logic HORN)\n\
     (declare-parityp (G (tags (p (Int)) (q (Int))) (max-priority 1) \
     (priority (p 1)) (accepting) (truncation identity)) p p |G_{p@1,p@1}| (Int Int) Bool)\n\
     (assert (forall ((x Int) (y Int)) (=> (> y 0) (|G_{p@1,p@1}| x y))))\n\
     (check-sat)\n";
  smt2_rejects_saying "a priority needing more components than the family has"
    "components can compare"
    "(set-logic HORN)\n\
     (declare-parityp (G (tags (p (Int))) (max-priority 1) \
     (priority (p 2)) (accepting 2) (truncation identity)) p p |G_{p@2,p@2}| (Int Int) Bool)\n\
     (assert (forall ((x Int) (y Int)) (=> (> y 0) (|G_{p@2,p@2}| x y))))\n\
     (check-sat)\n";
  printf "\n%d checks, %d failures\n" !checks !failures;
  if !failures > 0 then Stdlib.exit 1
