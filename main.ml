open Core
open CoAR
open Common
open Common.Combinator

(* the problem classes, their [-p] names and the help text come from one
   table (lib/problemKind.ml); the backend compatibility check is
   [Solver.supports] (lib/solver.ml). *)
open ProblemKind

type problem = ProblemKind.t

let show_problem = ProblemKind.show

let problem =
  Command.Arg_type.create (fun problem ->
      match ProblemKind.of_string problem with
      | Some p -> Or_error.return p
      | None when Option.is_some (ProblemKind.removed_name problem) ->
          failwith (Option.value_exn (ProblemKind.removed_name problem))
      | None ->
          failwith
            (sprintf "invalid problem: %s (accepted: %s)" problem
               (String.concat ~sep:", "
                  (List.concat_map ProblemKind.table ~f:(fun (_, _, ns) -> ns)))))

(* The configuration a run without [-c] solves with depends on the problem
   class.  Contract: [default_config_file p] is
   - [portfolio_default_config_file] (MuVal with the parity-progress-measure
     reduction for 10 s, then MuStrat for 60 s, then MuVal with that reduction
     again to the end of the run) exactly for muCLP validity ([PMuCLP]) and
     integer-transition-system termination ([PPLTSTerm]);
   - [quantitative_default_config_file] exactly for QFL validity ([PQFL]),
     pGCL verification ([PPGCL]) and SGCL verification ([PSGCL]);
   - [pqe_default_config_file] exactly for [PPQE];
   - [constraint_default_config_file] (PCSat) exactly for the predicate
     constraint classes ([PPCSP], which [-p chc], [-p pcsp] and the other
     names of that class all name), SyGuS ([PSyGuS]) and relational
     verification of transition systems ([PLTSRel]);
   - ["./config/solver/homcsat.json"] (HOMCSat, which runs HorSat2) exactly
     for [PSAT], [PDQSAT] and [PHOSAT];
   - ["./config/solver/mucyc.json"] (MuCyc) exactly for quantified SMT
     ([PSMT]) and BTOR2 ([PBTOR2]);
   - ["./config/solver/trecs.json"] (TRecS) exactly for [PHOMC];
   - ["./config/solver/optpcsat_nc_pcsat_improver.json"] (OptPCSat with no
     side condition and PCSat as the improver) exactly for [PCHCMax];
   - ["./config/solver/rcaml.json"] (RCaml) exactly for [POCaml];
   - ["./config/solver/muval_hfl.json"] (MuVal^HFL) exactly for [PHFL];
   - ["./config/solver/muval_qhfl.json"] (MuVal^QHFL) exactly for [PQHFL];
   - ["./config/solver/athena.json"] (Athena at its code defaults) exactly
     for the C classes [PCTerm], [PCSafe], [PCMemSafe], [PCTermMemSafe],
     [PCNoOverflow], [PCMemCleanup] and [PCNoDataRace];
   - ["./config/solver/printer.json"] exactly for [PXMLType], which nothing
     but the printer accepts;
   - [muval_default_config_file] (MuVal) for every other class: [PMuCLPInter],
     [PCLTL], [PCCTL], the LTS classes other than [PLTSRel], [PPLTSNTerm]
     and the LLVM classes.
   Every one of these pairs is one [Solver.supports] accepts, so a run
   without [-c] is never refused for its pairing; the match below names every
   class, so a new one does not compile until it is given a default.  A
   default other than the measured ones above is the configuration the
   README's routing table names for the class (its first, when it names
   several; the plain twin when it names a [dbg_] one).  [PHFL] gets
   MuVal^HFL rather than MuVal because MuVal reads an HES only at order 1 (as
   a muCLP) and refuses a higher order by name, while MuVal^HFL takes every
   order: that file sends an order-1 system to MuVal at [muval.json] (its
   [order1_backend]) and a higher order to RCaml's typing, so it answers
   every order-1 input MuVal answers -- RCaml alone refuses alternation and an
   existential under a greatest fixpoint, and leaves some order-1 inputs
   unknown that MuVal decides.
   The portfolio's list is explicit rather than
   "every class both stages accept" because those two are the classes the
   portfolio was measured on: on one binary at 300 s it answered 200 of 202
   muCLP inputs and 1170 of 1222 termination inputs, against 195 and 1154 for
   MuVal-with-PPM alone and 200 and 1168 for MuStrat 60 s then MuVal-with-PPM;
   the short first stage answers the inputs MuVal settles at once without
   paying MuStrat's 60 s.  The other classes both stages accept (the LTS and
   LTL/CTL classes) keep MuVal until measured.  The portfolio is
   sound wherever it is offered: it prints the answer of one stage, each run
   on the original input.  Both paths are relative, so this default, like
   every configuration, assumes the repository root as the working
   directory. *)
let portfolio_default_config_file =
  "./config/solver/portfolio_muval_ppm_mustrat_muval_ppm.json"

let muval_default_config_file = "./config/solver/muval.json"

(* The default for the predicate constraint classes and SyGuS: PCSat, which
   solves the clauses as given.  MuVal, the default these classes had before,
   reduces a predicate constraint problem to least fixpoints, and that
   reduction cannot state a clause with two or more unknowns in its head
   ([P(x) \/ Q(y) <= phi], extended CHC as ReTHFL (Katsura et al., APLAS 2020)
   writes for non-termination): such a clause has no least solution, so MuVal
   refuses the problem, while PCSat takes such heads as they are.  MuVal stays
   available with [-c ./config/solver/muval.json]. *)
let constraint_default_config_file = "./config/solver/pcsat.json"

(* The default for the quantitative classes [PQFL], [PPGCL] and [PSGCL] (the
   last two are programs reduced to a QFL problem): MuVal's QFL solver with
   this tool's own polynomial quantified-entailment encoder as the constraint
   solver -- PolyQEnt's method (degree-1 Handelman templates, Farkas'
   lemma) built in and solved with Z3, every certificate it returns checked
   against the original entailments -- run to the end of the run or to its
   answer, and then, only when it gave no definite answer ([unknown], an
   error, or no output), MuVal at its defaults (PCSat as the constraint
   solver).  The same first configuration answers bound queries, among them
   the almost-sure ones ([F e >= 1]) and the omega-regular ones: the
   omega-regular route's default certificate is the lexicographic
   parity-progress-measure supermartingale, so it needs no configuration of
   its own.  The second stage keeps the answers PCSat's templates find and
   the certificates do not.  Measured with the external PolyQEnt
   tool in the first stage: on the 467 QFL and pGCL inputs shipped with this
   tool, at 120 s, the portfolio answered 199 and MuVal with PCSat alone 146
   (57 inputs answered only by the portfolio, 4 only by the other, three runs
   each, never a different verdict); on the 70 SGCL inputs (the 22 of this
   tool and Diabolo's 48), 27 against 19 (8 only by the portfolio, none only
   by the other).  The built-in encoder that replaced the external tool
   answered 158 of 382 QFL and pGCL inputs at 300 s against its 155 (three
   runs each on every difference), with no input lost once a failed
   level-by-level lexicographic synthesis is retried as one problem. *)
let quantitative_default_config_file =
  "./config/solver/portfolio_muval_qfl_native_deg1_muval.json"

(* The default for [-p pqe]: CoAR's own PQE solver (the PolyQEnt backend
   with [Native]: positivity certificates encoded here and decided by the Z3
   CoAR links, every answer checked against the entailments), the same
   configuration the quantitative default hands its entailments to. *)
let pqe_default_config_file = "./config/solver/pqe.json"

let default_config_file = function
  | PMuCLP | PPLTSTerm -> portfolio_default_config_file
  | PPQE -> pqe_default_config_file
  | PQFL | PPGCL | PSGCL -> quantitative_default_config_file
  | PPCSP | PSyGuS | PLTSRel -> constraint_default_config_file
  | PSAT | PDQSAT | PHOSAT -> "./config/solver/homcsat.json"
  | PSMT | PBTOR2 -> "./config/solver/mucyc.json"
  | PHOMC -> "./config/solver/trecs.json"
  | PCHCMax -> "./config/solver/optpcsat_nc_pcsat_improver.json"
  | POCaml -> "./config/solver/rcaml.json"
  | PHFL -> "./config/solver/muval_hfl.json"
  | PQHFL -> "./config/solver/muval_qhfl.json"
  | PCTerm | PCSafe | PCMemSafe | PCTermMemSafe | PCNoOverflow | PCMemCleanup
  | PCNoDataRace ->
      "./config/solver/athena.json"
  | PXMLType -> "./config/solver/printer.json"
  | PMuCLPInter | PCLTL | PCCTL | PLTSSafe | PLTSNSafe | PLTSTerm | PLTSNTerm
  | PLTSBuchi | PLTSExBuchi | PLTSMuCal | PLTSTermInter | PPLTSNTerm | PLLVMSafe
  | PLLVMTerm | PLLVMConc ->
      muval_default_config_file

(* the [-c] help line: each default with the classes it serves, in the order
   of [ProblemKind.table], computed from [default_config_file] so that the
   two cannot disagree *)
let default_config_help () =
  List.fold ProblemKind.all ~init:[] ~f:(fun cfgs p ->
      let cfg = default_config_file p in
      if List.mem cfgs cfg ~equal:String.equal then cfgs else cfgs @ [ cfg ])
  |> List.map ~f:(fun cfg ->
      List.filter_map ProblemKind.all ~f:(fun p ->
          if String.equal (default_config_file p) cfg then
            Some (ProblemKind.name_of p)
          else None)
      |> String.concat ~sep:", " |> sprintf "%s for %s" cfg)
  |> String.concat ~sep:"; "

let cmd =
  Command.basic_spec ~summary:"CoAR: Collection of Automated Reasoners"
    Command.Spec.(
      empty
      +> anon ("filename" %: string)
      +> flag "--config" (optional string) ~aliases:[ "-c" ]
           ~doc:
             (sprintf "<config> specify solver configuration file (default: %s)"
                (default_config_help ()))
      +> flag "--problem"
           (optional_with_default (Or_error.return PMuCLP) problem)
           ~aliases:[ "-p" ]
           ~doc:
             (sprintf "choose problem %s (default: muCLP)"
                (ProblemKind.help_string ()))
      +> flag "--verbose" no_arg
           ~aliases:[ "-v" ]
           ~doc:
             "print the frontend's diagnostics while reading the input (the \
              solver's own tracing is set by verbose in the config)"
      +> flag "--btor2-witness" (optional string)
           ~doc:
             "stdout|PATH -p btor2: on a sat answer, write a counterexample \
              in the BTOR2 witness format to standard output (in place of \
              the sat line, which is its first line) or to the file PATH \
              (default: no witness is computed)"
      +> flag "--c-data-model"
           (optional_with_default "LP64" string)
           ~doc:
             "LP64|ILP32 -p cterm, csafe, cmemsafe, cmemcleanup, cnooverflow, \
              cnodatarace, ctermmemsafe: the data model the C program is read and \
              compiled in, as the task states it (default: LP64)")

(* A refusal of the command line itself -- a malformed flag, a solver and a
   problem class that do not go together, an input that does not exist -- is
   one line on standard error and status 1, never a backtrace: nothing has
   been solved, so there is no internal state worth showing, and a harness
   reads a backtrace as the tool crashing. *)
let usage_error msg =
  prerr_endline msg;
  Common.ProcessExit.exit 1

let load_solver_config prblm solver =
  (match ProblemKind.unimplemented prblm with
  | Some why ->
      usage_error
      @@ sprintf
           "the problem class %s is declared but has no implementation yet: %s"
           (ProblemKind.name_of prblm)
           why
  | None -> ());
  match Solver.Config.load_config solver with
  | Error err -> Error err
  | Ok cfg ->
      if Solver.supports cfg prblm then Or_error.return cfg
      else
        usage_error
        @@ sprintf "The specified solver does not support the problem %s"
             (ProblemKind.name_of prblm)

(* Each reader below is chosen by the file's extension; a file with another
   extension is refused by name rather than reported as an unimplemented
   function, which is what it used to say. *)
let wrong_extension ~expected filename =
  Or_error.error_string
  @@ sprintf "cannot read %s: this problem class reads files ending in %s"
       filename
       (String.concat ~sep:", " (List.map expected ~f:(fun e -> "." ^ e)))

(* [true] iff [filename] itself, or [filename] with its trailing [.gz]
   stripped, has one of [exts] as its extension. *)
let has_ext_or_gz exts filename =
  let has_ext fn =
    match snd (Filename.split_extension fn) with
    | Some ext -> List.mem exts ext ~equal:String.equal
    | None -> false
  in
  has_ext filename
  ||
  match Filename.split_extension filename with
  | fn, Some "gz" -> has_ext fn
  | _ -> false

let load_sat ~print filename =
  if has_ext_or_gz [ "dimacs"; "cnf" ] filename then
    match snd (Filename.split_extension filename) with
    | Some "gz" -> Ok (SAT.Problem.from_gzipped_dimacs_file ~print filename)
    | _ -> Ok (SAT.Problem.from_dimacs_file ~print filename)
  else wrong_extension ~expected:["cnf"; "dimacs"; "cnf.gz"; "dimacs.gz"] filename

let load_dqsat ~print filename =
  if has_ext_or_gz [ "qdimacs"; "dqdimacs" ] filename then
    match snd (Filename.split_extension filename) with
    | Some "gz" -> Ok (DQSAT.Problem.from_gzipped_dqdimacs_file ~print filename)
    | _ -> Ok (DQSAT.Problem.from_dqdimacs_file ~print filename)
  else wrong_extension ~expected:["qdimacs"; "dqdimacs"; "qdimacs.gz"; "dqdimacs.gz"] filename

let load_hosat filename =
  match snd (Filename.split_extension filename) with
  | Some "hosat" -> Ok (HOSAT.Problem.from_hosat_file filename)
  | _ -> wrong_extension ~expected:["hosat"] filename

(* [-p smt] answers every [check-sat] and [check-sat-assuming] of the session,
   in order, one answer per check in the form a single check is answered, as
   z3 and cvc5 do; each check is the problem in scope at it.

   A file with at most one check is read and solved in this process, exactly
   as before checks were counted.  With several, check [k] is read and solved
   in a forked copy of its own, made after the input is parsed and before
   anything of it is read: reading and solving set process-global state (the
   function and datatype environments, which may be set only before a solver
   domain exists, and the lemma registries), which would otherwise leak from
   one check into the next.  The copies run one at a time, so the answers come
   out in order; a copy that ends with an error has printed it, and the later
   checks are not asked, as cvc5 stops at its first error.  [report_error]
   prints a refusal or an error value and ends the process (status 1).

   [solve] receives a reader thunk so that it can choose a portfolio stage
   before reading installs process-global environments. A portfolio thus
   answers each check independently, and an undecided later check can try its
   next stage even when an earlier check was decided.

   Assumes no domain other than the main one exists yet: OCaml refuses to fork
   once one has been spawned, and nothing before a solver is built spawns
   one. *)
(* [solve_pcsp_parts ~filename parts]: the answer to an SMT-LIB constraint file
   from the answers to its parts over disjoint unknowns
   ([PCSP.ComponentSplit.split]), each solved by this same executable, with
   the same arguments, on a file holding only that part.

   Contract: the file is the conjunction of its parts, so it is [unsat] when
   some part is (the first such part's output is printed as it is, and the
   parts after it are not solved), [sat] when every part is (one [sat] line
   whose count is the sum of the parts' counts, then each part's solution
   lines in order), and otherwise the first answer that is neither (an
   [unknown], a [timeout], or no answer at all, printed as [unknown]): a part
   left undecided leaves the file undecided whatever the others answer, but a
   later part can still refute it, so every part is solved before that answer
   is given.  The parts run one at a time, fewest unknowns first, each in a
   process of its own: a part is then read and solved exactly as an input of
   its own would be, re-readings of the input under other reader switches
   included, and no state of one part's solve reaches another's.  A part's
   diagnostics go to this process's standard error as they come.  Each part's
   file is written to the current directory and removed once its process has
   ended.

   Why: a constraint file emitted per function of a program (one group of
   unknowns for each function's contract and invariants) is solved as one
   problem, and the problem's candidate search then moves every unknown's
   template together; three such parts of a closure client, each answered in
   under a second alone, had no answer in 300 s together. *)
let solve_pcsp_parts ~filename parts =
  let argv = Sys.get_argv () in
  let prog = Sys_unix.executable_name in
  let pid = Core_unix.getpid () |> Pid.to_int in
  let run_part k text =
    let part_file = sprintf "temp_part_%d_%d.smt2" pid k in
    Out_channel.write_all part_file ~data:text;
    let args =
      Array.map argv ~f:(fun a -> if String.equal a filename then part_file else a)
    in
    Out_channel.flush stdout;
    Out_channel.flush stderr;
    let rd, wr = Caml_unix.pipe ~cloexec:true () in
    let child =
      Caml_unix.create_process prog args Caml_unix.stdin wr Caml_unix.stderr
    in
    Common.ForkGuard.register child;
    Caml_unix.close wr;
    let ic = Caml_unix.in_channel_of_descr rd in
    let out = In_channel.input_all ic in
    In_channel.close ic;
    (try ignore (Caml_unix.waitpid [] child) with Caml_unix.Unix_error _ -> ());
    Common.ForkGuard.unregister child;
    (try Stdlib.Sys.remove part_file with Sys_error _ -> ());
    out
  in
  let verdict out =
    match String.split_lines out with
    | first :: _ -> (
        match String.lsplit2 first ~on:',' with
        | Some (v, _) -> v
        | None -> String.strip first)
    | [] -> ""
  in
  let count out =
    match String.split_lines out with
    | first :: _ -> (
        match String.lsplit2 first ~on:',' with
        | Some (_, c) -> (
            match String.lsplit2 c ~on:',' with
            | Some (c, _) -> Option.value ~default:0 (Int.of_string_opt c)
            | None -> Option.value ~default:0 (Int.of_string_opt c))
        | None -> 0)
    | [] -> 0
  in
  let rec loop k sats undecided = function
    | [] -> (
        match undecided with
        | Some out ->
            let first =
              match String.split_lines out with
              | first :: _ when not (String.is_empty (String.strip first)) ->
                  first
              | _ -> "unknown"
            in
            print_endline first
        | None ->
            let sats = List.rev sats in
            printf "sat,%d\n"
              (List.sum (module Int) sats ~f:count);
            List.iter sats ~f:(fun out ->
                match String.split_lines out with
                | _ :: rest -> List.iter rest ~f:print_endline
                | [] -> ()))
    | text :: rest -> (
        let out = run_part k text in
        match verdict out with
        | "unsat" -> print_string out
        | "sat" -> loop (k + 1) (out :: sats) undecided rest
        | _ ->
            loop (k + 1) sats
              (match undecided with None -> Some out | some -> some)
              rest)
  in
  loop 0 [] None parts;
  Out_channel.flush stdout;
  Ok ()

(* the parts of [filename] when the configuration asks for the split and the
   input is a plain SMT-LIB file that has two or more *)
let split_parts cfg filename =
  match cfg with
  | CoAR.Solver.Config.PCSat c
    when c.PCSat.Config.split_parts
         && Option.equal String.equal
              (snd (Filename.split_extension filename))
              (Some "smt2") ->
      PCSP.ComponentSplit.split (In_channel.read_all filename)
  | _ -> None

let solve_smt ~print ~report_error ~solve filename =
  match snd (Filename.split_extension filename) with
  | Some "smt2" -> (
      let sexps = SMT.Smtlib2.read_smt2_sexps filename in
      let threshold = SMT.Smtlib2.threshold_of_sexps sexps in
      let solve_check ?check () =
        solve ?threshold (fun () ->
            SMT.Smtlib2.of_smt2_sexps ~print ~inline:true (*ToDo*) ?check sexps)
      in
      match SMT.Smtlib2.count_checks sexps with
      | n when n <= 1 -> solve_check ()
      | n ->
          let rec from k =
            if k > n then Ok ()
            else (
              Out_channel.flush stdout;
              Out_channel.flush stderr;
              match Common.ForkGuard.fork () with
              | `In_the_child -> (
                  match solve_check ~check:k () with
                  | Ok () -> Common.ProcessExit.exit 0
                  | Error err -> report_error (Error.to_string_hum err)
                  | exception Common.Refusal.Refused msg -> report_error msg
                  | exception exn ->
                      (* the copy must never return into this loop *)
                      eprintf "Uncaught exception in check %d:\n  %s\n%s" k
                        (Exn.to_string exn)
                        (Printexc.get_backtrace ());
                      Common.ProcessExit.exit 2)
              | `In_the_parent pid -> (
                  Common.ForkGuard.register (Core.Pid.to_int pid);
                  let status = Core_unix.waitpid pid in
                  Common.ForkGuard.unregister (Core.Pid.to_int pid);
                  match status with
                  | Ok () -> from (k + 1)
                  | Error (`Exit_non_zero code) -> Common.ProcessExit.exit code
                  | Error (`Signal s) ->
                      report_error
                        (sprintf "check %d of %d ended by signal %s" k n
                           (Signal.to_string s))))
          in
          from 1)
  | _ -> wrong_extension ~expected:["smt2"] filename

(* [-] names standard input, which is read as an EHMTT: no extension is
   there to choose the dialect, and EHMTT is what the original EHMTT verifier
   read from standard input. *)
let load_homc ~print filename =
  if String.equal filename "-" then Ok (HOMC.Problem.from_ehmtt_stdin ~print ())
  else
    match snd (Filename.split_extension filename) with
    | Some ("hrs" | "hors") -> Ok (HOMC.Problem.from_hors_file ~print filename)
    | Some ("hmtt" | "ehmtt") ->
        Ok (HOMC.Problem.from_ehmtt_file ~print filename)
    | _ -> wrong_extension ~expected:["hrs"; "hors"; "hmtt"; "ehmtt"] filename

let load_pcsp ~print filename =
  match snd (Filename.split_extension filename) with
  | Some "clp" -> Ok (PCSP.Parser.from_clp_file ~print filename)
  | _ when has_ext_or_gz [ "smt2" ] filename -> (
      match snd (Filename.split_extension filename) with
      | Some "gz" ->
          Ok
            (PCSP.Parser.from_gzipped_smt2_file ~print ~inline:true (*ToDo*)
               ~skolem_pred:true filename)
      | _ ->
          (* [COAR_READ_STAGE] set: the reader's stages, and the end of the
             reading, go to stderr with the seconds since the reading began *)
          let t0 = Common.Clock.now_s () in
          if Option.is_some (Sys.getenv "COAR_READ_STAGE") then
            PCSP.Parser.stage_trace := (fun l -> eprintf "%s\n%!" l);
          let pcsp =
            PCSP.Parser.from_smt2_file ~print ~inline:true (*ToDo*)
              ~skolem_pred:true filename
          in
          if Option.is_some (Sys.getenv "COAR_READ_STAGE") then
            eprintf "[load] returned at %.2f s\n%!" (Common.Clock.now_s () -. t0);
          Ok pcsp)
  | _ -> wrong_extension ~expected:["clp"; "smt2"; "smt2.gz"] filename

(* [.smt2] in the input language of the PolyQEnt tool; [PolyQEnt.Input] says
   what is read and what is refused *)
let load_pqe ?int_as_real ~print filename =
  match snd (Filename.split_extension filename) with
  | Some "smt2" -> PolyQEnt.Input.from_file ?int_as_real ~print filename
  | _ -> wrong_extension ~expected:[ "smt2" ] filename

let load_sygus filename =
  match snd (Filename.split_extension filename) with
  | Some "sl" -> SyGuS.Parser.from_file filename
  | _ -> wrong_extension ~expected:["sl"] filename

let load_chcmax ~print filename =
  match snd (Filename.split_extension filename) with
  | Some "smt2" ->
      Result.Monad_infix.(
        load_pcsp ~print filename >>= (CHCOpt.Problem.of_pcsp >> Or_error.return))
  | _ -> wrong_extension ~expected:["smt2"] filename

(* [.smt2] is the SMT-LIB2 spelling of a fixpoint-equation system with [mu] and
   [nu] marker constants (MuFolder's input format); [MuCLP.FixSmt2] says what is
   read and what is refused. *)
let load_muclp ~print filename =
  match snd (Filename.split_extension filename) with
  | Some "hes" -> MuCLP.Util.from_file ~print filename
  | Some "smt2" -> MuCLP.FixSmt2.from_file ~print filename
  | _ -> wrong_extension ~expected:["hes"; "smt2"] filename

(* An HFL problem is read by its solver, which tells an HES ([.in], the
   tools' extension, or [.hfl]) from its OCaml representation ([.ml]);
   [.hes] is muCLP's and is not accepted here. *)
let load_hfl filename =
  match snd (Filename.split_extension filename) with
  | Some ("in" | "hfl" | "ml") -> Ok filename
  | _ -> wrong_extension ~expected:[ "in"; "hfl"; "ml" ] filename

(* A quantitative HFL problem is an OCaml file in an expectation mode;
   [.qhfl] is reserved for a text syntax that does not exist yet. *)
let load_qhfl filename =
  match snd (Filename.split_extension filename) with
  | Some "ml" -> Ok filename
  | Some "qhfl" ->
      Or_error.error_string
        "refused: QHFL has no text syntax yet; give its OCaml representation \
         (.ml) in an expectation mode"
  | _ -> wrong_extension ~expected:[ "ml" ] filename

let load_qfl ~print filename =
  match snd (Filename.split_extension filename) with
  | Some "qhes" -> QFL.Util.from_file ~print filename
  | _ -> wrong_extension ~expected:["qhes"] filename

(* the programs of a pGCL file, one per query (per index of a query with
   vectors), grouped as [PGCL.Util.groups_from_file] groups them *)
let load_pgcl_groups ~print filename =
  match snd (Filename.split_extension filename) with
  | Some "pgcl" -> PGCL.Util.groups_from_file ~print filename
  | _ -> wrong_extension ~expected:["pgcl"] filename

let load_sgcl ~print filename =
  match snd (Filename.split_extension filename) with
  | Some "sgcl" -> SGCL.Util.from_file ~print filename
  | _ -> wrong_extension ~expected:["sgcl"] filename

let load_cltl ~print ~semantics filename =
  match snd (Filename.split_extension filename) with
  | Some "c" -> C.Parser.from_cltl_file_with ~print ~semantics filename
  | _ -> wrong_extension ~expected:["c"] filename

let load_cctl ~print ~semantics filename =
  match snd (Filename.split_extension filename) with
  | Some "c" -> C.Parser.from_cctl_file_with ~print ~semantics filename
  | _ -> wrong_extension ~expected:["c"] filename

let load_lts ?division ~blocks ~integers filename =
  match snd (Filename.split_extension filename) with
  | Some "t2" ->
      Result.bind (LTS.Parser.from_file ?division ~blocks ~integers filename)
        ~f:(fun ((start, _, _, _, trans, _) as lts) ->
          (* A file with neither a START line nor a transition (an empty
             file, or one holding only comments) has no runs, so every mode
             would answer by vacuity: terminating, never non-terminating,
             safe.  Such files are what a C-to-T2 converter leaves when it
             gives up on a program (on recursion, for instance), so the
             vacuous answer contradicts the program about as often as it
             agrees with it; the file states no question and is refused.  A
             START line with no transitions is a one-location system and is
             still answered. *)
          if Option.is_none start && List.is_empty trans then
            Or_error.error_string
              "the file has no START line and no transition, so it states no \
               transition system to ask about"
          else Ok lts)
  | _ -> wrong_extension ~expected:["t2"] filename

(* The T2 text of a relational specification's copy written in C ([.c],
   [.i]) or LLVM IR ([.ll], [.bc]): clang 19 with Athena's flags (a C file),
   then llvm2lts for the termination property, so that returning from
   [main] is a move to a location with no successor, the copy's final
   state.  The integers are mathematical and a [__VERIFIER_nondet_T] is any
   integer, as in the T2 copies and the paper's programs; a global declared
   only has an arbitrary initial value (llvm2lts's no-effect reading of
   externals), which is how a copy states its inputs.  The assumptions
   llvm2lts makes are printed on stderr; a translation that held a float
   value is refused, since it over-approximates the program. *)
let rel_translate path =
  let open Or_error.Monad_infix in
  (if Athena.Llvm2ltsEntry.available then Ok ()
   else
     (* the stub's reason, which says how to obtain the translation *)
     Athena.Llvm2ltsEntry.translate ~data_model:LP64 ~mode:Int
       ~property:Termination path
     |> Or_error.tag
          ~tag:"a copy in C or LLVM IR is not supported by this build"
     >>= fun _ ->
     Or_error.error_string
       "a copy in C or LLVM IR is not supported by this build")
  >>= fun () ->
  (match Athena.Config.of_yojson (`Assoc []) with
  | Ok cfg -> Ok cfg
  | Error e -> Or_error.error_string ("Athena's default configuration: " ^ e))
  >>= fun cfg ->
  Athena.Pipeline.with_work_dir cfg @@ fun dir ->
  let path = Filename_unix.realpath path in
  (match snd (Filename.split_extension path) with
  | Some ("c" | "i") -> (
      let ll = dir ^/ "copy.ll" in
      match
        Athena.Pipeline.compile cfg ~data_model:Athena.Pipeline.LP64
          ~shift_check:false ~dir ~c_file:path ~ll
      with
      | None -> Ok ll
      | Some reason -> Or_error.error_string reason)
  | _ -> Ok path)
  >>= fun ll ->
  Athena.Llvm2ltsEntry.translate ~unbounded_nondet:true
    ~external_no_effect:true ~data_model:LP64 ~mode:Int ~property:Termination
    ll
  >>= function
  | Athena.Llvm2ltsEntry.Failed reason -> Or_error.error_string reason
  | T2 { floats_held = true; _ } ->
      Or_error.error_string
        "the translation holds a float value, so it over-approximates the \
         program"
  | T2 { text; floats_held = false; assumptions } ->
      List.iter assumptions ~f:(fun a ->
          prerr_endline (sprintf "assumption (%s): %s" path a));
      Ok text

(* A relational specification ([.rel]) names copies of T2 transition systems
   (or C programs and LLVM IR, through [rel_translate]) and the relation
   between their runs; [PCSP.LtsRel] reads it and generates the constraint
   problem. *)
let load_rel ~print ~blocks ~prophecy ~projection filename =
  match snd (Filename.split_extension filename) with
  | Some "rel" ->
      Ok
        (PCSP.LtsRel.clauses_of_file ~print ~blocks ~prophecy ~projection
           ~translate:rel_translate filename)
  | _ -> wrong_extension ~expected:["rel"] filename

(* A temporal specification ([.mucal]) names a T2 program and a modal
   mu-calculus, CTL, LTL or Buechi property of it; [C.LtsLtl] reduces the
   first two to a muCLP problem ([MuCLP.LtsMuCal]) and the last two to a
   transition system with a Buechi set, through an automaton product for
   LTL. *)
let load_mucal ~print ~blocks ~division ~route ~frozen_invariants ~semantics
    filename =
  match snd (Filename.split_extension filename) with
  | Some "mucal" ->
      (* a program in C or LLVM IR: llvm2lts's translation, with every global
         [g_x] named [x], as a relational specification's copy reads it *)
      let translate path =
        let open Or_error.Monad_infix in
        rel_translate path >>= fun text ->
        LTS.Parser.from_string ~integers:Ast.IntegerReading.Mathematical text
        >>| fun lts ->
        PCSP.LtsRel.of_translated ~cname:"program" ~file:path lts
      in
      Ok
        (C.LtsLtl.problem_of_file ~print ~blocks ~division ~route
           ~frozen_invariants ~semantics
           ~translate filename)
  | _ -> wrong_extension ~expected:["mucal"] filename

(* The HWMCC 2019 word-level track names 181 of its BTOR2 models [.btor], and none of them is
   in the legacy BTOR format: the extension does not tell the two apart, and only BTOR2 is
   read, so a legacy file is refused by the reader at its first line that BTOR2 lacks. *)
let load_btor2 filename =
  match snd (Filename.split_extension filename) with
  | Some ("btor2" | "btor") ->
      Or_error.map ~f:BTOR2.Problem.ts_of (BTOR2.Parser.from_file filename)
  | _ -> wrong_extension ~expected:["btor2"; "btor"] filename

let load_plts ~print filename =
  match snd (Filename.split_extension filename) with
  | Some "smt2" -> PLTS.Parser.from_file ~print filename
  | _ -> wrong_extension ~expected:["smt2"] filename

(* The direct LLVM frontend's answer: a muCLP problem to solve, several
   named ones (-p llvmconc) answered one line each, or UNKNOWN,
   which is answered MAYBE (the LTS vocabulary the competition wrappers read)
   with its reason on standard error.  With the map from the loop heads to
   the C program, a YES whose backend returns the solution is followed by one
   line per loop head: the invariant the solution gives it over C variables,
   or why there is none (LLVMWitness.Cinvariant).  A YES without a solution
   is followed by nothing, which a correctness witness reads as no
   invariant. *)
let llvm_answer ~solve_muclp ~solve_obligations = function
  | LlvmEntry.Problem (p, map, refutation, var_priority) ->
      (* the variable priority is a tier per argument position of the
         problem's predicates; MuVal reads it only when its configuration's
         [template_tiers] asks, and every other backend ignores it *)
      solve_muclp
        ?after_verdict:(Option.map map ~f:LLVMWitness.Cinvariant.after_verdict)
        ?inexact:
          (match refutation with
          | LlvmEntry.Sound -> None
          | Unsound reason -> Some reason)
        ?template_tiers:(Some var_priority)
        p
  | LlvmEntry.Problems { problems; derived; approximate } -> solve_obligations ~approximate ~derived problems
  | LlvmEntry.Unknown reason ->
      prerr_endline ("unknown: " ^ reason);
      print_endline "MAYBE";
      Or_error.return ()

let load_llvm ~property ~config filename =
  match snd (Filename.split_extension filename) with
  | Some ("ll" | "bc") ->
      LlvmEntry.translate ~property ~config filename
  | _ -> wrong_extension ~expected:["ll"; "bc"] filename

(* Athena's route reads a C program, preprocessed or not *)
let check_c_input filename =
  match snd (Filename.split_extension filename) with
  | Some ("c" | "i") -> Ok ()
  | _ -> wrong_extension ~expected:[ "c"; "i" ] filename

(* the file reader owns its channel; a syntax error comes back as an error
   carrying the file, line and column *)
let load_xmltype filename =
  match snd (Filename.split_extension filename) with
  | Some "xt" -> Grammar.RegTreeExpReader.from_file filename
  | _ -> wrong_extension ~expected:[ "xt" ] filename

let main filename solver problem verbose btor2_witness c_data_model () =
  let open Or_error.Monad_infix in
  (* an empty target is what a wrapper passes when its certificate argument is missing; read
     as a path, it would make every witness fail to be written, and under a configuration
     that withholds an unwitnessed answer every [sat] be withheld *)
  if Option.exists btor2_witness ~f:String.is_empty then
    usage_error
      "--btor2-witness: expected stdout or a file path, got an empty string";
  let c_data_model =
    match c_data_model with
    | "LP64" -> Athena.Pipeline.LP64
    | "ILP32" -> Athena.Pipeline.ILP32
    | other ->
        usage_error
          (sprintf "--c-data-model: expected LP64 or ILP32, got %s" other)
  in
  (* COAR_PHASE_TIME set: the phase-time account is on from the start of
     solving, for every backend (PCSat's own [phase_time_report] starts it only
     when a PCSat solver is built, which a fixpoint solver does after its own
     preprocessing); a diagnostic switch, the account changes no result.
     Started once the configuration is read and, for a portfolio, in each
     stage's copy, never in the process that runs the stages: the account's
     signal watcher is a thread, which a forked copy would not have, while it
     would keep the account's own SIGTERM handler, and so ignore SIGTERM. *)
  let enable_phase_time () =
    if Option.is_some (Sys.getenv "COAR_PHASE_TIME") then
      Common.PhaseTime.enable ()
  in
  let module Debug =
    Debug.Make ((val Debug.Config.(if verbose then enable else disable))) in
  (* What reaches the end of this function as an [Error], or as a [Refused],
     is something a reader or a solver said about itself in words: an input it
     does not handle, a pairing it declines, a failure it noticed.  It is
     printed as one line on standard error with status 1.  The previous
     [ok_exn] printed it as an OCaml backtrace whose frames named only this
     function, which added nothing to the message and made a refusal
     indistinguishable from a crash.  Every other exception still escapes
     unchanged, with its backtrace. *)
  let report_error msg =
    prerr_endline ("error: " ^ msg);
    (* a parallel backend may report its error while other domains still run *)
    Common.ProcessExit.exit 1
  in
  match
    try
      `Done
        ( problem >>= fun problem ->
          let solver =
            Option.value_or_thunk solver ~default:(fun () ->
                default_config_file problem)
          in
          load_solver_config problem solver >>= fun cfg ->
          (* a missing input is refused once, here, instead of by whichever
             reader first opens it; [-p homc] reads [-] as standard input *)
          if
            String.is_empty filename
            || (not
                  (ProblemKind.equal problem PHOMC && String.equal filename "-"))
               && not (Sys_unix.file_exists_exn ~follow_symlinks:true filename)
          then usage_error (sprintf "cannot read %s: no such file" filename);
          (* SMT sessions choose a stage separately for each check, before
             its reader installs any process-global environments. *)
          let cfg =
            if ProblemKind.equal problem PSMT then cfg
            else Solver.Config.stage_to_run ~print:Debug.print cfg
          in
          (* process-wide, and before any solver domain exists (and before
             the phase account's writer thread) *)
          if Solver.Config.hold_z3_objects cfg then
            Z3Smt.Z3interface.hold_objects ();
          if not (ProblemKind.equal problem PSMT) then enable_phase_time ();
      let module Config = struct
        let config = cfg
      end in
      let module Solver = Solver.Make (Config) in
      (* The frontend's choices the configuration states.  Every T2 file the
         user names (the input itself, or the program of a .mucal or .rel
         specification) receives [block_reading] explicitly; every C program
         uses the process-wide range choice for wide nondeterministic values. *)
      let frontend = Solver.frontend () in
      C.CSyntax.bound_wide_nondets :=
        (match frontend.c_wide_nondets with
        | Width_bounded -> true
        | Sign_bounded -> false);
      let block_reading =
        (match frontend.t2_block_reading with
        | Simultaneous -> LTS.Problem.Simultaneous
        | Sequential -> LTS.Problem.Sequential)
      in
      let omega_translation =
        match frontend.omega_translation with
        | Syntactic -> PGCL.Util.Syntactic
        | Product -> PGCL.Util.Product
      in
      let omega_mode =
        match frontend.omega_equations with
        | Dep -> QFL.OmegaTrans.Dep
        | Plain -> QFL.OmegaTrans.Plain
      in
      let llvm_config = frontend.llvmfront in
      (* the T2 reader's reading of [/] in LTL-VerP's dialect is the
         backend configuration's choice *)
      let load_lts =
        load_lts ~blocks:block_reading ~division:(Solver.lts_division ())
      in
      (* and its reading of the integers, the configuration's [t2_integers] *)
      let lts_reading () = Solver.lts_integers () in
      (* the classes whose T2 programs are read over the integers only *)
      let integers_only what =
        lts_reading () >>= function
        | Ast.IntegerReading.Mathematical -> Or_error.return ()
        | Ast.IntegerReading.Bit_vector _ ->
            Or_error.error_string
              (sprintf
                 "%s reads the program's transition system over the \
                  integers only; this configuration's t2_integers asks for \
                  the bit-vector reading, which is not supported"
                 what)
      in
      Debug.print
      @@ lazy
           (sprintf "*********** %s solving mode ************\n"
           @@ show_problem problem);
      match problem with
      | PSAT -> load_sat ~print:Debug.print filename >>= Solver.solve_sat
      | PDQSAT -> load_dqsat ~print:Debug.print filename >>= Solver.solve_dqsat
      | PHOSAT -> load_hosat filename >>= Solver.solve_hosat
      | PSMT ->
          solve_smt ~print:Debug.print ~report_error
            ~solve:(fun ?threshold read ->
              let cfg =
                CoAR.Solver.Config.stage_to_run ~print:Debug.print cfg
              in
              enable_phase_time ();
              let module CheckSolver = CoAR.Solver.Make (struct
                let config = cfg
              end) in
              CheckSolver.solve_smt ?threshold (read ()))
            filename
      | PHOMC -> (
          load_homc ~print:Debug.print filename >>= fun homc ->
          (* TRecS and HorSat2 decide HORS problems, each reading either
             automaton dialect; an EHMTT program is EffCaml's, which reduces
             it to HORS problems for the checker its configuration names.
             The wrappers refuse an EHMTT too, but the whole command ends in
             [ok_exn], which would turn their message into an OCaml
             backtrace; say it in one line with a non-zero status instead,
             which is what a harness can act on.  The pairing is decided
             here, once the input is read, because the extension that tells
             the two kinds apart is not known to the compatibility table. *)
          match (cfg, homc) with
          | CoAR.Solver.Config.TRecS _, HOMC.Problem.EHMTT _ ->
              usage_error
                "TRecS decides a HORS problem (.hrs, .hors); this input is an \
                 EHMTT program, which EffCaml verifies with TRecS as its \
                 checker (-c config/solver/effcaml_trecs.json)"
          | CoAR.Solver.Config.HorSat2 _, HOMC.Problem.EHMTT _ ->
              usage_error
                "HorSat2 decides a HORS problem (.hrs, .hors); this input is an \
                 EHMTT program, which EffCaml verifies with HorSat2 as its \
                 checker (-c config/solver/effcaml.json)"
          | _ -> Solver.solve_homc homc)
      | PSyGuS ->
          load_sygus filename >>= Solver.solve_sygus ~filename:(Some filename)
      | PPCSP -> (
          match split_parts cfg filename with
          | Some parts -> solve_pcsp_parts ~filename parts
          | None ->
          (* PCSat reads an [.smt2] input a second time when its configuration
             asks the reader for a switch, and a third time to learn which
             unknowns every solution makes [true]; with [reader.laws.read_once] the
             switches are set before this, the first reading, PCSat keeps it,
             and the reading keeps its assertions for that question *)
          (match cfg with
          | CoAR.Solver.Config.PCSat c when c.PCSat.Config.reader.laws.read_once ->
              PCSP.Parser.keep_plain_assertions := true;
              (* and the least-definition probe builds its problem from the
                 assertions the problem in hand was made from, when they are
                 the ones its own reading would start from *)
              PCSP.Parser.keep_least_definition_base :=
                (match c.PCSat.Config.probes.least_definition.mode with
                | Off -> false
                | Sequential | Raced -> true)
          | CoAR.Solver.Config.MuCyc c -> (
              (* MuCyc's UCHC procedure reads the assertions as written *)
              match c.MuCyc.Config.proof_search with
              | Uchc_refine | Uchc_bounded_unfolding ->
                  PCSP.Parser.keep_plain_assertions := true
              | Frame_search | Relational -> ())
          (* so do MuVal's and MuStrat's: a universally quantified Horn
             system is solved from its assertions as written *)
          | CoAR.Solver.Config.MuVal _ | CoAR.Solver.Config.MuStrat _ ->
              PCSP.Parser.keep_plain_assertions := true
          (* the printer's muCLP form of a UCHC system reads them too *)
          | CoAR.Solver.Config.Printer
              { Printer.Config.pcsp_format = Printer.Config.Uchc_as_muclp; _ } ->
              PCSP.Parser.keep_plain_assertions := true
          | _ -> ());
          (* with PCSat's [phase_time_report], the account starts here, so
             that the first reading of the input and the solving entry's
             checks before PCSat (the known-function context admission) are
             phases of the report rather than its "unaccounted" time; the
             solver's own [enable] is then a no-op *)
          (match cfg with
          | CoAR.Solver.Config.PCSat c when c.PCSat.Config.phase_time_report ->
              Common.PhaseTime.enable ()
          | _ -> ());
          let read_and_solve () =
            Common.PhaseTime.with_phase "read-input" (fun () ->
                load_pcsp ~print:Debug.print filename)
            >>= Solver.solve_pcsp ~filename:(Some filename)
                  ~require_context_model:
                    (has_ext_or_gz [ "smt2" ] filename
                    &&
                    match cfg with
                    | CoAR.Solver.Config.Printer _ -> false
                    | _ -> true)
          in
          (match cfg with
          | CoAR.Solver.Config.PCSat c ->
              PCSat.Solver.with_reader_policy c read_and_solve
          | _ -> read_and_solve ()))
      | PCHCMax ->
          load_chcmax ~print:Debug.print filename
          >>= Solver.solve_chcopt ~filename:(Some filename)
      | PPQE ->
          (* the reading of a declared Int is the PolyQEnt backend's
             configuration ([int_reading]) *)
          let int_as_real =
            match cfg with
            | CoAR.Solver.Config.PolyQEnt { PolyQEnt.Config.int_reading = As_real; _ } -> true
            | _ -> false
          in
          load_pqe ~int_as_real ~print:Debug.print filename >>= Solver.solve_pqe
      | PMuCLP ->
          Common.PhaseTime.with_phase "read-input" (fun () ->
              load_muclp ~print:Debug.print filename)
          >>= Solver.solve_muclp
      | PMuCLPInter ->
          load_muclp ~print:Debug.print filename
          >>= Solver.solve_muclp_interactive
      | PQFL -> load_qfl ~print:Debug.print filename >>= Solver.solve_qfl
      | PPGCL when (match cfg with CoAR.Solver.Config.Printer _ -> true | _ -> false) ->
          (* the QFL problem the program reduces to, in the syntax of [-p qfl] *)
          load_pgcl_groups ~print:Debug.print filename >>= fun groups ->
          (* one problem per query of the file (per index of a query with
             vectors), in order *)
          let printed =
            PGCL.Util.printable_problems_of ~omega_translation ~omega_mode
              ~print:Debug.print groups
          in
          Solver.solve_qfl
            ?header:(Option.bind (List.hd printed) ~f:snd)
            (List.map printed ~f:fst)
      | PPGCL -> (
          (* A progress note, so it goes with the frontend diagnostics: stdout carries the
             answers only, and a runner reads the verdict from its first line. *)
          Debug.print @@ lazy "Solving pGCL...";
          load_pgcl_groups ~print:Debug.print filename >>= fun groups ->
          (* a file may ask several bounds of one program: the reader returns
             one program per query, in order, and each is answered on its own
             line; the first query that is not a bound query ends the run as
             before *)
          let problems =
            PGCL.Util.problems_of ~omega_translation ~omega_mode
              ~print:Debug.print groups
          in
          match
            List.find problems ~f:(fun (_, problem) -> Option.is_none problem)
          with
          | None ->
              let problems = List.filter_map problems ~f:snd in
              List.iter problems ~f:(fun problem ->
                  Debug.print
                  @@ lazy
                       (sprintf "*********** QFL problem ************\n%s"
                          (QFL.Problem.str_of problem)));
              Solver.solve_qfl problems
          (* Only a bound query is reduced to a solvable problem.  This used to be
             [Or_error.return ()], so the run printed "Solving pGCL..." and exited 0 with no
             answer -- indistinguishable from success, and the quietest way to be broken. *)
          | Some (pgcl, _) ->
              (* Printed and exited rather than returned as an [Or_error]: the whole command
                 ends in [ok_exn], so an error value reaches the user as an OCaml backtrace,
                 which is the wrong shape for "this input asks for something the tool does not
                 reduce". One line and a non-zero status is what a harness can act on. *)
              print_endline
              @@ sprintf
                   "unsupported query: this pGCL program asks for %s, and only a bound query \
                    is reduced to a solvable problem"
                   (PGCL.PgclSyntax.Query.describe pgcl.query);
              Common.ProcessExit.exit 1)
      | PSGCL -> (
          match cfg with
          | CoAR.Solver.Config.Printer _ ->
              (* the program as the reader built it, as a comment, and the
                 QFL problem it reduces to, in the syntax of [-p qfl] *)
              load_sgcl ~print:Debug.print filename >>= fun sgcl ->
              Solver.solve_qfl
                ~header:(SGCL.SgclSyntax.Program.str_of sgcl)
                [ SGCL.Util.problem_of ~filename ~print:Debug.print sgcl ]
          | _ ->
              Debug.print @@ lazy "Solving SGCL...";
              load_sgcl ~print:Debug.print filename >>= fun sgcl ->
              Or_error.return
                [ SGCL.Util.problem_of ~filename ~print:Debug.print sgcl ]
              >>= Solver.solve_qfl)
      | PCLTL ->
          load_cltl ~print:Debug.print
            ~semantics:(Solver.temporal_semantics ())
            filename
          >>= Solver.solve_muclp
      | PCCTL ->
          load_cctl ~print:Debug.print
            ~semantics:(Solver.temporal_semantics ())
            filename
          >>= Solver.solve_muclp
      | PLTSSafe ->
          lts_reading () >>= fun integers ->
          load_lts ~integers filename >>= fun lts ->
          Solver.solve_lts ~print:Debug.print (lts, LTS.Problem.Safe)
      | PLTSNSafe ->
          lts_reading () >>= fun integers ->
          load_lts ~integers filename >>= fun lts ->
          Solver.solve_lts ~print:Debug.print (lts, LTS.Problem.NonSafe)
      | PLTSTerm ->
          lts_reading () >>= fun integers ->
          load_lts ~integers filename >>= fun lts ->
          Solver.solve_lts ~print:Debug.print (lts, LTS.Problem.Term)
      | PLTSNTerm ->
          lts_reading () >>= fun integers ->
          load_lts ~integers filename >>= fun lts ->
          Solver.solve_lts ~print:Debug.print (lts, LTS.Problem.NonTerm)
      | PLTSBuchi ->
          lts_reading () >>= fun integers ->
          load_lts ~integers filename >>= fun lts ->
          Solver.solve_lts ~print:Debug.print (lts, LTS.Problem.Buchi)
      | PLTSExBuchi ->
          lts_reading () >>= fun integers ->
          load_lts ~integers filename >>= fun lts ->
          Solver.solve_lts ~print:Debug.print (lts, LTS.Problem.ExBuchi)
      | PLTSMuCal -> (
          integers_only "temporal verification (-p ltsmucal)" >>= fun () ->
          load_mucal ~print:Debug.print ~blocks:block_reading
            ~division:(Solver.lts_division ())
            ~route:(Solver.automaton_route ())
            ~frozen_invariants:(Solver.frozen_location_invariants ())
            ~semantics:(Solver.temporal_semantics ())
            filename
          >>= function
          | C.LtsLtl.Muclp muclp -> Solver.solve_muclp muclp
          | C.LtsLtl.Product { lts; mode; dual } ->
              (* the Buechi modes' own conversion; the answer is the
                 specification's, valid or invalid *)
              let muclp = Solver.muclp_of_lts ~print:Debug.print (lts, mode) in
              Solver.solve_muclp
                (if dual then MuCLP.Util.get_dual muclp else muclp)
          | C.LtsLtl.Parity { lts; priority; top } ->
              (* a parity automaton product: valid iff every run meets the
                 parity condition *)
              Solver.solve_muclp
                (Solver.muclp_of_parity_lts ~print:Debug.print ~priority ~top
                   lts))
      | PLTSRel -> (
          integers_only "relational verification (-p ltsrel)" >>= fun () ->
          load_rel ~print:Debug.print ~blocks:block_reading
            ~prophecy:
              (match frontend.rel_choice with
              | With_prophecy -> true
              | Without_prophecy -> false)
            ~projection:
              (match frontend.rel_variables with
              | Observable -> true
              | All_variables -> false)
            filename
          >>= fun clauses ->
          match cfg with
          | CoAR.Solver.Config.Printer _ ->
              (* the generated problem as a .clp file, which -p pcsp reads
                 back to the problem solved here *)
              print_string (PCSP.LtsRel.clp_of_clauses ~source:filename clauses);
              Out_channel.flush stdout;
              Or_error.return ()
          | _ ->
              Solver.solve_pcsp ~filename:(Some filename)
                (PCSP.LtsRel.problem_of_clauses ~print:Debug.print clauses))
      | PLTSTermInter ->
          lts_reading () >>= fun integers ->
          load_lts ~integers filename >>= fun lts ->
          Solver.solve_lts_interactive ~print:Debug.print lts
      | PPLTSTerm ->
          Common.PhaseTime.with_phase "read-input" (fun () ->
              load_plts ~print:Debug.print filename)
          >>= fun plts ->
          Solver.solve_plts ~print:Debug.print (plts, PLTS.Problem.Term)
      | PPLTSNTerm ->
          load_plts ~print:Debug.print filename >>= fun plts ->
          Solver.solve_plts ~print:Debug.print (plts, PLTS.Problem.NonTerm)
      | POCaml -> Solver.solve_ml filename
      | PHFL -> load_hfl filename >>= Solver.solve_hfl
      | PQHFL -> load_qhfl filename >>= Solver.solve_qhfl
      | PBTOR2 ->
          load_btor2 filename
          >>= Solver.solve_btor2 ~print:Debug.print
                ?witness:(Option.map btor2_witness ~f:BTOR2.Witness.target_of_string)
                ~strict:
                  (match frontend.btor2_unwitnessed with
                  | Withheld -> true
                  | Answered -> false)
      | PLLVMSafe ->
          load_llvm ~property:LlvmEntry.Unreach_call
            ~config:llvm_config filename
          >>= llvm_answer ~solve_muclp:Solver.solve_muclp_lts
                ~solve_obligations:Solver.solve_muclp_obligations
      | PLLVMTerm ->
          load_llvm ~property:LlvmEntry.Termination
            ~config:llvm_config filename
          >>= llvm_answer ~solve_muclp:Solver.solve_muclp_lts
                ~solve_obligations:Solver.solve_muclp_obligations
      | PLLVMConc ->
          load_llvm ~property:LlvmEntry.Thread_obligations
            ~config:llvm_config filename
          >>= llvm_answer ~solve_muclp:Solver.solve_muclp_lts
                ~solve_obligations:Solver.solve_muclp_obligations
      | PCTerm ->
          check_c_input filename >>= fun () ->
          Solver.solve_c ~print:Debug.print
            ~data_model:c_data_model
            ~property:Athena.Pipeline.Termination filename
      | PCSafe ->
          check_c_input filename >>= fun () ->
          Solver.solve_c ~print:Debug.print
            ~data_model:c_data_model
            ~property:Athena.Pipeline.Unreach_call filename
      | PCMemSafe ->
          check_c_input filename >>= fun () ->
          Solver.solve_c ~print:Debug.print
            ~data_model:c_data_model
            ~property:Athena.Pipeline.Memory_safety filename
      | PCNoOverflow ->
          check_c_input filename >>= fun () ->
          Solver.solve_c ~print:Debug.print
            ~data_model:c_data_model
            ~property:Athena.Pipeline.No_overflow filename
      | PCMemCleanup ->
          check_c_input filename >>= fun () ->
          Solver.solve_c ~print:Debug.print
            ~data_model:c_data_model
            ~property:Athena.Pipeline.Memory_cleanup filename
      | PCNoDataRace ->
          check_c_input filename >>= fun () ->
          Solver.solve_c ~print:Debug.print ~data_model:c_data_model
            ~property:Athena.Pipeline.No_data_race filename
      | PCTermMemSafe ->
          check_c_input filename >>= fun () ->
          Solver.solve_c ~print:Debug.print
            ~data_model:c_data_model
            ~property:Athena.Pipeline.Termination_memory_safe filename
      | PXMLType -> load_xmltype filename >>= Solver.solve_xmltype )
    with Common.Refusal.Refused msg -> `Refused msg
  with
  | `Done (Ok ()) -> ()
  | `Done (Error err) -> report_error (Error.to_string_hum err)
  | `Refused msg -> report_error msg

(* The process ends through [Common.ProcessExit.exit], never by falling off the
   end of the program: a parallel backend (MuVal's primal/dual modes, the only
   user of [Common.Util.Task]'s domain pool) returns its printed answer while
   domains it never joined may still be inside Z3, and the C [exit] that ends
   an OCaml program runs libz3's static destructors under them, which corrupted the heap after
   the answer and turned an answered run into a crash or a hang.
   [ProcessExit.exit] runs the OCaml [at_exit] handlers and flushes, then
   ends the process without the C library's exit handlers. *)
let () =
  (* before anything else: a run at fixed addresses (see [FixedLayout]) *)
  Common.FixedLayout.ensure ();
  (* the copy of this executable that Athena's rewriting step starts to run
     Frama-C, which reads its own command line: it never reaches CoAR's *)
  Athena.P2aEntry.run_child_if_asked ();
  Common.SampleProf.install ();
  Common.MemProfile.install ();
  Common.GcPace.install ();
  Command_unix.run ~version:Version.version @@ cmd main;
  Common.ProcessExit.exit 0
