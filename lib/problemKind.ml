open Core

(* The problem classes CoAR solves, as selected by [-p].  This module is the
   single source for the [-p] parser, the help string and the
   backend x problem compatibility check ([Solver.supports]): the four used
   to be written out separately in [main.ml] and [lib/solver.ml] and had
   drifted. *)
type t =
  | PSAT  (** Boolean SAT Solving *)
  | PDQSAT  (** Boolean QSAT/DQSAT Solving *)
  | PHOSAT  (** Boolean HOSAT Solving *)
  | PSMT  (** SMT Solving *)
  | PHOMC  (** Higher-Order Model Checking *)
  | PSyGuS  (** SyGyS Inv/CLIA *)
  | PPCSP
      (** pfwnCSP Satifiability Checking (CHC, QCHC, DQCHC, pCSP, pfwCSP,
          pfwnCSP) *)
  | PCHCMax  (** CHC Maximization *)
  | PPQE
      (** Polynomial Quantified Entailment Solving: find real values of the
          declared constants making every universally quantified polynomial
          entailment of the input valid, in the input language of the PolyQEnt
          tool (SMT-LIB with [declare-const], [assert] and [forall]) *)
  | PMuCLP  (** muCLP Validity Checking *)
  | PMuCLPInter  (** Interactive Conditional muCLP Validity Checking *)
  | PQFL  (** QFL Validity Checking *)
  | PPGCL  (** pGCL Verification *)
  | PSGCL  (** SGCL Verification *)
  | PCLTL  (** LTL Verification of C Programs *)
  | PCCTL  (** CTL Verification of C Programs *)
  | PCTerm
      (** Termination Verification of C Programs, by Athena's route through
          LLVM IR (a verification method of its own, not another reader of
          [PCLTL]'s input: see lib/Athena/config.ml) *)
  | PCSafe
      (** Safety (unreach-call) Verification of C Programs, by Athena's route
          through LLVM IR *)
  | PCMemSafe
      (** Memory-Safety Verification of C Programs (valid-deref, valid-free,
          valid-memtrack as the configuration says), by Athena's route *)
  | PCNoOverflow
      (** No-Overflow Verification of C Programs (no signed operation
          overflows), by Athena's route *)
  | PCNoDataRace
      (** No-Data-Race Verification of C Programs (no two threads can access
          one memory location at once, one of them writing and one of the
          accesses not atomic), by Athena's route *)
  | PCMemCleanup
      (** Memory-Cleanup Verification of C Programs (every allocated block is
          freed before the program ends), by Athena's route *)
  | PCTermMemSafe
      (** Termination Verification of C Programs without a reachable
          memory-safety violation (termCOMP's C_MemorySafety), by Athena's
          route *)
  | PLTSSafe
      (** Safety Verification of Labeled Transition Systems *)
  | PLTSNSafe
      (** Non-Safety Verification of Labeled Transition Systems *)
  | PLTSTerm
      (** Termination Verification of Labeled Transition Systems *)
  | PLTSNTerm
      (** Non-Termination Verification of Labeled Transition Systems *)
  | PLTSBuchi
      (** Universal Buechi Verification of Labeled Transition Systems: every run
          visits the [BUCHI] locations infinitely often *)
  | PLTSExBuchi
      (** Existential Buechi Verification of Labeled Transition Systems: some
          run visits the [BUCHI] locations infinitely often *)
  | PLTSMuCal
      (** Modal mu-Calculus Model Checking of Labeled Transition Systems *)
  | PLTSRel
      (** Relational Verification of Labeled Transition Systems *)
  | PLTSTermInter
      (** Interactive Conditional (Non-)Termination Analysis of Labeled
          Transition Systems *)
  | PPLTSTerm
      (** Termination Verification of Pushdown Labeled Transition Systems *)
  | PPLTSNTerm
      (** Non-Termination Verification of Pushdown Labeled Transition Systems *)
  | POCaml  (** Refinement Type Inference of OCaml Programs *)
  | PHFL
      (** HFL(Z) Validity Checking: an HES ([.in], [.hfl]) or its OCaml
          representation in RCaml's Boolean HFL mode ([.ml]) *)
  | PQHFL
      (** Quantitative HFL: bounds of lambda-HFL terms in RCaml's expectation
          modes ([.ml]; [.qhfl] is reserved for a text syntax) *)
  | PBTOR2  (** Safety Verification of Word-Level Hardware Models in BTOR2 *)
  | PLLVMSafe
      (** Safety (unreach-call) Verification of LLVM IR from C, translated
          directly to muCLP *)
  | PLLVMTerm
      (** Termination Verification of LLVM IR from C, translated directly to
          muCLP *)
  | PLLVMConc
      (** Per-thread Termination (without fairness) and Deadlock Verification
          of multi-threaded LLVM IR from C, translated directly to muCLP *)
  | PXMLType
      (** Translation of Regular Tree Expression Types into Tree Automata (a
          conversion with nothing to solve: only the printer accepts it) *)
[@@deriving show, eq]

(* Every problem with its display name (for the help string) and the names
   [-p] accepts for it, compared case-insensitively.  The whole family
   [chc], [qchc], [dqchc], [qechc], [dqechc], [qpcsp], [dqpcsp], [pcsp],
   [pfwcsp], [pfwncsp] is one problem class: a quantified or
   dependency-quantified system is a pfwCSP whose universal sorts and
   predicates the front end records, and the Horn restriction each name
   suggests is not checked at all.  The names exist so that an input can be
   run under the
   name of the class it belongs to; adding one changes nothing but the help
   string and [script/check_dispatch.sh]'s output. *)
let table : (t * string * string list) list =
  [
    (PSAT, "SAT", [ "sat" ]);
    (PDQSAT, "QSAT/DQSAT", [ "qsat"; "dqsat" ]);
    (PHOSAT, "HOSAT", [ "hosat" ]);
    (PSMT, "SMT", [ "smt" ]);
    (PHOMC, "HOMC", [ "homc" ]);
    (PSyGuS, "SyGuS", [ "sygus" ]);
    ( PPCSP,
      "CHC/QCHC/DQCHC/QECHC/DQECHC/pCSP/QpCSP/DQpCSP/pfwCSP/pfwnCSP",
      [
        "chc";
        "qchc";
        "dqchc";
        "qechc";
        "dqechc";
        "pcsp";
        "qpcsp";
        "dqpcsp";
        "q-pcsp";
        "dq-pcsp";
        "pfwcsp";
        "pfwncsp";
      ] );
    (PCHCMax, "CHCMax", [ "chcmax" ]);
    (PPQE, "PQE", [ "pqe" ]);
    (PMuCLP, "muCLP", [ "muclp" ]);
    (PMuCLPInter, "muCLPInter", [ "muclpinter"; "muclp-inter" ]);
    (PQFL, "QFL", [ "qfl" ]);
    (PPGCL, "pGCL", [ "pgcl" ]);
    (PSGCL, "SGCL", [ "sgcl" ]);
    (PCLTL, "CLTL", [ "cltl"; "c-ltl" ]);
    (PCCTL, "CCTL", [ "cctl"; "c-ctl" ]);
    (PCTerm, "Cterm", [ "cterm"; "c-term" ]);
    (PCSafe, "Csafe", [ "csafe"; "c-safe" ]);
    (PCMemSafe, "Cmemsafe", [ "cmemsafe"; "c-memsafe" ]);
    (PCTermMemSafe, "Ctermmemsafe", [ "ctermmemsafe"; "c-term-memsafe" ]);
    (PCNoOverflow, "Cnooverflow", [ "cnooverflow"; "c-no-overflow" ]);
    (PCMemCleanup, "Cmemcleanup", [ "cmemcleanup"; "c-memcleanup" ]);
    (PCNoDataRace, "Cnodatarace", [ "cnodatarace"; "c-no-data-race" ]);
    (PLTSSafe, "LTSsafe", [ "ltssafe"; "lts-safe" ]);
    (PLTSNSafe, "LTSnsafe", [ "ltsnsafe"; "lts-nsafe" ]);
    (PLTSTerm, "LTSterm", [ "ltsterm"; "lts-term" ]);
    (PLTSNTerm, "LTSnterm", [ "ltsnterm"; "lts-nterm" ]);
    (PLTSBuchi, "LTSbuchi", [ "ltsbuchi"; "lts-buchi" ]);
    (PLTSExBuchi, "LTSexbuchi", [ "ltsexbuchi"; "lts-exbuchi" ]);
    (PLTSMuCal, "LTSmucal", [ "ltsmucal"; "lts-mucal" ]);
    (PLTSRel, "LTSrel", [ "ltsrel"; "lts-rel" ]);
    (PLTSTermInter, "LTStermInter", [ "ltsterminter"; "lts-term-inter" ]);
    (PPLTSTerm, "PLTSterm", [ "pltsterm"; "plts-term" ]);
    (PPLTSNTerm, "PLTSnterm", [ "pltsnterm"; "plts-nterm" ]);
    (POCaml, "ML", [ "ml" ]);
    (PHFL, "HFL", [ "hfl" ]);
    (PQHFL, "QHFL", [ "qhfl" ]);
    (PBTOR2, "BTOR2", [ "btor2" ]);
    (PLLVMSafe, "LLVMsafe", [ "llvmsafe"; "llvm-safe" ]);
    (PLLVMTerm, "LLVMterm", [ "llvmterm"; "llvm-term" ]);
    (PLLVMConc, "LLVMconc", [ "llvmconc"; "llvm-conc" ]);
    (PXMLType, "XMLType", [ "xmltype" ]);
  ]

let all = List.map table ~f:(fun (p, _, _) -> p)

let of_string s =
  let s = String.lowercase s in
  List.find_map table ~f:(fun (p, _, names) ->
      if List.mem names s ~equal:String.equal then Some p else None)

(* the canonical (first) name of a problem, e.g. for messages and scripts *)
let name_of p =
  match List.find table ~f:(fun (p', _, _) -> equal p p') with
  | Some (_, _, n :: _) -> n
  | _ -> show p

(* Problem classes that are declared -- they have a [-p] name, a constructor
   and backends that would accept them -- but no implementation.  The
   check in [main.ml]'s [load_solver_config] refuses them before any file is
   read.  None at present. *)
let unimplemented (_ : t) : string option = None

(* [-p] names that are no longer accepted, each with what replaces it.  The
   bit-vector reading of a T2 file and of LLVM IR was once chosen by a second
   name per class ([ltstermbv] beside [ltsterm], [llvmtermbv] beside
   [llvmterm]); it is now a configuration value (the solver configuration's
   [t2_integers], the LLVM frontend configuration's [integers]), so those
   names are refused with a message naming the replacement rather than read
   as anything else. *)
let removed : (string * string) list =
  let bv_names =
    [
      ("ltssafebv", "ltssafe");
      ("lts-safe-bv", "ltssafe");
      ("ltsnsafebv", "ltsnsafe");
      ("lts-nsafe-bv", "ltsnsafe");
      ("ltstermbv", "ltsterm");
      ("lts-term-bv", "ltsterm");
      ("ltsntermbv", "ltsnterm");
      ("lts-nterm-bv", "ltsnterm");
      ("ltsbuchibv", "ltsbuchi");
      ("lts-buchi-bv", "ltsbuchi");
      ("ltsexbuchibv", "ltsexbuchi");
      ("lts-exbuchi-bv", "ltsexbuchi");
      ("ltsmucalbv", "ltsmucal");
      ("lts-mucal-bv", "ltsmucal");
      ("ltsrelbv", "ltsrel");
      ("lts-rel-bv", "ltsrel");
      ("ltsterminterbv", "ltsterminter");
      ("lts-term-inter-bv", "ltsterminter");
    ]
  in
  let llvm_bv_names =
    [
      ("llvmsafebv", "llvmsafe");
      ("llvm-safe-bv", "llvmsafe");
      ("llvmtermbv", "llvmterm");
      ("llvm-term-bv", "llvmterm");
      ("llvmconcbv", "llvmconc");
      ("llvm-conc-bv", "llvmconc");
    ]
  in
  List.map bv_names ~f:(fun (old_name, name) ->
      ( old_name,
        sprintf
          "-p %s was removed: the bit-vector reading of a T2 file is the \
           solver configuration's t2_integers; use -p %s with a \
           configuration that sets \"t2_integers\": [\"Bit_vector\", {}] (for \
           MuVal, -c ./config/solver/muval_bv.json)"
          old_name name ))
  @ List.map llvm_bv_names ~f:(fun (old_name, name) ->
        ( old_name,
          sprintf
            "-p %s was removed: the bit-vector reading of LLVM IR is the LLVM \
             frontend configuration's integers; use -p %s with a solver \
             configuration whose frontend.llvmfront names a file that sets \
             \"integers\": [\"Bit_vector\", {}] \
             (-c ./config/solver/muval_yesno_llvmfront_bv.json for the defaults \
             otherwise)"
            old_name name ))

(* the replacement of a removed [-p] name, compared case-insensitively *)
let removed_name s =
  List.Assoc.find removed ~equal:String.equal (String.lowercase s)

(* the help text's list of problems, derived from [table]; the declared but
   unimplemented ones are marked *)
let help_string () =
  "["
  ^ String.concat ~sep:"/"
      (List.map table ~f:(fun (p, d, _) ->
           if Option.is_some (unimplemented p) then d ^ "(unimplemented)" else d))
  ^ "]"
