(** The entry to the direct LLVM IR frontend (lib/LLVMFront) for [-p llvm*].
    A build of CoAR without the LLVM 19 OCaml bindings has the stub
    (llvmEntry.none.ml), which refuses every input with that reason. *)

type property =
  | Unreach_call
  | Termination
  | Thread_obligations
      (** a program that creates threads: global deadlock, and per thread
          whether it runs forever and whether it stops before its end *)

type refutation =
  | Sound  (** a NO of the problem is a NO of the program *)
  | Unsound of string
      (** the problem over-approximates the program (the havoc reading of
          floating point reached a value an integer or a Boolean depends
          on, at the place named), so only its YES is an answer and a NO is
          to be answered MAYBE *)

type var_priority = (Ast.Ident.pvar * int list) list
(** For each predicate of a problem, a tier per parameter (as many as the
    predicate has): a hint, lower first, for which variables a solver should
    look at first when it writes its first candidate solutions. Nothing in the
    problem depends on it; [] is no hint. Given only for a program that creates
    threads under unreach-call: tier 0 the shared variables and main's, 1 the
    position of another thread, 2 that thread's other locals. *)

type answer =
  | Problem of
      MuCLP.Problem.t * LLVMWitness.Cmap.t option * refutation * var_priority
      (** with the map from the loop heads to the C program when the
          configuration's [witness] is set, and the variable priority *)
  | Problems of {
      problems : (string * MuCLP.Problem.t) list;  (** named, answered in order *)
      derived : (string * string list) list;
          (** answers made from the named ones: valid when all are valid,
              invalid when one is invalid *)
      approximate : string option;
          (** why an invalid answer is not one of the program (the
              translation may have added interleavings, or the havoc reading
              of floating point over-approximates it): it is reported as
              unknown *)
    }
  | Unknown of string
      (** the input is outside what the translation supports: an ordinary
          answer, MAYBE, with the reason *)

val available : bool

val translate :
  ?witness:bool ->
  ?overrides:(string * Yojson.Safe.t) list ->
  property:property ->
  config:string option ->
  string ->
  answer Core.Or_error.t
(** [translate ~property ~config path] reads the [.ll] or [.bc] file
    [path], its integers as mathematical integers or as bit-vectors of their
    LLVM types' widths as the configuration's [integers] says; [config] is the frontend's JSON configuration file (the
    readings and encodings that are a choice, LLVMFront.Config), the defaults
    when [None].  [~witness:true] builds the map from the loop heads to the C
    program whatever the configuration says, for a caller that writes
    witnesses but takes its configuration from elsewhere.  [overrides]
    (default none): members of the configuration's JSON object, in its own
    spelling, that replace the file's members of the same name (or are the
    whole object when [config] is [None]), for a caller that chooses a
    reading the file does not state; the result is validated as a file is. *)
