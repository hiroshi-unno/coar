(* Athena's route from a C program to a problem MuVal solves:

     the program --Ptr2ArrFC--> C --clang 19--> LLVM IR
       --llvm2lts--> an LTS (T2), read by CoAR's LTS frontend
       --or the LLVM frontend--> muCLP

   with every intermediate file in one directory, under the names and with
   the options of the competition script that ran these steps as separate
   programs (script/svcomp/helpers/solver.sh, the llvm2lts and direct
   frontends with the new Ptr2Arr), so that both produce the same files.

   Termination of a memory-safe program ([Termination_memory_safe]) is two
   such routes run side by side, as termCOMP's C_MemorySafety wrapper
   (script/termcomp/solver_llvm2lts.sh) runs them: see [run_term_memsafe].

   Contract: a step that declines the program -- the rewriting finding a
   construct outside its fragment, clang failing, a translation that does
   not support what it reads -- makes the answer [Unknown] with the reason
   (answered MAYBE), as the script answers MAYBE; a step this build lacks is
   refused (an error) before anything runs. *)
open Core

(* the question a run answers: whether no call of reach_error is reachable,
   whether every execution ends, whether no memory-safety violation is
   reachable, whether no signed operation overflows, whether every allocated
   block is freed, whether no data race is reachable, or whether every
   execution of a program without a memory-safety violation ends *)
type property =
  | Unreach_call
  | Termination
  | Memory_safety
  | No_overflow
  | Memory_cleanup
  | No_data_race
  | Termination_memory_safe

(* the question one translated problem states *)
type question =
  | Q_unreach_call
  | Q_termination
  | Q_memory_safety
  | Q_no_overflow
  | Q_memory_cleanup
  | Q_no_data_race
type data_model = LP64 | ILP32
(* [Holds]: the property holds without a problem to solve *)
type 'p answer = Problem of 'p | Unknown of string | Holds

let string_of_data_model = function LP64 -> "LP64" | ILP32 -> "ILP32"

(* A path the configuration gives, for a step run in the intermediate files'
   directory: a relative one is read from this process's directory, as a
   path in the configuration always is.  A program's name without a slash
   is left to the PATH lookup. *)
let from_here ?(program = false) path =
  if Filename.is_relative path && ((not program) || String.mem path '/') then
    Sys_unix.getcwd () ^/ path
  else path

(* The intermediate files' directory, absolute: [work_dir] kept, or a fresh
   one removed when [f] returns. *)
let with_work_dir (cfg : Config.t) f =
  match cfg.work_dir with
  | Some dir ->
      Core_unix.mkdir_p dir;
      f (Filename_unix.realpath dir)
  | None ->
      let dir = Filename_unix.temp_dir "athena" "" in
      let rec remove path =
        match Sys_unix.is_directory path with
        | `Yes ->
            Array.iter (Sys_unix.readdir path) ~f:(fun name ->
                remove (path ^/ name));
            Core_unix.rmdir path
        | `No | `Unknown -> Sys_unix.remove path
      in
      Exn.protect
        ~f:(fun () -> f dir)
        ~finally:(fun () ->
          (* a directory left behind is litter, not a wrong answer *)
          try remove dir with exn when not (Common.Timer.is_async exn) -> ())

(* The input's name without its directory and without [.c] or [.i]: the
   stem of every intermediate file's name. *)
let base_name src =
  let base = Filename.basename src in
  let base = Option.value (String.chop_suffix base ~suffix:".c") ~default:base in
  Option.value (String.chop_suffix base ~suffix:".i") ~default:base

(* The C-to-C step.  [--scalar-cells]: a one-cell region allocated once and
   never moved from is held in a scalar, so that a bound read through such a
   pointer needs no invariant about an array.  [May_fail] allocations are
   [--allocation-may-fail]: each malloc, calloc and realloc may also return
   NULL.  [Modulo] makes the
   wrap-arounds explicit; [Auto] lets the rewriting choose the reading, and
   its value analysis, run at level [eva_precision] and with no time bound
   of its own, is given up after [eva_timeout_s] seconds: the program is then rewritten again without it,
   every reduction kept and the reading still chosen.  The question adds its
   own mode: a termination question [--assume-safety] when [assume_safety],
   a memory-safety one [--memory-safety] with every violation a call of
   reach_error, which the translations read as the error location (with a
   [memsafety_target] other than [Any_check], each violation a call of a
   marker of its own, as for memory cleanup), a
   no-overflow one [--check-overflow] (a signed operation that overflows at
   the data model's widths calls reach_error, the input's own renamed), a
   memory-cleanup one [--memory-cleanup] with each violation a call of a
   marker of its own ([select_marker]), a no-data-race one
   [--check-data-race] (each access of a shared location is checked against
   the other threads' pending accesses in an atomic region, a race calling
   reach_error, the input's own renamed). *)
let memtrack (cfg : Config.t) =
  match cfg.memtrack with
  | Not_checked -> [ "--memtrack-check=none" ]
  | Halting -> []
  | Nonterminating_too -> [ "--memtrack-nonterminating" ]

(* The options of a memory-safety question's valid-memtrack check: when, and
   how its set of lost blocks is guessed *)
let memtrack_safety (cfg : Config.t) =
  memtrack cfg
  @
  match (cfg.memtrack, cfg.memtrack_guess) with
  | Not_checked, _ | _, Whole_heap -> []
  | _, By_component -> [ "--memtrack-narrow" ]

(* The reading of signed overflow of a configuration [normalise]d *)
let signed_overflow (cfg : Config.t) =
  Option.value cfg.signed_overflow ~default:Config.Undefined

(* [cfg] with its integers and signed overflow as [Config.reading] states
   them: never [Wrap_unsigned] nor [Wrap_all], and [signed_overflow] [Some]
   except under [Unbounded]; refused as [Config.reading] refuses.  Every
   step below reads a normalised configuration. *)
let normalise (cfg : Config.t) =
  Or_error.map (Config.reading cfg) ~f:(fun (integers, signed_overflow) ->
      { cfg with integers; signed_overflow })

(* Whether the rewriting makes signed wrap-around explicit
   ([--wrap-integers=all], gcc's -fwrapv): under [Wraps] with [Modulo] or
   [Bit_vector] integers, except for a no-overflow question, whose answer
   is decided at the first overflow and which the rewriting's overflow check
   does not combine with it. *)
let wraps_signed_in_rewriting (cfg : Config.t) ~question =
  match (cfg.integers, signed_overflow cfg, question) with
  | _, _, Q_no_overflow -> false
  | (Modulo | Bit_vector), Wraps, _ -> true
  | _ -> false

(* Whether the rewriting makes an overflowing signed operation yield an
   arbitrary value of its type ([--wrap-integers=arbitrary]): under
   [Arbitrary_value] with [Modulo] integers, where it would otherwise make
   the unsigned wrap-around alone explicit, so that both translations read
   the choices it writes; not for a no-overflow question, whose check the
   choice would take the place of. *)
let chooses_in_rewriting (cfg : Config.t) ~question =
  match (cfg.integers, signed_overflow cfg, question) with
  | _, _, Q_no_overflow -> false
  | Modulo, Arbitrary_value, _ -> true
  | _ -> false

(* Whether llvm2lts reads a signed overflow as yielding an arbitrary value
   of its type (its [--signed-overflow=arbitrary]): under [Arbitrary_value],
   in every representation that reaches it ([Unbounded] has no signed
   overflow, [Wraps] none to choose at). *)
let llvm2lts_overflow_arbitrary (cfg : Config.t) =
  match signed_overflow cfg with Arbitrary_value -> true | Wraps | Undefined -> false

(* Whether llvm2lts's Int mode reads a signed overflow as stopping the
   execution (its [--signed-overflow=stops]): under [Undefined] with
   [Mathematical] integers, and with [Modulo] ones when the rewriting wraps
   only the unsigned operations, so that an nsw operation is still the C
   program's signed arithmetic.  The direct route reads these so too.  Not
   when the rewriting makes signed wrap-around explicit, whose reductions
   take the sums an nsw guard would cut off, nor with [Unbounded] or [Auto]
   integers. *)
let signed_overflow_stops_in_int (cfg : Config.t) ~question =
  match (cfg.integers, signed_overflow cfg) with
  | (Mathematical | Modulo), Undefined -> not (wraps_signed_in_rewriting cfg ~question)
  | _ -> false

let rewrite (cfg : Config.t) ~data_model ~question ~assume_safety ~dir ~src
    ~c_file ~record =
  let open Or_error.Monad_infix in
  let options =
    [ "--data-model=" ^ string_of_data_model data_model; "--scalar-cells" ]
    @ (match (cfg.regions, cfg.integers) with
      | ( Unbounded_regions,
          (Mathematical | Modulo | Auto | Unbounded | Wrapping | Wrap_unsigned | Wrap_all) )
        -> (
          [ "--unbounded-regions" ]
          @
          (* the memory-checking modes stop anyway; no-data-race is left
             as it was until it is measured *)
          match (cfg.allocation_counter, question) with
          | Stopping_but_termination, (Q_unreach_call | Q_no_overflow) ->
              [ "--allocation-counter-stops" ]
          | ( Stopping_but_termination,
              (Q_termination | Q_memory_safety | Q_memory_cleanup | Q_no_data_race) )
          | Cycling, _ ->
              [])
      | Unbounded_regions, Bit_vector | Bounded, _ -> [])
    @ (if wraps_signed_in_rewriting cfg ~question then [ "--wrap-integers=all" ]
       else if chooses_in_rewriting cfg ~question then [ "--wrap-integers=arbitrary" ]
       else
         match cfg.integers with
         | Modulo -> [ "--wrap-integers" ]
         | Auto ->
             [ "--integers=auto";
               "--integers-eva-precision=" ^ Int.to_string cfg.eva_precision ]
         | Mathematical | Bit_vector | Unbounded | Wrapping | Wrap_unsigned | Wrap_all -> [])
    @ (match cfg.preprocessor with
      | Clang -> [ "--clang=" ^ from_here ~program:true cfg.clang ]
      | Gcc -> [ "--gcc" ])
    @ (match cfg.allocation with
      | Never_fails -> []
      | May_fail -> [ "--allocation-may-fail" ])
    @ (match cfg.indirect_calls with
      | Compatible_types -> []
      | Excess_arguments_dropped -> [ "--drop-excess-arguments" ])
    @ (match (cfg.print_strings, question) with
      | Skip_outside_safety, (Q_termination | Q_unreach_call | Q_no_overflow) ->
          [ "--skip-printed-strings" ]
      | ( Skip_outside_safety,
          (Q_memory_safety | Q_memory_cleanup | Q_no_data_race) )
      | Read_strings, _ ->
          [])
    @
    match question with
    | Q_termination when assume_safety -> [ "--assume-safety" ]
    | Q_termination | Q_unreach_call -> []
    | Q_no_overflow ->
        "--check-overflow"
        ::
        (match cfg.overflow_lines with
        | [] -> []
        | lines ->
            [ "--check-overflow-lines="
              ^ String.concat ~sep:"," (List.map lines ~f:Int.to_string) ])
    | Q_memory_safety ->
        [
          "--memory-safety";
          (match cfg.memsafety_target with
          | Any_check -> "--violation-markers=reach-error"
          | Valid_deref | Valid_free | Valid_memtrack | Labelled ->
              "--violation-markers=split");
        ]
        @ memtrack_safety cfg
    | Q_memory_cleanup ->
        [ "--memory-cleanup"; "--violation-markers=split" ] @ memtrack cfg
    | Q_no_data_race -> [ "--check-data-race" ]
  in
  let env =
    match cfg.framac_share with
    | Some share ->
        [| "DUNE_DIR_LOCATIONS=frama-c:share:" ^ from_here share |]
    | None -> [||]
  in
  (* Frama-C refuses a variable length on an inner dimension: such an array
     is flattened first where that keeps the program's accesses (VlaFlatten),
     and the rewriting reads the flattened copy *)
  let src =
    let out = String.chop_suffix_if_exists c_file ~suffix:"_Ptr2ArrFC.c" ^ "_flat.c" in
    match
      VlaFlatten.run
        ~clang:(from_here ~program:true cfg.clang)
        ~args:
          ((match data_model with LP64 -> "-m64" | ILP32 -> "-m32") :: cfg.clang_flags)
        ~dir ~src ~out
    with
    | VlaFlatten.Flattened names ->
        prerr_endline
          ("note: the arrays " ^ String.concat ~sep:", " names
         ^ " have a variable-length inner dimension and are read as \
            one-dimensional arrays of their rows one after another; an \
            access past the end of a row but inside the array, undefined in \
            C, is read as an ordinary access");
        dir ^/ out
    | VlaFlatten.Unchanged -> src
    | VlaFlatten.Unreadable reason ->
        (* said, so that a refusal of a variable-length inner dimension by
           Frama-C later on is not the first and only trace *)
        prerr_endline
          ("note: arrays with a variable-length inner dimension were not \
            looked for, since clang could not read the program (" ^ reason
         ^ "); the program goes to the rewriting as it is");
        src
  in
  let p2a ?timeout options =
    P2aEntry.run ~env ?timeout ~cwd:dir
      (options @ [ "-o"; c_file; "--record=" ^ record; src ])
  in
  (match cfg.integers with
  | Auto -> (
      p2a ~timeout:(Float.of_int cfg.eva_timeout_s) options >>= function
      | P2aEntry.Timed_out -> p2a (options @ [ "--integers-eva=off" ])
      | outcome -> Ok outcome)
  | Mathematical | Modulo | Bit_vector | Unbounded | Wrapping | Wrap_unsigned | Wrap_all ->
      p2a options)
  >>| function
  | P2aEntry.Exited 0 -> None
  | P2aEntry.Exited 2 ->
      Some
        "the rewriting (Ptr2ArrFC) declined the program: it has a construct \
         outside the rewriting's fragment (listed above)"
  | P2aEntry.Exited status ->
      Some
        (sprintf
           "the rewriting (Ptr2ArrFC) could not read the program or failed \
            (status %d)"
           status)
  | P2aEntry.Timed_out -> Some "the rewriting (Ptr2ArrFC) timed out"

(* --check-data-race: the name of the function the rewriting's race checks
   call, from its record's [violations], or [None] when it placed no check
   (the rewriting makes the marker at its first check and records it then,
   so an entry is there exactly when some check is).  [Error] when the
   record cannot be read. *)
let record_race_marker record =
  match Yojson.Safe.from_file record with
  | json -> (
      match Yojson.Safe.Util.(json |> member "violations" |> to_list) with
      | entries ->
          Ok
            (List.find_map entries ~f:(fun e ->
                 match Yojson.Safe.Util.(member "property" e, member "name" e) with
                 | `String "no-data-race", `String name -> Some name
                 | _ -> None))
      | exception Yojson.Safe.Util.Type_error (m, _) -> Error m)
  | exception (Yojson.Json_error m | Sys_error m) -> Error m

(* [Auto]: the reading the rewriting chose, from its record *)
let record_reads_bv record =
  match Yojson.Safe.from_file record with
  | json -> (
      match Yojson.Safe.Util.(json |> member "integers" |> member "reading") with
      | `String "bv" -> true
      | _ | (exception Yojson.Safe.Util.Type_error _) -> false)
  | exception (Yojson.Json_error _ | Sys_error _) -> false

(* clang 19 with the flags both translations expect: no optimisation, the
   loops not assumed finite (unless [progress_rule] reads them), no floating-point contraction, debug
   information, and the errors a modern clang makes of old C's implicit
   declarations turned back into warnings.  For the direct route also
   clang's trapping check of a signed left shift, which is otherwise an
   [shl] with no flag the translation could read, unless signed arithmetic
   wraps, where such a shift is defined (gcc documents its signed [<<] as
   two's complement) and the caller passes [~shift_check:false]. *)
let compile ?(declarations = false) (cfg : Config.t) ~data_model ~shift_check ~dir ~c_file
    ~ll =
  let args =
    (if declarations then
       (* optimisation on for the front end, every LLVM pass off: clang then
          attaches to each declared-only function called a subprogram giving
          its C type (call-site information, emitted only when optimising),
          which it gives none at -O0; the file is read for that only *)
       [ "-S"; "-emit-llvm"; "-O1"; "-Xclang"; "-disable-llvm-passes" ]
     else [ "-S"; "-emit-llvm"; "-O0"; "-Xclang"; "-disable-O0-optnone" ])
    (* without the flag clang marks every loop C11 6.8.5p6 lets it assume to
       end ([llvm.loop.mustprogress]), which the LLVM frontend then reads *)
    @ (match cfg.progress_rule with
      | Off -> [ "-fno-finite-loops" ]
      | Silent_divergence_is_ub -> [])
    @ [ "-ffp-contract=off" ]
    @ (if shift_check then
         [ "-fsanitize=shift-base"; "-fsanitize-trap=shift-base" ]
       else [])
    @ [ "-Wno-error=int-conversion";
        "-Wno-error=implicit-function-declaration"; "-Wno-error=implicit-int";
        "-Wno-error=incompatible-function-pointer-types" ]
    @ cfg.clang_flags
    @ [ "-g";
        (match data_model with LP64 -> "-m64" | ILP32 -> "-m32");
        c_file; "-o"; ll ]
  in
  match Process.run ~cwd:dir (from_here ~program:true cfg.clang) args with
  | Ok () -> None
  | Error status ->
      Some
        (sprintf "clang (%s) failed on the rewritten program (%s)" cfg.clang
           status)

(* A step this build lacks, refused by the step's stub, which says what is
   missing and how to obtain it. *)
let missing_steps (cfg : Config.t) ~direct_available =
  let open Or_error in
  (if P2aEntry.available then return ()
   else P2aEntry.run ~cwd:"." [] >>= fun _ -> return ())
  >>= fun () ->
  match cfg.route with
  | Llvm2lts when not Llvm2ltsEntry.available ->
      Llvm2ltsEntry.translate ~data_model:LP64 ~mode:Int ~property:Termination
        ""
      >>= fun _ -> return ()
  | Direct when not direct_available ->
      error_string
        "Athena's direct route (route Direct) needs the LLVM frontend, which \
         was not built into this CoAR: LLVM 19's OCaml bindings were absent \
         when it was built"
  | Llvm2lts | Direct -> return ()

(* What the steps before the solver made of the program: a reason it was
   declined, or the problem's file, an LTS in the T2 format or LLVM IR, and
   whether it is read in BV mode. *)
type prepared =
  | Declined of string
  | Holds_unchecked  (** no check of the property was placed: it holds *)
  | Lts_file of { file : string; bv_mode : bool; inexact : string option }
      (** [inexact]: why a NO of the LTS is not one of the program, when the
          translation over-approximates it *)
  | Ir_file of {
      file : string;
      bv_mode : bool;
      config : string;
      overrides : (string * Yojson.Safe.t) list;
          (** members of the LLVM frontend's configuration that replace the
              file's: the reading of signed overflow and of UB the Athena
              configuration states where it is not the file's default *)
    }

(* [overrides] with the LLVM frontend's integer reading added where the
   program is read in BV mode: the frontend's configuration states that
   reading (its [integers] member), so a BV run is the file's configuration
   with ["integers": ["Bit_vector", {}]] replacing whatever the file says, and an
   Int run leaves the file's own reading (the frontend's default,
   [Mathematical], in every file this module chooses). *)
let llvmfront_overrides ~bv_mode overrides =
  if bv_mode then
    List.filter overrides ~f:(fun (k, _) -> not (String.equal k "integers"))
    @ [ ("integers", `List [ `String "Bit_vector"; `Assoc [] ]) ]
  else overrides

(* The split markers of the memory-safety checks, as the rewriting names
   them: [__p2a_violation_<check>] *)
let memory_safety_markers =
  [ "valid_deref"; "valid_free"; "valid_memtrack"; "uninit_read" ]

(* The IR [ir] with each split marker [m] of [renames] renamed to the error
   event [renames] pairs it with: reach_error, or a labelled error event
   [__coar_error_event_<label>].  The
   translations have one error event, a call of reach_error (or
   __VERIFIER_error); with split markers the rewriting writes each violation
   as a call of a function of its own, __p2a_violation_<property>, defined
   as _Exit, and leaves the input's reach_error an ordinary function.  So the
   input's reach_error and __VERIFIER_error are renamed to
   __p2a_input_reach_error and __p2a_input___VERIFIER_error, which the
   translations read as the end of an execution (they are not the property
   at hand), and each marker of [renames] to its error event; a marker not
   in [renames] keeps its _Exit body, so that a violation of another
   property ends the execution rather than counting as this one: for the
   memory-cleanup marker, a deref or free violation (undefined behaviour,
   after which nothing is required) is not a leak; for one memory-safety
   check's marker, the other two checks' violations end the execution, so a
   reachable marker is an execution's first violation.  A defined
   reach_error is still the error event, its body not followed.  An LLVM
   global name is matched whole: the character after it is not one an
   unquoted name may hold.  [`Absent]: no marker of [renames], so no check
   was placed and the property holds; [`Conflict]: the input already names
   a target. *)
let ir_name_char c = Char.is_alphanum c || String.mem "-$._" c

(* Whether the LLVM IR [text] mentions the global [name], matched whole. *)
let ir_mentions text name =
  let pat = "@" ^ name and n = String.length text in
  List.exists (String.substr_index_all text ~may_overlap:false ~pattern:pat)
    ~f:(fun i ->
      let j = i + String.length pat in
      j >= n || not (ir_name_char text.[j]))

let select_markers ~renames ir =
  let name_char = ir_name_char and occurs = ir_mentions in
  let rename text ~from ~into =
    let pat = "@" ^ from and n = String.length text in
    let buf = Buffer.create (n + 64) in
    let rec go pos =
      match String.substr_index text ~pos ~pattern:pat with
      | None -> Buffer.add_substring buf text ~pos ~len:(n - pos)
      | Some i ->
          let j = i + String.length pat in
          Buffer.add_substring buf text ~pos ~len:(i - pos);
          if j >= n || not (name_char text.[j]) then Buffer.add_string buf ("@" ^ into)
          else Buffer.add_string buf pat;
          go j
    in
    go 0;
    Buffer.contents buf
  in
  if
    occurs ir "__p2a_input_reach_error"
    || occurs ir "__p2a_input___VERIFIER_error"
    || List.exists renames ~f:(fun (_, into) ->
        (not (String.equal into "reach_error")) && occurs ir into)
  then `Conflict
  else if not (List.exists renames ~f:(fun (m, _) -> occurs ir m)) then `Absent
  else
    `Selected
      (List.fold renames
         ~init:
           (ir
           |> rename ~from:"reach_error" ~into:"__p2a_input_reach_error"
           |> rename ~from:"__VERIFIER_error" ~into:"__p2a_input___VERIFIER_error")
         ~f:(fun text (from, into) -> rename text ~from ~into))

(* [termination_inlined_passes config]: the [passes] member of the LLVM
   frontend's configuration file [config] with the program's loop-free
   functions called inside a loop inlined ([inline], [inline_keep_all_loops],
   [inline_keep_outside_loops], Ptr2Arr's [p2a_check] kept as a call as on
   the termination reading of [./config/llvmfront/termcomp.json]), the
   file's other passes kept; [None] when the file inlines already ([inline]
   true: [termcomp.json], the [Unbounded] reading's file, whose own choice
   of what stays a call was measured on termCOMP and stands) or cannot be
   read as a JSON object (the run reading it then reports the error).  The
   direct route asks this for a termination question when the Athena
   configuration names no frontend file.  A loop-free function called
   inside a loop and kept as a call puts a call
   summary -- its termination predicate and a universally quantified
   post-state -- between the loop's iterations, and a non-termination
   running through the call needs a recurrent set across that summary, which
   the solver did not find (a loop reading characters with a defined [fgetc]
   and never seeing their end: NO in seconds inlined, no answer in 600 s
   kept).  A function with a loop stays a call wherever it is called: inlined
   into a loop it made nested loops over the caller's state, where its
   summary had answered (a defined [read] called until it returns 0: NO in
   1.4 s kept, no answer in 300 s inlined).  A function called outside
   every loop stays a call too: inlined, its arithmetic joined the entry of
   the loop it bounds (a remainder of a nondeterministic value, then its
   absolute value: YES in a second kept, no answer in 300 s inlined). *)
let termination_inlined_passes config =
  match Yojson.Safe.from_file config with
  | `Assoc members ->
      let passes =
        match List.Assoc.find members ~equal:String.equal "passes" with
        | Some (`Assoc p) -> p
        | _ -> []
      in
      let set key value p = List.Assoc.add p ~equal:String.equal key value in
      (match List.Assoc.find passes ~equal:String.equal "inline" with
      | Some (`Bool true) -> None
      | _ ->
          Some
            ( "passes",
              `Assoc
                (passes
                |> set "inline" (`Bool true)
                |> set "inline_keep_all_loops" (`Bool true)
                |> set "inline_keep_outside_loops" (`Bool true)
                |> set "inline_keep" (`List [ `String "p2a_check" ])) ))
  | _ | (exception (Yojson.Json_error _ | Sys_error _)) -> None

(* The steps before the solver for [question], in [dir], their files named
   after [stem]. *)
let prepare (cfg : Config.t) ~data_model ~question ~assume_safety ~dir ~stem
    ~src =
  let open Or_error.Monad_infix in
  (* relative to [dir], where the steps run, as the script names them *)
  let c_file = stem ^ "_Ptr2ArrFC.c" and record = stem ^ "_Ptr2ArrFC.p2a.json" in
  rewrite cfg ~data_model ~question ~assume_safety ~dir ~src ~c_file ~record
  >>= function
  | Some reason -> Ok (Declined reason)
  | None -> (
      let reads_bv =
        match cfg.integers with
        | Bit_vector -> true
        | Auto -> record_reads_bv (dir ^/ record)
        | Mathematical | Modulo | Unbounded | Wrapping | Wrap_unsigned | Wrap_all -> false
      in
      (* the compiled IR as the translations are to read it *)
      let one check = Some [ ("__p2a_violation_" ^ check, "reach_error") ] in
      let renames =
        match (question, cfg.memsafety_target) with
        | Q_memory_cleanup, _ -> one "valid_memcleanup"
        | Q_memory_safety, Valid_deref -> one "valid_deref"
        | Q_memory_safety, Valid_free -> one "valid_free"
        | Q_memory_safety, Valid_memtrack -> one "valid_memtrack"
        | Q_memory_safety, Labelled ->
            (* an exhausted region is reported as a violation, as the
               reach-error markers report it, under a label of its own *)
            let into check =
              match cfg.route with
              | Direct -> "__coar_error_event_" ^ check
              | Llvm2lts -> "reach_error"
            in
            Some
              (List.map ("region_exhausted" :: memory_safety_markers) ~f:(fun check ->
                   ( (if String.equal check "region_exhausted" then "__p2a_region_exhausted"
                      else "__p2a_violation_" ^ check),
                     into check )))
        | Q_memory_safety, Any_check
        | (Q_unreach_call | Q_termination | Q_no_overflow | Q_no_data_race), _
          ->
            None
      in
      let select ll k =
        match renames with
        | Some renames -> (
            match select_markers ~renames (In_channel.read_all (dir ^/ ll)) with
            | `Absent -> Ok Holds_unchecked
            | `Conflict ->
                Ok
                  (Declined
                     "the error event cannot be chosen: the input already \
                      names __p2a_input_reach_error or \
                      __p2a_input___VERIFIER_error")
            | `Selected text ->
                let sel = Filename.chop_suffix ll ".ll" ^ "_sel.ll" in
                Out_channel.write_all (dir ^/ sel) ~data:text;
                k sel)
        | None -> (
            match question with
            | Q_no_data_race -> (
                (* --check-data-race renames the input's own error events
                   and calls its marker for races alone.  The record, not
                   the compiled program, says whether a check was placed: a
                   test on the program's names alone would answer TRUE if
                   the marker reached it under another name, with every
                   check silently gone.  With no check (no shared location,
                   or every one excluded as not racing) no race is
                   reachable and the threads need not be translated; with
                   checks, the program must call them by a name the
                   translations read as the error event *)
                match record_race_marker (dir ^/ record) with
                | Error m -> Ok (Declined ("the rewriting's record cannot be read: " ^ m))
                | Ok None -> Ok Holds_unchecked
                | Ok (Some marker) ->
                    let text = In_channel.read_all (dir ^/ ll) in
                    if
                      (String.equal marker "reach_error" || String.equal marker "__VERIFIER_error")
                      && ir_mentions text marker
                    then k ll
                    else
                      Ok
                        (Declined
                           (sprintf
                              "the rewriting placed race checks calling %s, which the \
                               compiled program does not call as its error event"
                              marker)))
            | _ -> k ll)
      in
      match cfg.route with
      | Llvm2lts -> (
          let ll = stem ^ "_llvm2lts.ll" in
          (* clang's check of a signed left shift only where its failure
             yields an arbitrary value (llvm2lts rewrites the check into that
             choice); otherwise such a shift is read as the IR's shl *)
          let shift_check = llvm2lts_overflow_arbitrary cfg in
          match compile cfg ~data_model ~shift_check ~dir ~c_file ~ll with
          | Some reason -> Ok (Declined reason)
          | None ->
              select ll @@ fun ll ->
              (* [Auto] in Int mode reads the reductions the rewriting placed
                 with bitwise operations in infinite two's complement, which
                 do not wrap; [Unbounded] reads them so too, every
                 nondeterministic value unbounded *)
              let mode : Llvm2ltsEntry.mode =
                match cfg.integers with
                | Mathematical | Modulo when llvm2lts_overflow_arbitrary cfg ->
                    (* clang's shift check tests the shifted value with a
                       right shift by a constant, a bitwise operation the
                       plain Int mode refuses; on values in their types'
                       ranges Int_bitwise reads it as C does and reads the
                       rest as Int *)
                    Int_bitwise
                | Mathematical | Modulo -> Int
                | Bit_vector -> Bv
                | Auto -> if reads_bv then Bv else Int_bitwise
                | Unbounded -> Int_bitwise
                | Wrapping | Wrap_unsigned | Wrap_all -> (
                    match signed_overflow cfg with
                    | Wraps -> Int_wrap_all
                    | Undefined | Arbitrary_value -> Int_wrap_unsigned)
              in
              if
                match cfg.external_calls with
                | External_havoc -> true
                | External_refused | External_no_effect -> false
              then
                Ok
                  (Declined
                     "external_calls External_havoc is read on the direct \
                      route only")
              else
              Llvm2ltsEntry.translate
                ~unbounded_nondet:
                  (match cfg.integers with Unbounded -> true | _ -> false)
                ~nondet_any:
                  (match cfg.nondet_range with
                  | Unconstrained -> true
                  | Type_range -> false)
                ~assume_exits:
                  (match cfg.assume with Assume_exits -> true | Assume_loops -> false)
                ~external_may_not_return:
                  (match cfg.external_return with
                  | May_not_return -> true
                  | Returns -> false)
                ~signed_overflow_stops:(signed_overflow_stops_in_int cfg ~question)
                ~signed_overflow_arbitrary:(llvm2lts_overflow_arbitrary cfg)
                ~hoist:(match cfg.hoist with Hoisted -> true | Not_hoisted -> false)
                ~accumulator_recursion:
                  (match cfg.tail_recursion with
                  | Accumulated -> true
                  | Returned_as_is -> false)
                ~simplifycfg:
                  (match cfg.control_flow with
                  | Simplified -> true
                  | As_compiled -> false)
                ~external_no_effect:
                  (match cfg.external_calls with
                  | External_no_effect | External_havoc -> true
                  | External_refused -> false)
                ~floats_havoc:
                  (match cfg.floats with Floats_havoc -> true | Floats_refused -> false)
                ~wrap_cases:(match cfg.wrap_form with Wrap_cases -> true | Wrap_modulo -> false)
                ~data_model:
                  (match data_model with LP64 -> LP64 | ILP32 -> ILP32)
                ~mode
                ~property:
                  (match question with
                  | Q_unreach_call | Q_memory_safety | Q_no_overflow
                  | Q_memory_cleanup | Q_no_data_race ->
                      Unreach_call
                  | Q_termination -> Termination)
                (dir ^/ ll)
              >>| function
              | Failed reason -> Declined reason
              | T2 { text; floats_held; externals_widened; assumptions } ->
                  let t2 = dir ^/ stem ^ ".t2" in
                  Out_channel.write_all t2 ~data:text;
                  (* printed before solving, so each must hold whatever
                     the answer *)
                  List.iter assumptions ~f:(fun a -> prerr_endline ("assumption: " ^ a));
                  Lts_file
                    {
                      file = t2;
                      bv_mode = reads_bv;
                      inexact =
                        (if floats_held then Some "float values read as arbitrary (floats Floats_havoc)"
                         else if externals_widened then
                           Some
                             "an external function's result read in both ranges of its width (its C \
                              signedness is not known)"
                         else None);
                    })
      | Direct -> (
          let ll = stem ^ "_direct.ll" in
          let shift_check =
            match signed_overflow cfg with Wraps -> false | Undefined | Arbitrary_value -> true
          in
          match compile cfg ~data_model ~shift_check ~dir ~c_file ~ll with
          | Some reason -> Ok (Declined reason)
          | None ->
              (* the C types of declared-only functions' results, from a
                 second compile of the same program: under termCOMP's reading
                 with [Type_range] a result is then read in its type's range,
                 not in the union of both ranges of its width.  A failure of
                 that compile leaves the union, an over-approximation.  Made
                 where termCOMP's reading can apply: [Unbounded], or a
                 frontend file of the configuration's own (which may state
                 it) *)
              let declarations_ir =
                match (cfg.integers, cfg.llvmfront, cfg.nondet_range) with
                | Unbounded, _, Type_range | _, Some _, Type_range -> (
                    let decl_ll = stem ^ "_decls.ll" in
                    match
                      compile ~declarations:true cfg ~data_model ~shift_check ~dir ~c_file
                        ~ll:decl_ll
                    with
                    | None -> [ ("declarations_ir", `String (dir ^/ decl_ll)) ]
                    | Some _ -> [])
                | _ -> []
              in
              select ll @@ fun ll ->
              let config =
                match (cfg.llvmfront, cfg.integers) with
                | Some file, _ -> file
                | None, Modulo -> "./config/llvmfront/modulo.json"
                | None, Unbounded -> "./config/llvmfront/termcomp.json"
                | None, (Wrapping | Wrap_unsigned | Wrap_all) -> (
                    match signed_overflow cfg with
                    | Wraps -> "./config/llvmfront/wrap_all.json"
                    | Undefined | Arbitrary_value -> "./config/llvmfront/wrap_unsigned.json")
                | None, (Mathematical | Bit_vector | Auto) ->
                    "./config/llvmfront/llvmfront.json"
              in
              (* the file's own setting stands where the Athena
                 configuration states the file's default *)
              let overrides =
                (match (cfg.integers, cfg.signed_overflow) with
                | Unbounded, _ | _, (None | Some (Wraps | Undefined)) -> []
                | _, Some Arbitrary_value ->
                    [ ("signed_overflow", `List [ `String "Arbitrary_value" ]) ])
                @ (match cfg.undefined_behaviour with
                  | Path_stops -> []
                  | Is_violation -> [ ("ub_reading", `List [ `String "Literal_c" ]) ]
                  | Three_valued ->
                      (* each of [run_three_valued]'s two runs states its own
                         reading *)
                      [])
                @ (match cfg.progress_rule with
                  | Off -> []
                  | Silent_divergence_is_ub -> [ ("progress_rule", `Bool true) ])
                @ (match cfg.direct_wrap_reduction with
                  | Remainder -> []
                  | One_period ->
                      [ ("wrap_reduction", `List [ `String "One_period_all" ]) ]
                  | Unguarded_only -> (
                      (* only in the wrapping reading with [Undefined]:
                         there a result an [nsw] or [nuw] guard covers lies
                         in its range on every execution that continues,
                         so holding it as the mathematical reading does is
                         C's value.  Under any other reading the file's own
                         form stands, so this default changes no other
                         reading's problem (the frontend would read it as
                         [One_period] there) *)
                      match (cfg.integers, signed_overflow cfg) with
                      | (Wrapping | Wrap_unsigned), Undefined ->
                          [ ("wrap_reduction", `List [ `String "Unguarded_only" ]) ]
                      | _ -> []))
                (* how a declared-only function is read, the range of a
                   nondeterministic value and the reading of a declared-only
                   assume are this configuration's on both routes, whatever
                   the frontend file says, so that the two routes read one
                   program alike *)
                @ [ ( "external_calls",
                      `List
                        [ `String
                            (match cfg.external_calls with
                            | External_refused -> "External_refused"
                            | External_no_effect -> "External_no_effect"
                            | External_havoc -> "External_havoc") ] );
                    ( "external_return",
                      `List
                        [ `String
                            (match cfg.external_return with
                            | Returns -> "Returns"
                            | May_not_return -> "May_not_return") ] );
                    ( "nondet_range",
                      `List
                        [ `String
                            (match cfg.nondet_range with
                            | Type_range -> "Type_range"
                            | Unconstrained -> "Unconstrained") ] );
                    ( "assume_reading",
                      `List
                        [ `String
                            (match cfg.assume with
                            | Assume_loops -> "Assume_loops"
                            | Assume_exits -> "Assume_exits") ] ) ]
                @ declarations_ir
                @
                (* [floats] is the frontend's [float_reading] here: [Floats_havoc]
                   is its [Havoc], the same over-approximation (a YES holds for
                   the program, a NO where a float was read is answered MAYBE),
                   and [Floats_refused] leaves the file's own reading *)
                (match cfg.floats with
                | Floats_refused -> []
                | Floats_havoc -> [ ("float_reading", `List [ `String "Havoc" ]) ])
                @
                match (cfg.llvmfront, question) with
                | None, Q_termination ->
                    Option.to_list (termination_inlined_passes config)
                | _ -> []
              in
              Ok (Ir_file { file = dir ^/ ll; bv_mode = reads_bv; config; overrides })))

let question_of = function
  | Unreach_call -> Q_unreach_call
  | Termination -> Q_termination
  | Memory_safety -> Q_memory_safety
  | No_overflow -> Q_no_overflow
  | Memory_cleanup -> Q_memory_cleanup
  | No_data_race -> Q_no_data_race
  | Termination_memory_safe ->
      invalid_arg "Pipeline: Termination_memory_safe is two questions"

(* Whether a translation's refusal is one of a bit operation only
   bit-vectors translate, in an Int reading: llvm2lts's reason, or the direct
   translation's, which names Int mode too *)
let int_refusal reason =
  List.exists
    [ "a bitwise operation between two variables in Int mode";
      "a shift by a variable amount in Int mode" ]
    ~f:(fun substring -> String.is_substring reason ~substring)

(* One question answered in this process: [lts] and [direct] read the
   problem's file and return how to solve it ([direct] given the LLVM
   frontend's configuration file and the members that replace the file's).
   The configuration is [normalise]d first, so a combination
   [Config.reading] refuses is an error before any step runs.  With [Bit_vector_fallback],
   a question an Int reading's translation refuses for a bit operation is
   prepared again with [Bit_vector] integers (the direct route's
   configuration then every field's default), its files named [<stem>_bv]. *)
let run (cfg : Config.t) ~data_model ~property ~direct_available ~direct ~lts
    src =
  let open Or_error.Monad_infix in
  normalise cfg >>= fun cfg ->
  missing_steps cfg ~direct_available >>= fun () ->
  with_work_dir cfg @@ fun dir ->
  let base = base_name src in
  let src = Filename_unix.realpath src in
  let question = question_of property in
  let assume_safety =
    match cfg.memory with Assumed_safe -> true | Unchecked -> false
  in
  let can_fall_back (cfg : Config.t) =
    match (cfg.bv_fallback, cfg.integers) with
    | ( Bit_vector_fallback,
        (Mathematical | Modulo | Unbounded | Wrapping | Wrap_unsigned | Wrap_all) ) ->
        true
    | No_fallback, _ | _, (Bit_vector | Auto) -> false
  in
  (* the reading of signed overflow is kept; unbounded integers become
     bit-vectors whose overflow is undefined *)
  let as_bv (cfg : Config.t) =
    {
      cfg with
      integers = Bit_vector;
      llvmfront = None;
      signed_overflow = Some (signed_overflow cfg);
    }
  in
  let rec attempt (cfg : Config.t) ~stem =
    prepare cfg ~data_model ~question ~assume_safety ~dir ~stem ~src
    >>= function
    | Declined reason when can_fall_back cfg && int_refusal reason ->
        attempt (as_bv cfg) ~stem:(stem ^ "_bv")
    | Declined reason -> Ok (Unknown reason)
    | Holds_unchecked -> Ok Holds
    | Lts_file { file; bv_mode; inexact } -> lts ~bv_mode ?inexact file
    | Ir_file { file; bv_mode; config; overrides } -> (
        direct ~bv_mode ~config ~overrides file >>= function
        (* [Auto] in Int mode: a form Int mode cannot write that the
           rewriting's scan missed is translated again in BV mode, where the
           reductions are the identity *)
        | Unknown reason
          when (match cfg.integers with Auto -> true | _ -> false)
               && (not bv_mode)
               && String.is_substring reason ~substring:"in Int mode" ->
            direct ~bv_mode:true ~config ~overrides file
        | Unknown reason
          when can_fall_back cfg
               && String.is_substring reason ~substring:"in Int mode" ->
            attempt (as_bv cfg) ~stem:(stem ^ "_bv")
        | answer -> Ok answer)
  in
  attempt cfg ~stem:base

(* when this process started, near enough: the module is initialised before
   [main] reads its command line *)
let started = Core_unix.gettimeofday ()

(* The last line of [file] with any carriage return removed, empty when
   there is none *)
let last_line file =
  match In_channel.read_lines file with
  | lines -> (
      match List.last lines with
      | Some line -> String.strip ~drop:(Char.equal '\r') line
      | None -> "")
  | exception Sys_error _ -> ""

(* [config_with_overrides ~file config overrides]: the LLVMFront
   configuration file a separate run of this executable reads for the IR
   [file], where [prepare] asked for [config] with the members [overrides]:
   [config] itself when there are none, else a copy written beside [file]
   with each member of [overrides] replacing the member of that name or
   added.  A run in this process passes [overrides] to the loader instead;
   a spawned run reads only the file its solver configuration names
   ([solver_config_with_llvmfront]), so without the copy it would read the
   file's own setting where the Athena configuration states
   another.  A file that is not a JSON object is passed unchanged, and the
   run reading it reports the error. *)
let config_with_overrides ~file config overrides =
  match overrides with
  | [] -> config
  | _ -> (
      match Yojson.Safe.from_file config with
      | `Assoc members ->
          let kept =
            List.filter members ~f:(fun (k, _) ->
                not (List.Assoc.mem overrides ~equal:String.equal k))
          in
          let copy = file ^ ".llvmfront.json" in
          Yojson.Safe.to_file copy (`Assoc (kept @ overrides));
          copy
      | _ | (exception (Yojson.Json_error _ | Sys_error _)) -> config)

(* [solver_config_with_llvmfront ~file solver_config llvmfront]: the solver
   configuration a separate run of this executable is given for the IR
   [file], a copy of the configuration file [solver_config] written beside
   [file] whose [frontend] member names [llvmfront] as the LLVM frontend's
   configuration (the other members of [frontend] kept).  A portfolio's copy
   names it in every stage, each of which must be written inline, as a
   configuration this process wrote out is.  An error when the file is not a
   backend configuration with members, or a stage is named by its file. *)
let solver_config_with_llvmfront ~file solver_config llvmfront =
  let rec with_llvmfront = function
    | `List [ `String "Portfolio"; `Assoc members ] ->
        let stage = function
          | `Assoc fields -> (
              match List.Assoc.find fields ~equal:String.equal "solver" with
              | Some (`List [ `String "Instance"; cfg ]) ->
                  with_llvmfront cfg |> Result.map ~f:(fun cfg ->
                      `Assoc
                        (List.Assoc.add fields ~equal:String.equal "solver"
                           (`List [ `String "Instance"; cfg ])))
              | _ ->
                  Error
                    "a portfolio stage whose configuration is not written                      inline")
          | _ -> Error "a portfolio stage that is not an object"
        in
        (match List.Assoc.find members ~equal:String.equal "stages" with
        | Some (`List stages) ->
            Result.all (List.map stages ~f:stage) |> Result.map ~f:(fun stages ->
                `List
                  [ `String "Portfolio";
                    `Assoc
                      (List.Assoc.add members ~equal:String.equal "stages"
                         (`List stages)) ])
        | _ -> Error "a portfolio without stages")
    | `List [ (`String _ as backend); `Assoc members ] ->
        let frontend =
          match List.Assoc.find members ~equal:String.equal "frontend" with
          | Some (`Assoc fields) -> fields
          | _ -> []
        in
        let frontend =
          List.Assoc.add frontend ~equal:String.equal "llvmfront"
            (`String llvmfront)
        in
        Ok
          (`List
            [ backend;
              `Assoc
                (List.Assoc.add members ~equal:String.equal "frontend"
                   (`Assoc frontend)) ])
    | _ -> Error "not a backend configuration with members"
  in
  match Yojson.Safe.from_file solver_config with
  | json -> (
      match with_llvmfront json with
      | Ok json ->
          let copy = file ^ ".solver.json" in
          Yojson.Safe.to_file copy json;
          Ok copy
      | Error what ->
          Or_error.error_string
            (sprintf "Athena: the solver configuration %s: %s" solver_config
               what))
  | exception (Yojson.Json_error msg | Sys_error msg) ->
      Or_error.error_string
        (sprintf "Athena: the solver configuration %s: %s" solver_config msg)

(* [solver_config_reading_bv ~file solver_config]: the solver configuration
   [solver_config] made to read a T2 file's integers as bit-vectors, a copy
   beside [file] whose backend object states ["t2_integers": ["Bit_vector", {}]].
   Requires [solver_config] to be a file this module's callers wrote from a
   loaded configuration, [[NAME, {...}]], whose backend is one that takes a
   transition system (each of them carries the field); anything else is
   refused, since a run that silently read the integers would answer another
   question. *)
let solver_config_reading_bv ~file solver_config =
  match Yojson.Safe.from_file solver_config with
  | `List [ (`String _ as name); `Assoc members ] ->
      let copy = file ^ ".solver_bv.json" in
      Yojson.Safe.to_file copy
        (`List
           [
             name;
             `Assoc
               (List.filter members ~f:(fun (k, _) ->
                    not (String.equal k "t2_integers"))
               @ [ ("t2_integers", `List [ `String "Bit_vector"; `Assoc [] ]) ]);
           ]);
      Ok copy
  | _ | (exception (Yojson.Json_error _ | Sys_error _)) ->
      Or_error.error_string
        ("Athena: the bit-vector reading of a T2 file is stated in the solver \
          configuration (t2_integers), and this one is not a backend's \
          [NAME, {...}] object: " ^ solver_config)

(* One side of [run_term_memsafe], prepared in [dir]: the termination
   question with every memory violation ending the execution, or the
   memory-safety question ([--assume-safety] acts on the former only).  The
   memory-safety side asks about every check, whatever [memsafety_target]
   says: any violation decides the combined answer. *)
let memsafe_side (cfg : Config.t) ~data_model ~dir ~base ~src ~term =
  let cfg = { cfg with memsafety_target = Any_check } in
  if term then
    prepare cfg ~data_model ~question:Q_termination ~assume_safety:true ~dir
      ~stem:(base ^ "_term") ~src
  else
    prepare cfg ~data_model ~question:Q_memory_safety ~assume_safety:true ~dir
      ~stem:(base ^ "_safety") ~src

(* [run_term_memsafe]'s two sides, prepared as it prepares them and given to
   [show] in turn (the termination side first) instead of being solved: for a
   solver that prints a problem rather than answering it, whose output the
   side-by-side runs would read as no answer and drop. *)
let show_term_memsafe (cfg : Config.t) ~data_model ~direct_available ~show src =
  let open Or_error.Monad_infix in
  normalise cfg >>= fun cfg ->
  missing_steps cfg ~direct_available >>= fun () ->
  with_work_dir cfg @@ fun dir ->
  let base = base_name src in
  let src = Filename_unix.realpath src in
  memsafe_side cfg ~data_model ~dir ~base ~src ~term:true >>= fun term ->
  show ~term:true term >>= fun () ->
  memsafe_side cfg ~data_model ~dir ~base ~src ~term:false >>= fun safety ->
  show ~term:false safety

(* Termination of a program with no reachable memory-safety violation,
   answered as termCOMP's C_MemorySafety wrapper answers it: the
   termination question with every violation ending the execution
   ([--assume-safety]: sound here, since a program with a reachable violation
   has no correct answer and on a safe one no execution is ended) and, side by
   side, the memory-safety question.  Each is solved by a run of this
   executable under the solver configuration [solver_config], in a session
   of its own: [-p ltsterm] and [-p ltssafe] on the llvm2lts route's T2
   files, [-p llvmterm] and [-p llvmsafe] with the LLVMFront configuration
   on the direct route's LLVM IR, or their BV forms.

   The answer: [UNSAFE] when the safety side answers NO -- a reachable
   violation, which decides the answer whatever the termination side says,
   so that side is stopped at once; else the termination side's YES or NO,
   and MAYBE for anything else.  A termination side that has ended without
   YES or NO leaves nothing for the safety side to decide, so that side is
   stopped.  A termination YES or NO waits for the safety side only until
   [safety_wait_s] seconds after this process started, and is the answer
   when that side has not answered NO by then: waiting longer lost the
   answer whenever proving safety took the whole budget, as on string
   scans.  A termination question the steps decline is MAYBE before the
   safety side runs; a safety question they decline only means that no
   violation is reported. *)
let run_term_memsafe (cfg : Config.t) ~data_model ~direct_available
    ~solver_config src =
  let open Or_error.Monad_infix in
  normalise cfg >>= fun cfg ->
  missing_steps cfg ~direct_available >>= fun () ->
  with_work_dir cfg @@ fun dir ->
  let base = base_name src in
  let src = Filename_unix.realpath src in
  (* a side's run of this executable on a prepared file: the T2 file as an
     LTS, the LLVM IR with its LLVMFront configuration *)
  let side_args ~term ~bv_solver_config prepared =
    match prepared with
    | Lts_file { file; bv_mode; inexact = _ } ->
        Ok
          ( (match bv_solver_config with
            | Some bv_config when bv_mode -> bv_config
            | _ -> solver_config),
            [ "-p"; (if term then "ltsterm" else "ltssafe"); file ] )
    | Ir_file { file; bv_mode; config; overrides } ->
        let config =
          config_with_overrides ~file config
            (llvmfront_overrides ~bv_mode overrides)
        in
        solver_config_with_llvmfront ~file solver_config config
        >>| fun solver_config ->
        (solver_config, [ "-p"; (if term then "llvmterm" else "llvmsafe"); file ])
    | Declined _ | Holds_unchecked -> assert false
  in
  let start (solver_config, args) ~out =
    Process.spawn_session Sys_unix.executable_name ("-c" :: solver_config :: args)
      ~stdout:out
  in
  memsafe_side cfg ~data_model ~dir ~base ~src ~term:true >>= function
  | Declined reason -> Ok (`Unknown reason)
  | Holds_unchecked -> Ok (`Unknown "no check was placed")
  | (Lts_file _ | Ir_file _) as term -> (
      memsafe_side cfg ~data_model ~dir ~base ~src ~term:false >>= fun safety ->
      (* a T2 side read over bit-vectors runs under a copy of the solver
         configuration that states that reading *)
      (match (term, safety) with
      | Lts_file { bv_mode = true; _ }, _ | _, Lts_file { bv_mode = true; _ } ->
          solver_config_reading_bv ~file:(dir ^/ base) solver_config
          >>| Option.some
      | _ -> Ok None)
      >>= fun bv_solver_config ->
      side_args ~term:true ~bv_solver_config term >>= fun term_args ->
      (match safety with
      | Lts_file _ | Ir_file _ ->
          side_args ~term:false ~bv_solver_config safety >>| Option.some
      | Declined _ | Holds_unchecked -> Ok None)
      >>= fun safe_args ->
      let term_out = dir ^/ "term.out" and safe_out = dir ^/ "safe.out" in
      let term_pid = start term_args ~out:term_out in
      let safe_pid =
        match (safety, safe_args) with
        | (Lts_file _ | Ir_file _), Some args -> Some (start args ~out:safe_out)
        | (Lts_file _ | Ir_file _), None -> None
        | Declined reason, _ ->
            prerr_endline
              ("the safety side was not translated, so no violation is \
                reported: " ^ reason);
            None
        | Holds_unchecked, _ -> None
      in
      let live = ref (term_pid :: Option.to_list safe_pid) in
      let stop pid =
        Process.stop pid;
        live := List.filter !live ~f:(fun p -> p <> pid)
      in
      let ended pid =
        Process.ended pid
        && (live := List.filter !live ~f:(fun p -> p <> pid);
            true)
      in
      let decided term = String.equal term "YES" || String.equal term "NO" in
      (* a side whose translation over-approximates the program: its NO is
         not one of the program *)
      let inexact = function Lts_file { inexact; _ } -> inexact | _ -> None in
      let term_inexact = inexact term and safe_inexact = inexact safety in
      let deadline =
        Option.map cfg.safety_wait_s ~f:(fun s -> started +. Float.of_int s)
      in
      Common.Timer.protect
        ~finally:(fun () -> List.iter !live ~f:Process.stop)
        (fun () ->
          let rec loop ~term_done ~safe_done ~safe_result =
            let safe_done, safe_result =
              match safe_pid with
              | Some pid when (not safe_done) && ended pid -> (
                  let result =
                    List.hd (String.split (last_line safe_out) ~on:',')
                    |> Option.value ~default:""
                  in
                  match safe_inexact with
                  | Some reason when String.equal result "NO" ->
                      prerr_endline
                        ("the safety side's violation is one of an over-approximation (" ^ reason
                       ^ "), so no violation is reported");
                      (true, "")
                  | _ -> (true, result))
              | _ -> (safe_done, safe_result)
            in
            if String.equal safe_result "NO" then (
              if not term_done then stop term_pid;
              `Unsafe)
            else
              let term_done = term_done || ended term_pid in
              let safe_done =
                if term_done && (not safe_done) && not (decided (last_line term_out))
                then (
                  Option.iter safe_pid ~f:stop;
                  true)
                else safe_done
              in
              if term_done && safe_done then `Term
              else if
                term_done
                && Option.exists deadline ~f:(fun d ->
                       Float.(Core_unix.gettimeofday () >= d))
              then (
                prerr_endline
                  "the safety side has no answer by the deadline; giving the \
                   termination answer";
                Option.iter safe_pid ~f:stop;
                `Term)
              else (
                Caml_unix.sleepf 0.2;
                loop ~term_done ~safe_done ~safe_result)
          in
          match
            loop ~term_done:false ~safe_done:(Option.is_none safe_pid)
              ~safe_result:""
          with
          | `Unsafe ->
              prerr_endline
                "MAYBE: a memory-safety violation is reachable (the safety \
                 side answered NO)";
              Ok `Unsafe
          | `Term ->
              let term = last_line term_out in
              match term_inexact with
              | Some reason when String.equal term "NO" ->
                  prerr_endline ("unknown: a refutation of an over-approximation (" ^ reason ^ ")");
                  Ok (`Answer "MAYBE")
              | _ -> Ok (if decided term then `Answer term else `Answer "MAYBE")))

(* The three-valued verdict of [Three_valued]: the property holds under every
   compilation ([Robust_yes]), fails under every compilation ([Robust_no]),
   holds when every undefined operation traps and fails under some
   compilation that exploits one ([Ub_dependent]), or is not decided
   ([Undecided]). *)
type three_valued = Robust_yes | Robust_no | Ub_dependent | Undecided

(* What one of the two runs answered: YES, NO, or anything else (MAYBE, an
   error, nothing) *)
type side = Side_yes | Side_no | Side_other

let side_of_line line =
  match List.hd (String.split line ~on:',') with
  | Some "YES" -> Side_yes
  | Some "NO" -> Side_no
  | _ -> Side_other

(* The verdict line of a run's standard output [file]: the last line whose
   first comma-separated field is YES, NO or MAYBE, since a run that writes
   its certificate (the LLVM frontend's [witness]) writes its lines after the
   verdict; the last line when there is none *)
let verdict_line file =
  let lines =
    try In_channel.read_lines file with Sys_error _ -> []
  in
  let strip = String.strip ~drop:(Char.equal '\r') in
  match
    List.find (List.rev lines) ~f:(fun line ->
        match List.hd (String.split (strip line) ~on:',') with
        | Some ("YES" | "NO" | "MAYBE") -> true
        | _ -> false)
  with
  | Some line -> strip line
  | None -> last_line file

(* The lines a run wrote to [file] after its verdict line ([verdict_line]):
   its certificate's lines when it writes one; empty when it has no verdict
   line *)
let after_verdict_lines file =
  let lines =
    List.map
      (try In_channel.read_lines file with Sys_error _ -> [])
      ~f:(String.strip ~drop:(Char.equal '\r'))
  in
  let is_verdict line =
    match List.hd (String.split line ~on:',') with
    | Some ("YES" | "NO" | "MAYBE") -> true
    | _ -> false
  in
  match List.findi (List.rev lines) ~f:(fun _ l -> is_verdict l) with
  | Some (i, _) -> List.drop lines (List.length lines - i)
  | None -> []

(* The undefined operations [lines] (a certificate's lines) name as the error
   event reached, each as "<operation> at line L, column C", without
   repeats: an error event labelled [ub_<operation>_<line>_<column>] (the
   LLVM frontend's [ub_events], with every character other than a letter, a
   digit or an underscore of the operation written as an underscore), read
   from the witness writer's line [(error-event "ub_...")] or from MuVal's
   own [(error-reached Error_event_ub_..._<n> ...)], whose predicate name
   carries the label before its last [__] *)
let ub_sites lines =
  let label_of line =
    match String.chop_prefix line ~prefix:"(error-event \"ub_" with
    | Some rest ->
        Some
          (String.rstrip
             ~drop:(fun c -> Char.equal c ')' || Char.equal c '"')
             rest)
    | None -> (
        match
          String.chop_prefix line ~prefix:"(error-reached Error_event_ub_"
        with
        | None -> None
        | Some rest -> (
            let name =
              List.hd_exn (String.split rest ~on:' ')
              |> String.rstrip ~drop:(Char.equal ')')
            in
            match String.substr_index_all name ~may_overlap:false ~pattern:"__" with
            | [] -> Some name
            | idx -> Some (String.prefix name (List.last_exn idx))))
  in
  List.filter_map lines ~f:(fun line ->
      Option.map (label_of line) ~f:(fun label ->
          match List.rev (String.split label ~on:'_') with
          | col :: line :: (_ :: _ as op) -> (
              let op = String.concat ~sep:"_" (List.rev op) in
              match (Int.of_string_opt line, Int.of_string_opt col) with
              | Some l, Some c -> (op, Some l, Some c)
              | _ -> (label, None, None))
          | _ -> (label, None, None)))
  |> List.dedup_and_sort ~compare:Poly.compare

(* a site of [ub_sites] in words: "<operation> at line L, column C" *)
let string_of_ub_site = function
  | op, Some l, Some c -> sprintf "%s at line %d, column %d" op l c
  | label, _, _ -> label

let ub_events_reached lines = List.map (ub_sites lines) ~f:string_of_ub_site

(* [input_position record ~line ~col]: the position in the input file of
   the statement of the rewritten program that holds line [line], column
   [col] of it, from the [source_map] of the rewriting's [record]: the last
   statement printed at or before that position, when the record says
   where in the input it comes from; [None] without a record, a map, or an
   input position (a statement the rewriting made) *)
let input_position record ~line ~col =
  let open Yojson.Safe.Util in
  try
    let statements =
      Yojson.Safe.from_file record |> member "source_map" |> member "statements"
      |> to_list
    in
    let at s = (member "output_line" s |> to_int, member "output_column" s |> to_int) in
    let before =
      List.filter statements ~f:(fun s -> Poly.( <= ) (at s) (line, col))
    in
    match List.last before with
    | None -> None
    | Some s -> (
        match member "input" s with
        | `Null -> None
        | input -> Some (member "line" input |> to_int, member "column" input |> to_int))
  with
  | Yojson.Json_error _ | Yojson.Safe.Util.Type_error _ | Sys_error _ -> None


(* [three_valued_verdict ~chaos ~stop]: the verdict the two runs decide so
   far, [chaos] the run with undefined behaviour read as anything at all
   ([Literal_c], whose YES says the property holds however the program is
   compiled) and [stop] the run with undefined behaviour read as stopping
   ([Stop_path], whose NO says it fails on an execution free of undefined
   behaviour); [None] for a run still going.  [None] when a run still going
   can change the verdict, so the caller waits.

   Contract: [Some Robust_yes] exactly when [chaos] is YES and [stop] is not
   NO; [Some Robust_no] exactly when [stop] is NO and [chaos] is not YES;
   [Some Ub_dependent] exactly when [chaos] is NO and [stop] YES; [Error]
   when [chaos] is YES and [stop] NO, which two sound runs never give (a
   compilation exists that stops at every undefined operation, so holding
   under every compilation implies holding with undefined behaviour read as
   stopping); [Some Undecided] when both have ended otherwise.  So a decided
   verdict never changes when a run still going ends later: YES and NO need
   only their own run, and the only verdict that needs both waits for both. *)
let three_valued_verdict ~(chaos : side option) ~(stop : side option) =
  match (chaos, stop) with
  | Some Side_yes, Some Side_no ->
      Or_error.error_string
        "the run with undefined behaviour read as anything answered YES and \
         the run with it read as stopping answered NO, which two sound runs \
         never do"
  | Some Side_yes, _ -> Ok (Some Robust_yes)
  | _, Some Side_no -> Ok (Some Robust_no)
  | Some Side_no, Some Side_yes -> Ok (Some Ub_dependent)
  | Some _, Some _ -> Ok (Some Undecided)
  | None, _ | _, None -> Ok None

(* [ub_reading_override reading overrides]: [overrides] with the LLVM
   frontend's [ub_reading] stated as [reading], whatever it stated before *)
let ub_reading_override reading overrides =
  List.filter overrides ~f:(fun (k, _) -> not (String.equal k "ub_reading"))
  @ [ ("ub_reading", `List [ `String reading ]) ]

(* [run_overrides ~arbitrary reading overrides]: the LLVM frontend's members
   of one run of [Three_valued], [reading] being its [ub_reading]
   ([Literal_c] or [Stop_path]) and [arbitrary] whether signed overflow is
   [Arbitrary_value]: [ub_reading_override], and for the stop run under
   [Arbitrary_value] the angelic [value_choice] as well.  Why: the stop run's
   NO is the validity of the dual of its problem, which quantifies an
   overflow's value the other way round; written angelically, that dual
   covers every value, so the NO holds whatever value an implementation
   yields (robustly false over those implementations), and the YES says
   that some choice of values makes the property hold. *)
let run_overrides ?(witness = false) ~arbitrary reading overrides =
  let o =
    List.filter (ub_reading_override reading overrides) ~f:(fun (k, _) ->
        not
          (String.equal k "value_choice"
          || witness
             && List.mem [ "witness"; "ub_events"; "ub_only_errors" ] k
                  ~equal:String.equal))
  in
  let o =
    if arbitrary && String.equal reading "Stop_path" then
      o @ [ ("value_choice", `List [ `String "Angelic" ]) ]
    else o
  in
  (* with [witness]: each run maps its predicates to the C program and
     prints its certificate's lines after its verdict, and the run reading
     undefined behaviour as anything names each guard's failure as an error
     event, so that the path of its NO says which undefined operation it
     reaches and where (the LLVM frontend's [ub_events]) *)
  if witness then
    o
    @ [ ("witness", `Bool true) ]
    @
    if String.equal reading "Literal_c" then
      [ ("ub_events", `Bool true); ("ub_only_errors", `Bool true) ]
    else []
  else o

(* The answer of [Three_valued] for reach-error safety ([property]
   [Unreach_call]) or termination ([Termination]) on the direct route: the
   program is prepared once, and the LLVM IR is solved by two runs of this
   executable under the solver configuration [solver_config], side by side
   and each in a session of its own, [-p llvmsafe]/[-p llvmterm] (or their BV
   forms) with the LLVM frontend's [ub_reading] [Literal_c] in one and
   [Stop_path] in the other.  A run is stopped as soon as the other has
   decided the verdict ([three_valued_verdict]).  Contract: [Ok verdict],
   with [Undecided] for a program the steps decline (the reason on standard
   error) or for runs that decide nothing; an error for any other property,
   for a configuration that is not [Three_valued] on the direct route, and
   for two runs that contradict each other.

   What the verdict is about: the chaos points are the undefined operations
   the direct translation guards (the [nsw]/[nuw] breaches its integer
   reading reads, a division by zero or of the minimum by -1, a shift out of
   range, [unreachable], clang's sanitizer traps); an undefined operation it
   does not guard (an access out of bounds under [memory] [Unchecked]) is
   not one, so a YES says nothing about it.  The progress rule of C11
   6.8.5p6 is read as [progress_rule] says (each run reads it alike).  Under
   [Arbitrary_value] overflow is no chaos point but a choice of value,
   demonic in the [Literal_c] run and angelic in the [Stop_path] run
   ([run_overrides]).  The integer reading is the configuration's, and only
   [Wrapping] reads C's unsigned arithmetic as wrapping. *)
let run_three_valued ?(on_verdict = fun (_ : three_valued) -> ())
    ?(on_witness = fun (_ : string list) -> ()) (cfg : Config.t)
    ~data_model ~property ~direct_available ~solver_config src =
  let open Or_error.Monad_infix in
  normalise cfg >>= fun cfg ->
  (match (cfg.route, cfg.undefined_behaviour) with
  | Direct, Three_valued -> Ok ()
  | _ ->
      Or_error.error_string
        "Pipeline.run_three_valued: a configuration with undefined_behaviour \
         Three_valued on the direct route")
  >>= fun () ->
  (match property with
  | Unreach_call -> Ok (Q_unreach_call, "llvmsafe")
  | Termination -> Ok (Q_termination, "llvmterm")
  | Memory_safety | No_overflow | Memory_cleanup | No_data_race
  | Termination_memory_safe ->
      Or_error.error_string
        "Athena: undefined_behaviour Three_valued answers reach-error safety \
         (-p csafe) and termination (-p cterm) only")
  >>= fun (question, kind) ->
  missing_steps cfg ~direct_available >>= fun () ->
  with_work_dir cfg @@ fun dir ->
  let base = base_name src in
  let src = Filename_unix.realpath src in
  let assume_safety =
    match cfg.memory with Assumed_safe -> true | Unchecked -> false
  in
  prepare cfg ~data_model ~question ~assume_safety ~dir ~stem:base ~src
  >>= function
  | Declined reason ->
      prerr_endline ("unknown: " ^ reason);
      Ok Undecided
  | Holds_unchecked | Lts_file _ ->
      (* [prepare] gives these for a memory-safety question or the llvm2lts
         route only *)
      Or_error.error_string
        "Pipeline.run_three_valued: no LLVM IR was prepared"
  | Ir_file { file; bv_mode; config; overrides } -> (
      (* the LLVM frontend's configuration of one run: a copy of [config]
         stating [reading]; a file that is not a JSON object cannot state
         it, and both runs would read one reading *)
      let config_for ?(witness = false) reading =
        let copy =
          config_with_overrides
            ~file:(file ^ "." ^ reading ^ if witness then ".witness" else "")
            config
            (run_overrides ~witness
               ~arbitrary:
                 (match signed_overflow cfg with
                 | Arbitrary_value -> true
                 | Undefined | Wraps -> false)
               reading
               (llvmfront_overrides ~bv_mode overrides))
        in
        if String.equal copy config then
          Or_error.error_string
            ("Athena: undefined_behaviour Three_valued needs the LLVM \
              frontend's configuration as a JSON object, to state each run's \
              ub_reading: " ^ config)
        else Ok copy
      in
      config_for "Literal_c" >>= fun chaos_config ->
      config_for "Stop_path" >>= fun stop_config ->
      solver_config_with_llvmfront ~file:chaos_config solver_config chaos_config
      >>= fun chaos_config ->
      solver_config_with_llvmfront ~file:stop_config solver_config stop_config
      >>= fun stop_config ->
      let start ?err ?(kind = kind) config ~out =
        Process.spawn_session ?stderr:err Sys_unix.executable_name
          [ "-c"; config; "-p"; kind; file ]
          ~stdout:out
      in
      let chaos_out = dir ^/ "chaos.out" and stop_out = dir ^/ "stop.out" in
      let chaos_pid = start chaos_config ~out:chaos_out in
      let stop_pid = start stop_config ~out:stop_out in
      let live = ref [ chaos_pid; stop_pid ] in
      let finished pid out =
        if List.mem !live pid ~equal:Int.equal then
          if Process.ended pid then (
            live := List.filter !live ~f:(fun p -> p <> pid);
            Some (side_of_line (verdict_line out)))
          else None
        else Some (side_of_line (verdict_line out))
      in
      Common.Timer.protect
        ~finally:(fun () -> List.iter !live ~f:Process.stop)
        (fun () ->
          let rec loop () =
            let chaos = finished chaos_pid chaos_out in
            let stop = finished stop_pid stop_out in
            three_valued_verdict ~chaos ~stop >>= function
            | Some verdict ->
                let name = function
                  | None -> "stopped"
                  | Some Side_yes -> "YES"
                  | Some Side_no -> "NO"
                  | Some Side_other -> "no YES or NO"
                in
                prerr_endline
                  (sprintf
                     "three-valued: ub_reading Literal_c answered %s, Stop_path %s"
                     (name chaos) (name stop));
                Ok verdict
            | None ->
                Caml_unix.sleepf 0.2;
                loop ()
          in
          loop ())
      >>= fun verdict ->
      on_verdict verdict;
      (* With [witness], after a UB-DEPENDENT answer has been given: the run
         reading undefined behaviour as anything once more, alone, with each
         undefined operation's failure named as an error event and under
         [witness_solver], for its certificate.  The verdict is the two runs'
         above, which read neither, so it is the verdict without [witness]
         and never waits on a certificate.  This run's own answer is not read
         as a verdict: a certificate that ends at an error event is a path of
         the problem, replayed before it is written, whatever that run
         answers. *)
      match verdict with
      | Ub_dependent when cfg.witness -> (
          match
            config_for ~witness:true "Literal_c" >>= fun llvmfront ->
            solver_config_with_llvmfront ~file:(llvmfront ^ ".solver")
              (Option.value cfg.witness_solver ~default:solver_config)
              llvmfront
          with
          | Error e ->
              (* the verdict stands; only its witness is missing *)
              prerr_endline
                ("three-valued: no witness run: " ^ Error.to_string_hum e);
              Ok verdict
          | Ok witness_config ->
          let out = dir ^/ "witness.out" and err = dir ^/ "witness.err" in
          (* reach-error safety whatever the property: with the program's
             own errors read as none ([ub_only_errors]) and each guard's
             failure an error event ([ub_events]), its NO's path ends at an
             undefined operation reached; that question is decided NO after
             a UB-DEPENDENT answer, since the two readings differ only where
             a guard fails (with the progress rule on, a silent divergence
             can be the difference instead, and has no event) *)
          let pid = start ~err ~kind:"llvmsafe" witness_config ~out in
          Common.Timer.protect
            ~finally:(fun () -> if not (Process.ended pid) then Process.stop pid)
            (fun () ->
              while not (Process.ended pid) do
                Caml_unix.sleepf 0.2
              done);
          let lines = after_verdict_lines out in
          (* the run's standard error, kept in a file so that MuVal's own
             certificate lines (written there, since the frontend writes what
             follows the verdict) can be read, and passed on as it was *)
          let err_lines =
            try In_channel.read_lines err with Sys_error _ -> []
          in
          List.iter err_lines ~f:prerr_endline;
          let record = dir ^/ (base ^ "_Ptr2ArrFC.p2a.json") in
          List.iter (ub_sites (lines @ err_lines)) ~f:(fun site ->
              prerr_endline
                ("three-valued: the run reading undefined behaviour as \
                  anything reaches " ^ string_of_ub_site site
                ^
                match site with
                | _, Some line, Some col -> (
                    match input_position record ~line ~col with
                    | Some (l, c) ->
                        sprintf " of the prepared program, in the statement at \
                                 line %d, column %d of the input" l c
                    | None -> " of the prepared program"
                  )
                | _ -> ""));
          on_witness lines;
          Ok verdict)
      | Robust_yes | Robust_no | Ub_dependent | Undecided -> Ok verdict)
