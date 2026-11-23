(* The semantic choices behind a temporal property of a program, one field per
   question, for the C frontend's LTL and CTL modes ([-p cltl], [-p cctl]) and
   the transition-system modes ([-p ltsbuchi], [-p ltsexbuchi], [-p ltsmucal]).

   Tools that verify temporal properties of programs answer these questions
   differently, so one input can have different verdicts under them; each
   field selects one reading.  A program is read as a transition system whose
   states are pairs of a control point and a valuation:

   - [names]: which variables an atomic proposition of a C LTL property may
     name.  [Globals]: file-scope variables only (a property is written at
     file scope).  [Globals_and_main_outer_locals]: also a local declared in
     [main]'s outermost block, which lives for the whole run; a global wins
     over a local of the same name.
   - [atom_read]: in which state of a step the atoms of a C LTL property are
     read.  [Before_step]: the i-th letter of a run's word is the valuation
     before its i-th step.  [After_step]: the valuation after it (the state
     reached by the first step is the first letter, the start state is never
     read).
   - [initial]: where a C LTL run starts.  [Leading_assignments_folded]: after
     [main]'s leading straight-line assignments, draws and assumptions, which
     are folded into the initial state and never observed one by one.
     [Main_entry]: at [main]'s entry, globals at their initialisers, [main]'s
     statements all steps.
   - [terminating]: what follows a final state (a return from [main], the end
     of [main] or of [body], a location without outgoing transitions).
     [Stutter]: the final state repeats for ever.  [No_run]: nothing; a path
     ending there is not a run, so a universal property holds vacuously along
     it and an existential one cannot use it.  [Final_state_false]: the state
     has no successor and every modality is false there, so [AG]/[EG]/[AX]/[EX]
     fail and [AF p]/[EF p] need [p] by the end (a reading over finite maximal
     traces; CTL and mu-calculus only).
   - [abort_exit]: what [abort()], [__VERIFIER_error()] and
     [__assert_fail(...)] do in a C program.  [As_terminating]: they end the
     run as a return from [main] does ([terminating] decides the rest).
     [Abort_no_run]: the path is cut there, as by [assume(0)].
   - [blocked]: what follows a state whose control point has outgoing steps,
     none of them enabled (a failing [assume]).  [No_run]: nothing, the path
     is not a run.  [Stutter]: the state repeats for ever.  Unset, each mode
     applies its own ([blocked_for]).
   - [initial_quantifier]: [Every_initial_state]: the property must hold of
     every initial state.  [Some_initial_state]: of at least one.
   - [initial_location]: where a T2 program's property is first read.
     [Start]: at the START location.  [Start_targets]: at the targets of
     START's transitions, after one step, as T2 places its checks (START is
     then no state of the structure, and a START whose transitions are all
     disabled has no initial state).
   - [rejected_input]: what follows a step of an event-condition-action
     program on an input its engine rejects.  Such a program, in the RERS
     2012 challenge's convention, reads an input in a non-terminating loop
     and calls [calculate_output], which returns -2 on an input no rule
     accepts and leaves the state unchanged.  [As_written]: the program's own
     continuation (the loop goes on).  [Error_no_run]: the rejecting step is
     an error and the path is cut there, as by [assume(0)]: the challenge's
     problem description says that an unexpected input ends the system with
     an error and that a property is read over the runs that lead to no
     error.  Only a [return] of the constant -2 in a function named
     [calculate_output] is read so; a program without that function is
     refused under [Error_no_run].

   A mode that cannot state a value refuses it with a message naming the
   field ([refuse_unless]); no value is silently ignored.  The defaults are
   the readings decided for this tool; the record's [default] is the one
   place they are written. *)

module Names = struct
  type t = Globals | Globals_and_main_outer_locals [@@deriving yojson]

  let equal (a : t) (b : t) =
    match (a, b) with Globals, Globals | Globals_and_main_outer_locals, Globals_and_main_outer_locals -> true | _ -> false

  let to_string = function
    | Globals -> "Globals"
    | Globals_and_main_outer_locals -> "Globals_and_main_outer_locals"
end

module Atom_read = struct
  type t = Before_step | After_step [@@deriving yojson]

  let equal (a : t) (b : t) =
    match (a, b) with Before_step, Before_step | After_step, After_step -> true | _ -> false

  let to_string = function
    | Before_step -> "Before_step"
    | After_step -> "After_step"
end

module Initial = struct
  type t = Leading_assignments_folded | Main_entry [@@deriving yojson]

  let equal (a : t) (b : t) =
    match (a, b) with Leading_assignments_folded, Leading_assignments_folded | Main_entry, Main_entry -> true | _ -> false

  let to_string = function
    | Leading_assignments_folded -> "Leading_assignments_folded"
    | Main_entry -> "Main_entry"
end

module Terminating = struct
  type t = Stutter | No_run | Final_state_false [@@deriving yojson]

  let equal (a : t) (b : t) =
    match (a, b) with Stutter, Stutter | No_run, No_run | Final_state_false, Final_state_false -> true | _ -> false

  let to_string = function
    | Stutter -> "Stutter"
    | No_run -> "No_run"
    | Final_state_false -> "Final_state_false"
end

module Abort_exit = struct
  type t = As_terminating | Abort_no_run [@@deriving yojson]

  let equal (a : t) (b : t) =
    match (a, b) with As_terminating, As_terminating | Abort_no_run, Abort_no_run -> true | _ -> false

  let to_string = function
    | As_terminating -> "As_terminating"
    | Abort_no_run -> "Abort_no_run"
end

module Blocked = struct
  type t = No_run | Stutter [@@deriving yojson]

  let equal (a : t) (b : t) =
    match (a, b) with No_run, No_run | Stutter, Stutter -> true | _ -> false

  let to_string = function No_run -> "No_run" | Stutter -> "Stutter"
end

module Initial_location = struct
  type t = Start | Start_targets [@@deriving yojson]

  let equal (a : t) (b : t) =
    match (a, b) with Start, Start | Start_targets, Start_targets -> true | _ -> false

  let to_string = function Start -> "Start" | Start_targets -> "Start_targets"
end

module Rejected_input = struct
  type t = As_written | Error_no_run [@@deriving yojson]

  let equal (a : t) (b : t) =
    match (a, b) with
    | As_written, As_written | Error_no_run, Error_no_run -> true
    | _ -> false

  let to_string = function
    | As_written -> "As_written"
    | Error_no_run -> "Error_no_run"
end

module Initial_quantifier = struct
  type t = Every_initial_state | Some_initial_state [@@deriving yojson]

  let equal (a : t) (b : t) =
    match (a, b) with Every_initial_state, Every_initial_state | Some_initial_state, Some_initial_state -> true | _ -> false

  let to_string = function
    | Every_initial_state -> "Every_initial_state"
    | Some_initial_state -> "Some_initial_state"
end

type t = {
  names : Names.t; [@default Names.Globals_and_main_outer_locals]
  atom_read : Atom_read.t; [@default Atom_read.Before_step]
  initial : Initial.t; [@default Initial.Leading_assignments_folded]
  terminating : Terminating.t; [@default Terminating.Stutter]
  abort_exit : Abort_exit.t; [@default Abort_exit.As_terminating]
  blocked : Blocked.t option; [@default None]
  initial_quantifier : Initial_quantifier.t;
      [@default Initial_quantifier.Every_initial_state]
  initial_location : Initial_location.t; [@default Initial_location.Start]
  rejected_input : Rejected_input.t; [@default Rejected_input.As_written]
}
[@@deriving yojson]

let equal (a : t) (b : t) =
  Names.equal a.names b.names
  && Atom_read.equal a.atom_read b.atom_read
  && Initial.equal a.initial b.initial
  && Terminating.equal a.terminating b.terminating
  && Abort_exit.equal a.abort_exit b.abort_exit
  && Option.equal Blocked.equal a.blocked b.blocked
  && Initial_quantifier.equal a.initial_quantifier b.initial_quantifier
  && Initial_location.equal a.initial_location b.initial_location
  && Rejected_input.equal a.rejected_input b.rejected_input

let default =
  {
    names = Names.Globals_and_main_outer_locals;
    atom_read = Atom_read.Before_step;
    initial = Initial.Leading_assignments_folded;
    terminating = Terminating.Stutter;
    abort_exit = Abort_exit.As_terminating;
    blocked = None;
    initial_quantifier = Initial_quantifier.Every_initial_state;
    initial_location = Initial_location.Start;
    rejected_input = Rejected_input.As_written;
  }

(* [blocked_for ~mode t]: the blocked-state reading [mode] applies.  [None],
   the default, is the mode's own: a T2 program read by [-p ltsmucal] lets a
   blocked state stutter, as T2's CTL labels need (a registered property whose
   every path from some initial state ends blocked holds only so), and every
   other mode gives it no successor (the C modes, as Ultimate and the C
   corpora's labels read a failing [assume]; the Buechi modes, as LTL-VerP
   does). *)
let blocked_for ~mode t =
  match t.blocked with
  | Some b -> b
  | None -> (
      match mode with "ltsmucal" -> Blocked.Stutter | _ -> Blocked.No_run)

(* [refuse_unless ~mode ~field ~value ok]: raises [Common.Refusal] with a
   message naming the mode, the field and its value unless [ok].  Every mode
   calls it for each value it cannot state, before reading the input's
   meaning, so a configuration asking for an unimplemented reading is refused
   rather than answered under another one. *)
let refuse_unless ~mode ~field ~value ok =
  if not ok then
    Common.Refusal.refuse
      "temporal_semantics.%s = %s is not implemented for -p %s (the reading \
       this mode states is described in the configuration's documentation)"
      field value mode

(* [check ~mode t]: refuses every value [mode] cannot state.  The table of
   which mode states which value is here and nowhere else:
   - [initial_location] only by [ltsmucal];
   - [rejected_input] only by [cltl];
   - [cltl]: every value except [terminating = Final_state_false] (an LTL
     formula is read over infinite words);
   - [cctl]: [names], [atom_read] and [initial] only at their defaults (the
     input's [init()] and [body()] fix the initial state, and its property
     names globals), every value of the rest;
   - [ltsmucal]: [terminating], [blocked], [initial_quantifier] and
     [initial_location] in full; the C-only fields only at their defaults;
   - [ltsbuchi] and [ltsexbuchi]: [terminating] = [Stutter] or [No_run], the
     other fields at their defaults ([ltsexbuchi] states some run from some
     initial state by definition, so [initial_quantifier] is not read). *)
let check ~mode t =
  let c_only_default () =
    refuse_unless ~mode ~field:"names" ~value:(Names.to_string t.names)
      (Names.equal t.names default.names);
    refuse_unless ~mode ~field:"atom_read"
      ~value:(Atom_read.to_string t.atom_read)
      (Atom_read.equal t.atom_read default.atom_read);
    refuse_unless ~mode ~field:"initial" ~value:(Initial.to_string t.initial)
      (Initial.equal t.initial default.initial)
  in
  let abort_default () =
    refuse_unless ~mode ~field:"abort_exit"
      ~value:(Abort_exit.to_string t.abort_exit)
      (Abort_exit.equal t.abort_exit default.abort_exit)
  in
  if not (String.equal mode "cltl") then
    refuse_unless ~mode ~field:"rejected_input"
      ~value:(Rejected_input.to_string t.rejected_input)
      (Rejected_input.equal t.rejected_input default.rejected_input);
  if not (String.equal mode "ltsmucal") then
    refuse_unless ~mode ~field:"initial_location"
      ~value:(Initial_location.to_string t.initial_location)
      (Initial_location.equal t.initial_location default.initial_location);
  match mode with
  | "cltl" ->
      refuse_unless ~mode ~field:"terminating"
        ~value:(Terminating.to_string t.terminating)
        (not (Terminating.equal t.terminating Terminating.Final_state_false))
  | "cctl" -> c_only_default ()
  | "ltsmucal" ->
      c_only_default ();
      abort_default ()
  | "ltsbuchi" | "ltsexbuchi" ->
      c_only_default ();
      abort_default ();
      refuse_unless ~mode ~field:"terminating"
        ~value:(Terminating.to_string t.terminating)
        (not (Terminating.equal t.terminating Terminating.Final_state_false));
      refuse_unless ~mode ~field:"blocked"
        ~value:(Blocked.to_string (blocked_for ~mode t))
        (Blocked.equal (blocked_for ~mode t) Blocked.No_run);
      refuse_unless ~mode ~field:"initial_quantifier"
        ~value:(Initial_quantifier.to_string t.initial_quantifier)
        (Initial_quantifier.equal t.initial_quantifier
           default.initial_quantifier)
  | _ -> ()
