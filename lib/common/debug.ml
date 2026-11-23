(* Per-module tracing.  [Make (val Config.enable)] or [(val Config.disable)]
   gives a module its own [print], which forces the lazy message and writes
   it to stderr only while tracing is on; [set_enable] switches it at run
   time, and an [id] (the parallel domain's, by default the one set with
   [set_id]) prefixes every line.  [print_stdout] writes unconditionally to
   stdout and is for output that is part of a result, not tracing.  The
   switches are atomics so that domains may read them concurrently. *)
open Core

(* [COAR_DEBUG_PID] (instrument only): see [Make.print] *)
let pid_tag = Option.is_some (Sys.getenv "COAR_DEBUG_PID")

module Config = struct
  type t = { dbg_mode : bool; [@default false] exec_time : bool [@default false] } [@@deriving yojson]

  module type ConfigType = sig
    val config : t
  end

  let disable =
    (module struct
      let config = { dbg_mode = false; exec_time = false }
    end : ConfigType)

  let enable =
    (module struct
      let config = { dbg_mode = true; exec_time = false }
    end : ConfigType)
end

(* [forced] (instrument only, set by a caller that traces one region of a
   run, such as one probe reading under [COAR_OPAQUE_TRACE]): while set, every
   module's [print] and [print_log] write as if its own switch were on.  It is
   never set by a configuration, and unset it changes nothing.
   [COAR_DEBUG_FORCED] (instrument only) sets it from the start, so that every
   module traces without any configuration's [verbose] being set: a run whose
   answer moves with a configuration's [verbose] but not with this variable
   depends on the field, not on tracing. *)
let forced = Atomic.make (Option.is_some (Sys.getenv "COAR_DEBUG_FORCED")) (* global-ok: an instrument switch of this process, set and reset around one traced region *)

(* [COAR_DEBUG_FORCE_FIRST=N] (instrument only): with tracing off, the first
   N messages passed to any module's [print] are still forced (and
   discarded), and with [COAR_DEBUG_FORCE_REPORT] set the N-th one prints
   its call stack.  For telling whether a run's path depends on a message's
   computation having run: a message must not change the state it reports,
   so forcing all of them must leave the answer as it is without tracing. *)
let force_first =
  Option.bind (Sys.getenv "COAR_DEBUG_FORCE_FIRST") ~f:Int.of_string_opt

let force_left = Atomic.make (Option.value ~default:0 force_first) (* global-ok: an instrument budget of this process, used only under COAR_DEBUG_FORCE_FIRST *)

let force_report = Option.is_some (Sys.getenv "COAR_DEBUG_FORCE_REPORT")

let force_quietly str =
  if Option.is_some force_first then
  let left = Atomic.fetch_and_add force_left (-1) in
  if left > 0 then (
    if left = 1 && force_report then
      Out_channel.prerr_endline
        ("[debug-force] last forced message's stack:\n"
        ^ Stdlib.Printexc.raw_backtrace_to_string
            (Stdlib.Printexc.get_callstack 40));
    ignore (Lazy.force str : string))

(* [COAR_DEBUG_ON_INSTANCES=LO-HI] (instrument only): the instances of [Make]
   numbered LO..HI in creation order start with tracing on, as if their
   configuration had asked for it; [COAR_DEBUG_REPORT_INSTANCE=K] prints the
   call stack that created instance K.  For finding which module's switch a
   run's path depends on, by bisecting the range. *)
let instance_count = Atomic.make 0 (* global-ok: an instrument counter of this process, read only under COAR_DEBUG_ON_INSTANCES *)

let on_instances =
  Option.bind (Sys.getenv "COAR_DEBUG_ON_INSTANCES") ~f:(fun s ->
      match String.lsplit2 s ~on:'-' with
      | Some (a, b) -> (
          match (Int.of_string_opt a, Int.of_string_opt b) with
          | Some a, Some b -> Some (a, b)
          | _ -> None)
      | None -> None)

let report_instance =
  Option.bind (Sys.getenv "COAR_DEBUG_REPORT_INSTANCE") ~f:Int.of_string_opt

let instance_on () =
  let k = Atomic.fetch_and_add instance_count 1 in
  if Option.equal Int.equal report_instance (Some k) then
    Out_channel.prerr_endline
      (sprintf "[debug-instance] %d created at:\n%s" k
         (Stdlib.Printexc.raw_backtrace_to_string
            (Stdlib.Printexc.get_callstack 30)));
  (k, match on_instances with Some (a, b) -> a <= k && k <= b | None -> false)

(* [COAR_DEBUG_FORCE_INSTANCE=K] (instrument only): [COAR_DEBUG_FORCE_FIRST]
   forces the untraced messages of instance K alone *)
let force_instance =
  Option.bind (Sys.getenv "COAR_DEBUG_FORCE_INSTANCE") ~f:Int.of_string_opt

module Make (Config : Config.ConfigType) = struct
  let dbg_id = Atomic.make None
  let module_name = Atomic.make ""
  let set_id = Atomic.set dbg_id
  let set_module_name = Atomic.set module_name
  let instance, instance_switch = instance_on ()
  let enable = Atomic.make (Config.config.dbg_mode || instance_switch) (* global-ok: one switch per instance of this functor, as before; the instrument only sets its initial value *)

  let print ?(id = Atomic.get dbg_id) str =
    if Atomic.get enable || Atomic.get forced then (
      let str =
        (* [COAR_DEBUG_PID] (instrument only): every line is prefixed with the
           writing process's id, so that the traces of forked copies, which
           share one stderr, can be told apart *)
        if pid_tag then
          lazy
            (let p = sprintf "[pid %d] " (Pid.to_int (Core_unix.getpid ())) in
             String.concat ~sep:"\n"
             @@ List.map ~f:(fun l -> p ^ l)
             @@ String.split ~on:'\n' (Lazy.force str))
        else str
      in
      (match id with
      | None -> Out_channel.prerr_endline (Lazy.force str)
      | Some id ->
          let str = Lazy.force str in
          let lines =
            List.map ~f:(sprintf "[#%d] %s" id) @@ String.split ~on:'\n' str
          in
          Out_channel.prerr_endline @@ String.concat ~sep:"\n" lines);
      Out_channel.flush stderr)
    else if
      match force_instance with Some k -> k = instance | None -> true
    then force_quietly str

  let print_stdout ?(id = Atomic.get dbg_id) str =
    match id with
    | None -> Out_channel.print_endline (Lazy.force str)
    | Some id ->
        let str = Lazy.force str in
        let lines =
          List.map ~f:(sprintf "[#%d] %s" id) @@ String.split ~on:'\n' str
        in
        Out_channel.print_endline @@ String.concat ~sep:"\n" lines

  let print_exec_time label fapp () =
    let st = Clock.now_float () in
    let res = Lazy.force fapp in
    let diff =
      Time_float.diff (Clock.now_float ()) st |> Time_float.Span.to_sec
    in
    print @@ lazy (sprintf "**** call %s (time: %f)" label diff);
    res

  let log_str ?(tag = "") msg =
    if Stdlib.(Atomic.get module_name = "") then msg
    else if Stdlib.(tag = "") then
      sprintf "[%s] " (Atomic.get module_name) ^ msg
    else sprintf "[%s: %s] " (Atomic.get module_name) tag ^ msg

  let print_log ?(tag = "") str =
    if Atomic.get enable || Atomic.get forced then
      let str = Lazy.force str in
      print @@ lazy (log_str ~tag str)

  let set_enable switch = Atomic.set enable switch
end
