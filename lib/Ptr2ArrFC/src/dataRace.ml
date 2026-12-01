(* Data races made a reachable error (--check-data-race), for SV-COMP's
   no-data-race property: "if there exist two or more concurrent accesses to
   the same memory location and at least one is a write access, then all
   accesses must be atomic".

   The reference semantics is sequential consistency over the interleavings
   of the threads, one step being one access to shared memory, one call of a
   pthread function or one atomic region (__VERIFIER_atomic_begin .. end, or
   the body of a __VERIFIER_atomic_* function).  A race is a reachable state
   in which the next steps of two distinct threads contain accesses to one
   memory location, at least one a write and at least one not atomic.  A
   memory location is C11's (3.14): a scalar object, or a maximal sequence of
   adjacent bit-fields of non-zero width.

   After the pointer-replacing transformation the only memory threads can
   share is global: an object whose address is taken lives in a region array.
   So the shared locations are the leaves of the globals that come from the
   program (its own globals, its pointers become indices, the typed regions'
   arrays and the cells --scalar-cells holds in scalars), less those that
   cannot race: synchronisation objects (only pthread functions touch them),
   _Atomic objects (every access to them is atomic), globals no thread
   function touches (only main's thread does), globals nothing writes while
   another thread may run (reads do not conflict with reads), and globals
   every access to which, while another thread may run, holds one mutex (two
   threads cannot hold it at once) or is inside an atomic region (a race
   needs an access that is not atomic).

   "While another thread may run" leaves out the statements of main's top
   level that run with main's thread alone: those before the first thread is
   created, and those after every thread created so far has been joined,
   when each was created at main's top level with a handle used by its
   create and its joins alone (when main has a goto, only those before the
   first create that no goto from later enters), and the bodies of the
   functions only those statements call.  Those are not instrumented either:
   no access of theirs can be one of two next at once.  The locksets are a
   must-analysis over each function, entered with the meet of the locksets at
   its calls (none for main, start functions and functions whose address is
   taken), where a mutex is named by a global's part at a constant offset.

   Each shared location l gets an int shadow dr(l): 0 when no thread has an
   access to it pending, k > 0 when k threads have a read pending, -1 when one
   thread has a write pending.  An instruction I of the program whose
   accesses to shared locations are the reads Rd and the writes Wr becomes
   two atomic regions:

     begin; for l in Wr: if (dr(l) != 0) reach_error();
            for l in Rd: if (dr(l) == -1) reach_error();
            mark each l in Rd (+1, unless -1), then each l in Wr (-1); end;
     begin; unmark each l in Rd (-1, if positive), then each l in Wr (0); I; end;

   so that between its two regions a thread has its accesses pending, and a
   thread whose next instruction conflicts with them reaches reach_error()
   in its first region.  The other direction holds because a mark is only
   ever seen by another thread, and the marking thread's next step is then
   exactly I.  Inside an atomic region of the program the same form runs
   without another thread in between, so a mark is never seen and only the
   check is in effect: accesses inside regions count as atomic without a
   static test of where a region is.  The consumer reads a region nested in
   another as part of the outer one.  When a location of I depends on a
   shared value (an index read from a global), the first region reads that
   value too; another thread writing it between the two regions would race
   on it, so I computes the same location again.

   The functions that model a library call as one step (memset, memcpy and
   the like, written as loops in one atomic region) get a last parameter:
   0 checks every access the call would make, 1 marks them, 2 unmarks them,
   3 makes the call; a call of the model becomes the first region (0, 1) and
   the second (2, 3).  In the modes 0-2 an instruction that writes a global
   is left out and every other one is kept, so that the loop takes the path
   the call takes.

   Refused (Transform.Unsupported): a shared byte region (its accesses are
   functions over byte ranges), a model whose body calls a function or reads
   shared memory in a condition, an _Atomic object that may live in a region
   (its cells could not be told from those of plain objects), the copy of a
   structure with an _Atomic member, a union in a shared location, and a
   shared array without a length.

   The input's own reach_error (the unreach-call property's) is an ordinary
   function under no-data-race: it is renamed, so that the output calls
   reach_error() for races alone.

   Contract: [run ctx] rewrites the current project, the output of
   [Transform.run] with its context [ctx], in place, and sets
   [ctx.race_marker] when it places a check.  It assumes the normal mode
   (no shadows of the safety modes), and is the identity on a program that
   creates no threads apart from the renaming. *)

open Cil_types

let loc0 = Fileloc.unknown
let ity = Cil_const.intType
let mk node = Cil.new_exp ~loc:loc0 node
let iconst n = Cil.integer ~loc:loc0 n
let minus_one = mk (UnOp (Neg, Cil.one ~loc:loc0, ity))
let stmt i = Cil.mkStmtOneInstr ~valid_sid:true i
let block ss = Cil.mkStmt ~valid_sid:true (Block (Cil.mkBlock ss))
let if_stmt c th el = Cil.mkStmt ~valid_sid:true (If (c, Cil.mkBlock th, Cil.mkBlock el, loc0))
let unsupported fmt = Printf.ksprintf (fun m -> raise (Transform.Unsupported ("data-race: " ^ m))) fmt

type kind = Rd | Wr

type st = {
  ctx : Transform.ctx;
  shared : (int, varinfo) Hashtbl.t;  (** the shared globals, by id *)
  shadows : (int, varinfo) Hashtbl.t;  (** shared global id -> its shadow *)
  comps : (int, compinfo) Hashtbl.t;  (** structure key -> its shadow structure *)
  fields : (int * string, fieldinfo) Hashtbl.t;
      (** (structure key, member) -> the member of the shadow structure that
          holds its location (one per sequence of bit-fields) *)
  mutable new_comps : compinfo list;  (** reversed *)
  mutable new_vars : varinfo list;  (** reversed *)
  models : (int, varinfo) Hashtbl.t;  (** the instrumented models, by id *)
  single : stmt list;  (** main's statements that run with no other thread: not instrumented *)
  mutable marker : varinfo option;
  begin_ : varinfo;
  end_ : varinfo;
}

let fresh st base = Transform.fresh_name st.ctx base

(* ---- which globals are shared ---- *)

let role ctx (v : varinfo) = Hashtbl.find_opt ctx.Transform.roles v.vid

(* The functions of the program: the others were generated. *)
let program_function ctx (fd : fundec) =
  match role ctx fd.svar with None | Some "program" -> true | Some _ -> false

let atomic_field (f : fieldinfo) =
  Hashtbl.mem CExtensions.atomic_fields (f.fcomp.cname, f.fname)
  || Hashtbl.mem CExtensions.atomic_fields (f.fcomp.corig_name, f.fname)

let rec offset_atomic = function
  | NoOffset -> false
  | Field (f, o) -> atomic_field f || offset_atomic o
  | Index (_, o) -> offset_atomic o

(* The output's functions are visited with CIL's visitor: the kernel's
   table of functions does not know the ones the transformation added. *)
let visit_function v fd = ignore (Cil.visitCilFunction (v :> Cil.cilVisitor) fd)

(* Statements compared physically: a goto names its target by the statement
   itself. *)
module SH = Hashtbl.Make (struct
  type t = stmt

  let equal = ( == )
  let hash (s : stmt) = Hashtbl.hash s.sid
end)

(* The calls of the output, as (caller, callee, arguments). *)
let calls file =
  let out = ref [] in
  List.iter
    (function
      | GFun (fd, _) ->
          visit_function
            (object
               inherit Cil.nopCilVisitor

               method! vinst i =
                 (match i with
                  | Call (_, Var f, args, _) | Local_init (_, ConsInit (f, args, _), _) ->
                      out := (fd, f, args) :: !out
                  | _ -> ());
                 Cil.SkipChildren
            end)
            fd
      | _ -> ())
    file.globals;
  !out

(* The functions a start function reaches by direct calls (Pthread's thread
   functions, on the output), by id. *)
let thread_functions file =
  let all = calls file in
  let callees = Hashtbl.create 16 in
  List.iter (fun ((fd : fundec), f, _) -> Hashtbl.add callees fd.svar.vid f) all;
  let defined = Hashtbl.create 16 in
  List.iter (function GFun (fd, _) -> Hashtbl.replace defined fd.svar.vid () | _ -> ()) file.globals;
  let seen = Hashtbl.create 16 in
  let rec visit (f : varinfo) =
    if (not (Hashtbl.mem seen f.vid)) && Hashtbl.mem defined f.vid then begin
      Hashtbl.replace seen f.vid ();
      List.iter visit (Hashtbl.find_all callees f.vid)
    end
  in
  List.iter
    (fun (_, f, args) -> if Pthread.is_create f then Option.iter visit (Pthread.start_function args))
    all;
  seen

let creates_threads file = List.exists (fun (_, f, _) -> Pthread.is_create f) (calls file)

(* The globals occurring as the host of a left value in [fd]'s body. *)
let hosts (fd : fundec) =
  let acc = Hashtbl.create 16 in
  let v =
    object
      inherit Cil.nopCilVisitor

      method! vlval (h, _) =
        (match h with Var g when g.vglob -> Hashtbl.replace acc g.vid () | _ -> ());
        Cil.DoChildren
    end
  in
  visit_function v fd;
  acc

(* The globals whose address is given to anything (an access through that
   address is not an access with the global as its host). *)
let address_taken file =
  let acc = Hashtbl.create 16 in
  let v =
    object
      inherit Cil.nopCilVisitor

      method! vexpr e =
        (match e.enode with
         | AddrOf (Var g, _) | StartOf (Var g, _) when g.vglob -> Hashtbl.replace acc g.vid ()
         | _ -> ());
        Cil.DoChildren
    end
  in
  List.iter (function GFun (fd, _) -> visit_function v fd | _ -> ()) file.globals;
  acc

(* The globals the program may write while another thread may run: the host
   of a written left value outside [single] (the statements of main that run
   with no other thread, below) and outside the functions of [alone] (those
   only such statements call), or a global whose address is taken. *)
let written file single alone =
  let acc = address_taken file in
  let host = function (Var g, _) when g.vglob -> Hashtbl.replace acc g.vid () | _ -> () in
  let v =
    object
      inherit Cil.nopCilVisitor

      method! vstmt s = if List.memq s single then Cil.SkipChildren else Cil.DoChildren

      method! vinst i =
        (match i with Set (lv, _, _) | Call (Some lv, _, _, _) -> host lv | _ -> ());
        Cil.DoChildren
    end
  in
  List.iter
    (function GFun (fd, _) when not (Hashtbl.mem alone fd.svar.vid) -> visit_function v fd | _ -> ())
    file.globals;
  acc

(* ---- the statements of main that run with no other thread ---- *)

let is_fun_var (f : varinfo) = Ast_types.is_fun f.vtype

(* The direct callees of what [visit] visits, and whether it calls through a
   pointer. *)
let call_info visit =
  let callees = ref [] and indirect = ref false in
  let v =
    object
      inherit Cil.nopCilVisitor

      method! vinst i =
        (match i with
         | Call (_, Var f, _, _) | Local_init (_, ConsInit (f, _, _), _) -> callees := f :: !callees
         | Call (_, Mem _, _, _) -> indirect := true
         | _ -> ());
        Cil.SkipChildren
    end
  in
  visit v;
  (!callees, !indirect)

let defined_functions file =
  let h = Hashtbl.create 16 in
  List.iter (function GFun (fd, _) -> Hashtbl.replace h fd.svar.vid fd | _ -> ()) file.globals;
  h

(* The functions whose address is taken: a call through a pointer may run
   them. *)
let function_addresses file =
  let acc = Hashtbl.create 8 in
  let v =
    object
      inherit Cil.nopCilVisitor

      method! vexpr e =
        (match e.enode with
         | AddrOf (Var f, _) | StartOf (Var f, _) | Lval (Var f, _) when is_fun_var f ->
             Hashtbl.replace acc f.vid ()
         | _ -> ());
        Cil.DoChildren
    end
  in
  List.iter
    (function
      | GFun (fd, _) -> visit_function v fd
      | GVar (g, { init = Some (CInit i) }, _) -> ignore (Cil.visitCilInit v g NoOffset i)
      | _ -> ())
    file.globals;
  acc

(* The defined functions that may create a thread: directly, through a call
   of a defined function that may, or through a call by pointer. *)
let creating file =
  let info = Hashtbl.create 16 in
  List.iter
    (function GFun (fd, _) -> Hashtbl.replace info fd.svar.vid (call_info (fun v -> visit_function v fd)) | _ -> ())
    file.globals;
  let cr = Hashtbl.create 16 in
  let changed = ref true in
  while !changed do
    changed := false;
    Hashtbl.iter
      (fun id (cs, indirect) ->
        if
          (not (Hashtbl.mem cr id))
          && (indirect || List.exists (fun f -> Pthread.is_create f || Hashtbl.mem cr f.vid) cs)
        then begin
          Hashtbl.replace cr id ();
          changed := true
        end)
      info
  done;
  cr

let has_goto (fd : fundec) =
  let found = ref false in
  visit_function
    (object
       inherit Cil.nopCilVisitor

       method! vstmt s =
         (match s.skind with Goto _ -> found := true | _ -> ());
         Cil.DoChildren
    end)
    fd;
  !found

(* The statements of main's top level before the first that may create a
   thread, cut before the first of them that holds the target of a goto from
   elsewhere (a goto in a later statement, or after the cut), to a fixed
   point.  A goto inside the kept statements to a kept target leaves main's
   thread alone; one from a later statement may come after a create. *)
let goto_safe_prefix (main : fundec) may_create =
  let rec before = function [] -> [] | s :: rest -> if may_create s then [] else s :: before rest in
  let inside top =
    let acc = SH.create 16 in
    List.iter
      (fun s ->
        ignore
          (Cil.visitCilStmt
             (object
                inherit Cil.nopCilVisitor

                method! vstmt s' =
                  SH.replace acc s' ();
                  Cil.DoChildren
             end)
             s))
      top;
    acc
  in
  let gotos = ref [] in
  visit_function
    (object
       inherit Cil.nopCilVisitor

       method! vstmt s =
         (match s.skind with Goto (r, _) -> gotos := (s, !r) :: !gotos | _ -> ());
         Cil.DoChildren
    end)
    main;
  let rec cut prefix =
    let kept = inside prefix in
    let entered = SH.create 4 in
    List.iter (fun (g, t) -> if (not (SH.mem kept g)) && SH.mem kept t then SH.replace entered t ()) !gotos;
    if SH.length entered = 0 then prefix
    else
      let holds s = let h = inside [ s ] in SH.fold (fun t () b -> b || SH.mem h t) entered false in
      let rec upto = function [] -> [] | s :: rest -> if holds s then [] else s :: upto rest in
      cut (upto prefix)
  in
  cut (before main.sbody.bstmts)

(* The statements of main's body (its top level) during which main's thread
   is the only thread: those before the first statement that may create a
   thread, and those after a statement that joins the last of the threads
   created so far, up to the next statement that may create one.

   A thread is tracked when it is created by a statement of main's top level
   [pthread_create(&h, ...)] whose handle [h] is a local of main used by that
   call and by top-level [pthread_join(h, ...)] statements alone; a join of
   [h] returns once that thread has ended.  Once a thread is created any
   other way (a create in a nested statement, in another function, or
   through a call by pointer), no later statement counts.  Nothing counts
   when main is called or its address taken (its body would run beside
   threads).  When main contains a goto, only the statements before the
   first that may create a thread count, less those from the first that a
   goto from outside them can enter: a jump back from after a create would
   run them with threads alive, and a statement after a join could be
   entered from where threads still run. *)
let single_threaded file =
  match List.find_map (function GFun (fd, _) when fd.svar.vname = "main" -> Some fd | _ -> None) file.globals with
  | None -> []
  | Some main ->
      let all_calls = calls file in
      if
        List.exists (fun (_, (f : varinfo), _) -> f == main.svar) all_calls
        || Hashtbl.mem (function_addresses file) main.svar.vid
      then []
      else
        let cr = creating file in
        let may_create s =
          let cs, indirect = call_info (fun v -> ignore (Cil.visitCilStmt v s)) in
          indirect || List.exists (fun f -> Pthread.is_create f || Hashtbl.mem cr f.vid) cs
        in
        if has_goto main then goto_safe_prefix main may_create
        else
        let handle e =
          match (Pthread.strip_casts e).enode with
          | AddrOf (Var h, NoOffset) when not h.vglob -> Some h
          | _ -> None
        in
        let joined e = match (Pthread.strip_casts e).enode with Lval (Var h, NoOffset) -> Some h | _ -> None in
        let top_create s =
          match s.skind with
          | Instr (Call (None, Var f, (h :: _ as args), _)) when Pthread.is_create f && List.length args = 4 ->
              handle h
          | _ -> None
        in
        let top_join s =
          match s.skind with
          | Instr (Call (None, Var f, [ h; _ ], _)) when f.vname = Pthread.join && Pthread.is_pthread_function f
            ->
              joined h
          | _ -> None
        in
        let count tbl (v : varinfo) = Option.value ~default:0 (Hashtbl.find_opt tbl v.vid) in
        let bump tbl (v : varinfo) = Hashtbl.replace tbl v.vid (count tbl v + 1) in
        let uses = Hashtbl.create 8 and creates = Hashtbl.create 8 and joins = Hashtbl.create 8 in
        visit_function
          (object
             inherit Cil.nopCilVisitor

             method! vvrbl v =
               bump uses v;
               Cil.SkipChildren
          end)
          main;
        List.iter
          (fun s ->
            Option.iter (bump creates) (top_create s);
            Option.iter (bump joins) (top_join s))
          main.sbody.bstmts;
        let tracked (h : varinfo) = count creates h = 1 && count uses h = 1 + count joins h in
        let creates_everywhere = List.length (List.filter (fun (_, f, _) -> Pthread.is_create f) all_calls) in
        let creates_tracked =
          List.length
            (List.filter (fun s -> match top_create s with Some h -> tracked h | None -> false) main.sbody.bstmts)
        in
        let untracked = ref (creates_everywhere <> creates_tracked) in
        let alone = ref true and pending = ref [] and acc = ref [] in
        List.iter
          (fun s ->
            match (top_create s, top_join s) with
            | Some h, _ when tracked h ->
                alone := false;
                pending := h :: !pending
            | _, Some h when List.memq h !pending ->
                pending := List.filter (fun h' -> h' != h) !pending;
                if !pending = [] && not !untracked then alone := true
            | _ ->
                if may_create s then begin
                  alone := false;
                  untracked := true
                end
                else if !alone then acc := s :: !acc)
          main.sbody.bstmts;
        !acc

(* The defined functions that run only while main's thread is alone: every
   direct call of them is in a statement of [single] or in the body of
   another such function, none has its address taken, none is main, and
   none is reached from a thread's start function; the greatest such set
   among the functions the statements of [single] reach.  Their bodies are
   not instrumented and their accesses count neither as writes nor as
   accesses for the locksets, as those of [single].  A statement of [single]
   creates no thread, directly or through a callee, so neither does one of
   these functions. *)
let alone_functions file single =
  let alone = Hashtbl.create 8 in
  if single <> [] then begin
    let main_vid =
      List.find_map (function GFun (fd, _) when fd.svar.vname = "main" -> Some fd.svar.vid | _ -> None) file.globals
    in
    let defined = defined_functions file in
    let addresses = function_addresses file in
    let threads = thread_functions file in
    let all_calls = calls file in
    (* the direct calls in the statements of [single], by callee *)
    let from_single = Hashtbl.create 8 in
    List.iter
      (fun s ->
        let cs, _ = call_info (fun v -> ignore (Cil.visitCilStmt v s)) in
        List.iter
          (fun (f : varinfo) ->
            Hashtbl.replace from_single f.vid (1 + Option.value ~default:0 (Hashtbl.find_opt from_single f.vid)))
          cs)
      single;
    let candidate (f : varinfo) =
      Hashtbl.mem defined f.vid
      && Some f.vid <> main_vid
      && (not (Hashtbl.mem addresses f.vid))
      && not (Hashtbl.mem threads f.vid)
    in
    (* the candidates reached from [single] by direct calls *)
    let rec reach (f : varinfo) =
      if candidate f && not (Hashtbl.mem alone f.vid) then begin
        Hashtbl.replace alone f.vid ();
        List.iter (fun ((c : fundec), g, _) -> if c.svar.vid = f.vid then reach g) all_calls
      end
    in
    List.iter
      (fun s -> List.iter reach (fst (call_info (fun v -> ignore (Cil.visitCilStmt v s)))))
      single;
    (* drop each whose calls are not all accounted for, to a fixed point *)
    let changed = ref true in
    while !changed do
      changed := false;
      Hashtbl.iter
        (fun id () ->
          let total = List.length (List.filter (fun (_, (g : varinfo), _) -> g.vid = id) all_calls) in
          let ok_calls =
            Option.value ~default:0 (Hashtbl.find_opt from_single id)
            + List.length
                (List.filter
                   (fun ((c : fundec), (g : varinfo), _) -> g.vid = id && Hashtbl.mem alone c.svar.vid)
                   all_calls)
          in
          if total <> ok_calls then begin
            Hashtbl.remove alone id;
            changed := true
          end)
        (Hashtbl.copy alone)
    done
  end;
  alone

(* ---- locksets ---- *)

(* The mutexes a thread holds at a point, [Top] where no execution arrives.
   A mutex is named by the address the program locks it by, a global's part
   at a constant offset; a lock through any other address is not tracked. *)
module SS = Set.Make (String)

type lockset = Top | Held of SS.t

let meet a b = match (a, b) with Top, x | x, Top -> x | Held a, Held b -> Held (SS.inter a b)
let ls_equal a b = match (a, b) with Top, Top -> true | Held a, Held b -> SS.equal a b | _ -> false
let none = Held SS.empty

let rec constant_offset = function
  | NoOffset -> true
  | Field (_, o) -> constant_offset o
  | Index (e, o) -> Cil.isIntegerConstant e && constant_offset o

let mutex_key e =
  match (Pthread.strip_casts e).enode with
  | AddrOf (Var g, off) when g.vglob && constant_offset off ->
      Some (Printf.sprintf "%d%s" g.vid (Format.asprintf "%a" Printer.pp_offset off))
  | _ -> None

let lock_fn = "pthread_mutex_lock"
let unlock_fn = "pthread_mutex_unlock"
let atomic_begin_fn = "__VERIFIER_atomic_begin"
let atomic_end_fn = "__VERIFIER_atomic_end"

(* The pseudo-mutex held inside an atomic region.  A mutex's key starts with
   a variable's id, a digit, so no mutex is named so.  Regions do not nest
   downstream (the consumer's [__VERIFIER_atomic_end] ends whatever region is
   open), so an end removes it however many begins came before. *)
let atomic_key = "atomic"

(* A function of the program whose body the consumer makes one atomic region
   (begin at its entry, end before each return). *)
let is_atomic_function (f : varinfo) =
  String.starts_with ~prefix:"__VERIFIER_atomic_" f.vname
  && f.vname <> atomic_begin_fn && f.vname <> atomic_end_fn

(* The gotos of one function: each statement's position in the order the
   analysis walks a body (CIL's pre-order), the gotos to each target, and
   while walking, the meet of the locksets at the gotos walked so far. *)
type jumps = { pos : int SH.t; into : stmt list SH.t; at : lockset SH.t; seen : unit SH.t }

let no_jumps () = { pos = SH.create 1; into = SH.create 1; at = SH.create 1; seen = SH.create 1 }

let jumps_of (fd : fundec) =
  let j = { pos = SH.create 64; into = SH.create 8; at = SH.create 8; seen = SH.create 8 } in
  let n = ref 0 in
  visit_function
    (object
       inherit Cil.nopCilVisitor

       method! vstmt s =
         SH.replace j.pos s !n;
         incr n;
         (match s.skind with
          | Goto (r, _) -> SH.replace j.into !r (s :: Option.value ~default:[] (SH.find_opt j.into !r))
          | _ -> ());
         Cil.DoChildren
    end)
    fd;
  j

type lenv = {
  record : bool;  (** whether [site] is called *)
  site : varinfo -> lockset -> unit;  (** a global used, with the lockset there *)
  on_call : varinfo -> lockset -> unit;  (** a defined callee, with the lockset at the call *)
  releases : varinfo -> SS.t option;
      (** the mutexes a call of a defined function may leave unlocked;
          [None]: any *)
  defined : (int, fundec) Hashtbl.t;
  skip : stmt -> bool;  (** main's statements that run alone: no sites *)
  mutable jumps : jumps;  (** the gotos of the function being walked *)
  generated : fundec -> bool;
      (** a function the rewriting generated: its atomic regions are not the
          program's *)
  mutable in_generated : bool;  (** whether the function being walked is one *)
}

let globals_used visit =
  let acc = ref [] in
  let v =
    object
      inherit Cil.nopCilVisitor

      method! vlval (h, _) =
        (match h with Var g when g.vglob && not (is_fun_var g) -> acc := g :: !acc | _ -> ());
        Cil.DoChildren
    end
  in
  visit v;
  !acc

let call_effect env ls (f : varinfo) args =
  match ls with
  | Top -> Top
  | Held h ->
      if f.vname = atomic_begin_fn then (if env.in_generated then ls else Held (SS.add atomic_key h))
      else if f.vname = atomic_end_fn then Held (SS.remove atomic_key h)
      else if Pthread.is_pthread_function f then
        if f.vname = lock_fn then
          match List.map mutex_key args with Some k :: _ -> Held (SS.add k h) | _ -> ls
        else if f.vname = unlock_fn then
          match List.map mutex_key args with Some k :: _ -> Held (SS.remove k h) | _ -> none
        else if f.vname = Pthread.exit_ then Top
        else ls
      else if Hashtbl.mem env.defined f.vid then begin
        env.on_call f ls;
        match env.releases f with None -> none | Some r -> Held (SS.diff h r)
      end
      else ls

let instr_effect env ls = function
  | Call (_, Var f, args, _) | Local_init (_, ConsInit (f, args, _), _) -> call_effect env ls f args
  | Call (_, Mem _, _, _) -> ( match ls with Top -> Top | Held _ -> none)
  | _ -> ls

(* A goto [g] to [target] walked with [ls]. *)
let rec jumped env g target ls =
  let j = env.jumps in
  SH.replace j.seen g ();
  SH.replace j.at target (meet ls (Option.value ~default:Top (SH.find_opt j.at target)))

(* Every global of [s] a site with no mutex held, and every callee called
   with none: for the statements this analysis does not follow. *)
and opaque env s =
  if env.record && not (env.skip s) then
    List.iter (fun g -> env.site g none) (globals_used (fun v -> ignore (Cil.visitCilStmt v s)));
  let cs, _ = call_info (fun v -> ignore (Cil.visitCilStmt v s)) in
  List.iter (fun (f : varinfo) -> if Hashtbl.mem env.defined f.vid then env.on_call f none) cs;
  ignore
    (Cil.visitCilStmt
       (object
          inherit Cil.nopCilVisitor

          method! vstmt s' =
            (match s'.skind with Goto (r, _) -> jumped env s' !r none | _ -> ());
            Cil.DoChildren
       end)
       s);
  none

(* The lockset at the target of a goto: the meet of the locksets at the
   gotos to it, when all of them come before it in the walk's order and have
   been walked; otherwise (a goto back, or one not walked) no mutex.  The
   walk follows CIL's pre-order, so a goto before its target is walked
   before it on each pass over the enclosing body, and the meet over all
   passes is below the last pass's. *)
and entered_by_goto env s =
  let j = env.jumps in
  match SH.find_opt j.into s with
  | None | Some [] -> Top
  | Some gotos ->
      let before g =
        match (SH.find_opt j.pos g, SH.find_opt j.pos s) with
        | Some pg, Some ps -> pg < ps && SH.mem j.seen g
        | _ -> false
      in
      if List.for_all before gotos then Option.value ~default:Top (SH.find_opt j.at s) else none

(* The lockset after [s] entered with [ls], a must-analysis: a mutex is in
   the set only when every path to the point locked it and has not unlocked
   it since.  A statement a goto targets meets the locksets at its gotos
   when they all come before it (CIL writes && and || as forward gotos, which
   would otherwise end every region and every lock at each condition), and
   starts with no mutex when a goto comes back to it; one with a case label
   meets the lockset of its switch. *)
and walk env ~switch_in ~brk ~cont ls s =
  let ls =
    if List.exists (function Case _ | Default _ -> true | _ -> false) s.labels then
      match switch_in with Some e -> meet ls e | None -> none
    else ls
  in
  let ls = if SH.mem env.jumps.into s then meet ls (entered_by_goto env s) else ls in
  let sites visit =
    if env.record && not (env.skip s) then List.iter (fun g -> env.site g ls) (globals_used visit)
  in
  let exp_sites e = sites (fun v -> ignore (Cil.visitCilExpr v e)) in
  let block ?(switch_in = switch_in) ?(brk = brk) ?(cont = cont) env ls b =
    List.fold_left (fun ls s -> walk env ~switch_in ~brk ~cont ls s) ls b.bstmts
  in
  match s.skind with
  | Instr i ->
      sites (fun v -> ignore (Cil.visitCilInstr v i));
      instr_effect env ls i
  | Return (eo, _) ->
      Option.iter exp_sites eo;
      Top
  | Goto (r, _) ->
      jumped env s !r ls;
      Top
  | Break _ ->
      brk := ls :: !brk;
      Top
  | Continue _ ->
      cont := ls :: !cont;
      Top
  | If (c, b1, b2, _) ->
      exp_sites c;
      (* the then branch first, in the order of the positions: a goto CIL
         writes for && or || jumps from it into the else branch, and must be
         walked before its target (OCaml evaluates arguments right to left) *)
      let l1 = block env ls b1 in
      let l2 = block env ls b2 in
      meet l1 l2
  | Switch (c, b, cases, _) ->
      exp_sites c;
      let brk' = ref [] in
      let out = block ~switch_in:(Some ls) ~brk:brk' env ls b in
      let has_default =
        List.exists (fun c -> List.exists (function Default _ -> true | _ -> false) c.labels) cases
      in
      List.fold_left meet out (if has_default then !brk' else ls :: !brk')
  | Loop (_, b, _, _, _) ->
      (* the head's lockset is the greatest fixed point below the entry's;
         the calls seen on the way have locksets that contain the final ones,
         so their meet is the final one *)
      let quiet = { env with record = false } in
      let rec fix head =
        let brk' = ref [] and cont' = ref [] in
        let out = block ~switch_in:None ~brk:brk' ~cont:cont' quiet head b in
        let head' = List.fold_left meet ls (out :: !cont') in
        if ls_equal head' head then head else fix head'
      in
      let head = fix ls in
      let brk' = ref [] and cont' = ref [] in
      ignore (block ~switch_in:None ~brk:brk' ~cont:cont' env head b);
      List.fold_left meet Top !brk'
  | Block b -> block env ls b
  | UnspecifiedSequence l -> List.fold_left (fun ls (s', _, _, _, _) -> walk env ~switch_in ~brk ~cont ls s') ls l
  | Throw _ | TryCatch _ | TryFinally _ | TryExcept _ -> opaque env s

(* A function the consumer makes one region starts inside it. *)
let walk_function env ls (fd : fundec) =
  env.jumps <- jumps_of fd;
  env.in_generated <- env.generated fd;
  let ls =
    match ls with
    | Held h when is_atomic_function fd.svar -> Held (SS.add atomic_key h)
    | _ -> ls
  in
  ignore
    (List.fold_left (fun ls s -> walk env ~switch_in:None ~brk:(ref []) ~cont:(ref []) ls s) ls fd.sbody.bstmts)

(* The mutexes a call of each defined function may unlock, directly or in a
   callee; [None]: any mutex (an unlock by an untracked address, or a call
   by pointer).  An atomic region's end, and the return of a function the
   consumer makes one region, unlock the region's pseudo-mutex. *)
let releases_of defined =
  let direct = Hashtbl.create 16 in
  Hashtbl.iter
    (fun id fd ->
      let keys = ref (Some (if is_atomic_function fd.svar then SS.singleton atomic_key else SS.empty))
      and callees = ref [] in
      visit_function
        (object
           inherit Cil.nopCilVisitor

           method! vinst i =
             (match i with
              | Call (_, Var f, _, _) when f.vname = atomic_end_fn ->
                  keys := Option.map (SS.add atomic_key) !keys
              | Call (_, Var f, args, _) when Pthread.is_pthread_function f && f.vname = unlock_fn -> (
                  match (List.map mutex_key args, !keys) with
                  | Some k :: _, Some ks -> keys := Some (SS.add k ks)
                  | _ -> keys := None)
              | Call (_, Var f, _, _) | Local_init (_, ConsInit (f, _, _), _) ->
                  if Hashtbl.mem defined f.vid then callees := f.vid :: !callees
              | Call (_, Mem _, _, _) -> keys := None
              | _ -> ());
             Cil.SkipChildren
        end)
        fd;
      Hashtbl.replace direct id (!keys, !callees))
    defined;
  let rel = Hashtbl.create 16 in
  Hashtbl.iter (fun id (k, _) -> Hashtbl.replace rel id k) direct;
  let union a b = match (a, b) with Some a, Some b -> Some (SS.union a b) | _ -> None in
  let eq a b = match (a, b) with Some a, Some b -> SS.equal a b | None, None -> true | _ -> false in
  let changed = ref true in
  while !changed do
    changed := false;
    Hashtbl.iter
      (fun id (_, callees) ->
        let cur = Hashtbl.find rel id in
        let next = List.fold_left (fun acc c -> union acc (Hashtbl.find rel c)) cur callees in
        if not (eq cur next) then begin
          Hashtbl.replace rel id next;
          changed := true
        end)
      direct
  done;
  fun (f : varinfo) -> Option.value ~default:None (Hashtbl.find_opt rel f.vid)

(* The globals every access to which, by a thread while another thread may
   run, is made holding one mutex, the same for all: no two threads can then
   have accesses to it next at once, since both would hold that mutex.  An
   access inside an atomic region holds the region's pseudo-mutex, and one
   outside holds none; a global every access to which holds it has atomic
   accesses alone, and a race needs one access that is not atomic.  A
   global accessed inside regions by some threads and outside them by others
   holds no common mutex and stays shared.  Only the program's regions count:
   the rewriting brackets its own multi-byte load and store helpers as
   regions so that each is one step, but the program's access they stand for
   was not atomic, and two threads' plain stores through one pointer would
   otherwise look protected (a region a helper opens holds nothing; the end
   it closes with still ends any region open downstream).  The statements of [single] and
   the bodies of the functions of [alone] do not count, and a global whose
   address is taken is never protected (an access through the address has
   another host).

   A function starts with the meet of the locksets at its calls; main, the
   start functions of threads, the functions whose address is taken and the
   functions never called start with none.  The entries descend from the top
   to the greatest fixed point, and a last pass reads the sites. *)
let protected_globals ctx file single alone =
  let defined = defined_functions file in
  let all_calls = calls file in
  let roots = function_addresses file in
  List.iter
    (fun (_, f, args) ->
      if Pthread.is_create f then
        Option.iter (fun (s : varinfo) -> Hashtbl.replace roots s.vid ()) (Pthread.start_function args))
    all_calls;
  Hashtbl.iter (fun _ (fd : fundec) -> if fd.svar.vname = "main" then Hashtbl.replace roots fd.svar.vid ()) defined;
  let called = Hashtbl.create 16 in
  List.iter (fun (_, (f : varinfo), _) -> Hashtbl.replace called f.vid ()) all_calls;
  let starts_empty id = Hashtbl.mem roots id || not (Hashtbl.mem called id) in
  let releases = releases_of defined in
  let entry = Hashtbl.create 16 in
  Hashtbl.iter (fun id _ -> Hashtbl.replace entry id (if starts_empty id then none else Top)) defined;
  let skip s = List.memq s single in
  let generated fd = not (program_function ctx fd) in
  let changed = ref true in
  while !changed do
    changed := false;
    let contrib = Hashtbl.create 16 in
    let on_call (f : varinfo) ls =
      Hashtbl.replace contrib f.vid (meet ls (Option.value ~default:Top (Hashtbl.find_opt contrib f.vid)))
    in
    let env = { record = false; site = (fun _ _ -> ()); on_call; releases; defined; skip; jumps = no_jumps (); generated; in_generated = false } in
    Hashtbl.iter (fun id fd -> walk_function env (Hashtbl.find entry id) fd) defined;
    List.iter
      (fun (id, cur) ->
        let next = if starts_empty id then none else Option.value ~default:Top (Hashtbl.find_opt contrib id) in
        if not (ls_equal cur next) then begin
          Hashtbl.replace entry id next;
          changed := true
        end)
      (Hashtbl.fold (fun id cur acc -> (id, cur) :: acc) entry [])
  done;
  let at = Hashtbl.create 16 in
  let site (g : varinfo) ls =
    Hashtbl.replace at g.vid (meet ls (Option.value ~default:Top (Hashtbl.find_opt at g.vid)))
  in
  let env = { record = true; site; on_call = (fun _ _ -> ()); releases; defined; skip; jumps = no_jumps (); generated; in_generated = false } in
  Hashtbl.iter (fun id fd -> if not (Hashtbl.mem alone id) then walk_function env (Hashtbl.find entry id) fd) defined;
  let addr = address_taken file in
  fun (g : varinfo) ->
    (not (Hashtbl.mem addr g.vid))
    && match Hashtbl.find_opt at g.vid with Some (Held h) -> not (SS.is_empty h) | Some Top | None -> true

let shared_globals (ctx : Transform.ctx) file single alone =
  let candidate = Hashtbl.create 16 in
  List.iter
    (function
      | GVar (v, _, _) when not (Ast_types.is_fun v.vtype) -> (
          match role ctx v with
          | None | Some ("program" | "index") -> Hashtbl.replace candidate v.vid (v, false)
          | Some _ -> ())
      | _ -> ())
    file.globals;
  Hashtbl.iter
    (fun _ (info : Transform.region_info) -> Hashtbl.replace candidate info.arr.vid (info.arr, info.byte))
    ctx.infos;
  Hashtbl.iter (fun _ (c, _) -> Hashtbl.replace candidate c.vid (c, false)) ctx.scalar_cells;
  (* the library's types (Pthread.opaque_comps, which visits the program
     through the kernel's table) *)
  let opaque = Hashtbl.create 8 in
  let rec reach t =
    match t.tnode with
    | TNamed ti -> reach ti.ttype
    | TArray (t', _) | TPtr t' -> reach t'
    | TComp ci ->
        if not (Hashtbl.mem opaque ci.ckey) then begin
          Hashtbl.add opaque ci.ckey ci;
          Option.iter (List.iter (fun f -> reach f.ftype)) ci.cfields
        end
    | _ -> ()
  in
  List.iter
    (function GType (ti, _) when Pthread.is_pthread_name ti.tname -> reach ti.ttype | _ -> ())
    file.globals;
  let by_threads = Hashtbl.create 16 in
  let thread_fns = thread_functions file in
  List.iter
    (function
      | GFun (fd, _) when Hashtbl.mem thread_fns fd.svar.vid ->
          Hashtbl.iter (fun k () -> Hashtbl.replace by_threads k ()) (hosts fd)
      | _ -> ())
    file.globals;
  let wr = written file single alone in
  let protected = protected_globals ctx file single alone in
  let shared = Hashtbl.create 16 in
  Hashtbl.iter
    (fun id (v, byte) ->
      if
        Hashtbl.mem by_threads id && Hashtbl.mem wr id
        && (not (protected v))
        && (not (Pthread.is_pthread_type v.vtype))
        && (not (Pthread.holds_opaque opaque v.vtype))
        && not (Hashtbl.mem CExtensions.atomic_globals v.vname)
      then begin
        if byte then unsupported "the byte region %s is shared between threads" v.vname;
        Hashtbl.replace shared id v
      end)
    candidate;
  shared

(* ---- shadows ---- *)

let rec shadow_type st t =
  match Ast_types.unroll_node t with
  | TInt _ | TEnum _ | TFloat _ | TPtr _ -> ity
  | TArray (t', len) ->
      if len = None then unsupported "a shared array without a length";
      Cil_const.mk_tarray (shadow_type st t') (Option.map Cil.copy_exp len)
  | TComp ci when ci.cstruct -> Cil_const.mk_tcomp (shadow_comp st ci)
  | TComp ci -> unsupported "the union %s in a shared location" ci.cname
  | _ -> unsupported "a shared location of type %s" (Format.asprintf "%a" Printer.pp_typ t)

(* The shadow structure of [ci]: a member per member that is not a bit-field,
   one per maximal sequence of adjacent bit-fields of non-zero width (named
   after its first), none for a zero-width bit-field. *)
and shadow_comp st ci =
  match Hashtbl.find_opt st.comps ci.ckey with
  | Some c -> c
  | None ->
      let members = Option.value ~default:[] ci.cfields in
      let rec groups prev = function
        | [] -> []
        | f :: rest -> (
            match f.fbitfield with
            | Some 0 -> groups None rest
            | Some _ -> (
                match prev with
                | Some first -> (f, first) :: groups prev rest
                | None -> (f, f.fname) :: groups (Some f.fname) rest)
            | None -> (f, f.fname) :: groups None rest)
      in
      let owner = groups None members in
      let shadow_members =
        List.filter_map
          (fun ((f : fieldinfo), first) ->
            if first <> f.fname then None
            else
              let t = if f.fbitfield <> None then ity else shadow_type st f.ftype in
              Some (f.fname, t, None, None, [], loc0))
          owner
      in
      let c =
        Cil_const.mkCompInfo true (fresh st ("__p2a_dr_" ^ ci.cname)) (fun _ -> Some shadow_members) []
      in
      Hashtbl.replace st.comps ci.ckey c;
      st.new_comps <- c :: st.new_comps;
      let by_name = Option.value ~default:[] c.cfields in
      List.iter
        (fun ((f : fieldinfo), first) ->
          match List.find_opt (fun (g : fieldinfo) -> g.fname = first) by_name with
          | Some g -> Hashtbl.replace st.fields (ci.ckey, f.fname) g
          | None -> ())
        owner;
      c

let shadow_var st (g : varinfo) =
  match Hashtbl.find_opt st.shadows g.vid with
  | Some s -> s
  | None ->
      let s = Cil.makeGlobalVar (fresh st ("__p2a_dr_" ^ g.vname)) (shadow_type st g.vtype) in
      Hashtbl.replace st.ctx.roles s.vid "shadow";
      Hashtbl.replace st.shadows g.vid s;
      st.new_vars <- s :: st.new_vars;
      s

let rec shadow_offset st = function
  | NoOffset -> NoOffset
  | Index (e, o) -> Index (Cil.copy_exp e, shadow_offset st o)
  | Field (f, o) -> (
      ignore (shadow_comp st f.fcomp);
      match Hashtbl.find_opt st.fields (f.fcomp.ckey, f.fname) with
      | Some g -> Field (g, if f.fbitfield <> None then NoOffset else shadow_offset st o)
      | None -> unsupported "the member %s has no location" f.fname)

let shadow_lval st (g, off) = (Var (shadow_var st g), shadow_offset st off)

(* [op] applied to every leaf of the shadow left value [slv], the elements of
   an array through a loop on a new local of [fd]. *)
let rec each_leaf fd slv op =
  match Ast_types.unroll_node (Cil.typeOfLval slv) with
  | TComp ci ->
      List.concat_map
        (fun f -> each_leaf fd (Cil.addOffsetLval (Field (f, NoOffset)) slv) op)
        (Option.value ~default:[] ci.cfields)
  | TArray (_, len) ->
      let k = Cil.makeTempVar fd ~name:"__p2a_dr_k" ity in
      Cil.mkForIncr ~iter:k ~first:(iconst 0) ~stopat:(iconst (Cil.lenOfArray len)) ~incr:(iconst 1)
        ~body:(each_leaf fd (Cil.addOffsetLval (Index (Cil.evar k, NoOffset)) slv) op)
        ()
  | _ -> op slv

(* ---- accesses ---- *)

(* A structure copied whole that has an _Atomic member would be a
   non-atomic access to an atomic object, whose location is otherwise never
   marked. *)
let rec holds_atomic_member t =
  match Ast_types.unroll_node t with
  | TArray (t', _) -> holds_atomic_member t'
  | TComp ci ->
      List.exists
        (fun f -> atomic_field f || holds_atomic_member f.ftype)
        (Option.value ~default:[] ci.cfields)
  | _ -> false

(* The accesses to shared locations of an expression (reads) and of a left
   value written ([lval_write]), in evaluation order; an access to an
   _Atomic member is atomic and left out. *)
let rec exp_reads st acc e =
  match e.enode with
  | Lval lv -> lval_read st acc lv
  | AddrOf lv | StartOf lv -> lval_inner st acc lv
  | UnOp (_, a, _) | CastE (_, a) -> exp_reads st acc a
  | BinOp (_, a, b, _) -> exp_reads st (exp_reads st acc a) b
  | _ -> acc

and lval_inner st acc (h, off) =
  let acc = match h with Mem e -> exp_reads st acc e | Var _ -> acc in
  offset_reads st acc off

and offset_reads st acc = function
  | NoOffset -> acc
  | Field (_, o) -> offset_reads st acc o
  | Index (e, o) -> offset_reads st (exp_reads st acc e) o

and lval_read st acc lv = access st (lval_inner st acc lv) lv Rd

and access st acc ((h, off) as lv) kind =
  match h with
  | Var g when Hashtbl.mem st.shared g.vid && not (offset_atomic off) ->
      if holds_atomic_member (Cil.typeOfLval lv) then
        unsupported "a copy of a structure with an _Atomic member";
      ((g, off), kind) :: acc
  | _ -> acc

let lval_write st acc lv = access st (lval_inner st acc lv) lv Wr

let rec init_reads st acc = function
  | SingleInit e -> exp_reads st acc e
  | CompoundInit (_, l) -> List.fold_left (fun acc (_, i) -> init_reads st acc i) acc l

let marker st =
  match st.marker with
  | Some m -> m
  | None ->
      let t = Cil_const.mk_tfun Cil_const.voidType (Some []) false in
      let m = Cil.makeGlobalVar "reach_error" t in
      Cil.setFormalsDecl m t;
      Hashtbl.replace st.ctx.roles m.vid "marker";
      st.marker <- Some m;
      m

let error st = stmt (Call (None, Var (marker st), [], loc0))
let set lv e = stmt (Set (lv, e, loc0))
let lv_exp lv = mk (Lval lv)
let bin op a b = mk (BinOp (op, a, b, ity))

let check st fd ((g, off), kind) =
  each_leaf fd (shadow_lval st (g, off)) (fun s ->
      let c = match kind with Wr -> bin Ne (lv_exp s) (iconst 0) | Rd -> bin Eq (lv_exp s) minus_one in
      [ if_stmt c [ error st ] [] ])

let mark st fd ((g, off), kind) =
  each_leaf fd (shadow_lval st (g, off)) (fun s ->
      match kind with
      | Wr -> [ set s minus_one ]
      | Rd -> [ if_stmt (bin Ne (lv_exp s) minus_one) [ set s (bin PlusA (lv_exp s) (iconst 1)) ] [] ])

let unmark st fd ((g, off), kind) =
  each_leaf fd (shadow_lval st (g, off)) (fun s ->
      match kind with
      | Wr -> [ set s (iconst 0) ]
      | Rd -> [ if_stmt (bin Gt (lv_exp s) (iconst 0)) [ set s (bin MinusA (lv_exp s) (iconst 1)) ] [] ])

let reads_first accs =
  List.filter (fun (_, k) -> k = Rd) accs @ List.filter (fun (_, k) -> k = Wr) accs

let begin_call st = stmt (Call (None, Var st.begin_, [], loc0))
let end_call st = stmt (Call (None, Var st.end_, [], loc0))
let region st ss = (begin_call st :: ss) @ [ end_call st ]

(* The two regions of rule DR around [body], for the accesses [accs]
   (evaluation order). *)
let dr st fd accs body =
  if accs = [] then body
  else
    let accs = reads_first (List.rev accs) in
    region st (List.concat_map (check st fd) accs @ List.concat_map (mark st fd) accs)
    @ region st (List.concat_map (unmark st fd) accs @ body)

(* An expression with shared reads into a new temporary, by an instruction
   that rule DR guards: (statements, the temporary's value). *)
let hoist st fd e =
  match exp_reads st [] e with
  | [] -> ([], e)
  | accs ->
      let t = Cil.makeTempVar fd ~name:"__p2a_dr_v" (Cil.typeOf e) in
      (dr st fd accs [ set (Cil.var t) e ], Cil.evar t)

(* ---- the models ---- *)

let rec model_instrs f ss =
  List.iter
    (fun s ->
      match s.skind with
      | Instr i -> f s i
      | If (_, b1, b2, _) -> model_instrs f b1.bstmts; model_instrs f b2.bstmts
      | Loop (_, b, _, _, _) | Block b | Switch (_, b, _, _) -> model_instrs f b.bstmts
      | _ -> ())
    ss

let model_accesses st fd =
  let any = ref false in
  model_instrs
    (fun _ i ->
      match i with
      | Set (lv, e, _) -> if lval_write st (exp_reads st [] e) lv <> [] then any := true
      | _ -> ())
    fd.sbody.bstmts;
  !any

(* [fd] given the mode parameter of the header: each instruction that
   accesses shared memory checks (0), marks (1) or unmarks (2) its accesses,
   and runs unless it writes a global; in mode 3 it runs. *)
let instrument_model st fd =
  let rec conditions ss =
    List.iter
      (fun s ->
        match s.skind with
        | If (c, b1, b2, _) ->
            if exp_reads st [] c <> [] then
              unsupported "the model %s reads shared memory in a condition" fd.svar.vname;
            conditions b1.bstmts; conditions b2.bstmts
        | Switch (c, b, _, _) ->
            if exp_reads st [] c <> [] then
              unsupported "the model %s reads shared memory in a condition" fd.svar.vname;
            conditions b.bstmts
        | Return (Some e, _) when exp_reads st [] e <> [] ->
            unsupported "the model %s returns a value read from shared memory" fd.svar.vname
        | Loop (_, b, _, _, _) | Block b -> conditions b.bstmts
        | _ -> ())
      ss
  in
  conditions fd.sbody.bstmts;
  let mode = Cil.makeFormalVar fd ~where:"$" (fresh st "p2a_dr_mode") ity in
  Hashtbl.replace st.ctx.roles mode.vid "generated";
  Cil.unsafeSetFormalsDecl fd.svar fd.sformals;
  model_instrs
    (fun s i ->
      match i with
      | Call (_, Var f, _, _) when f == st.begin_ || f == st.end_ -> ()
      | Call _ -> unsupported "the model %s calls a function" fd.svar.vname
      | Local_init _ -> unsupported "the model %s declares a local with a value" fd.svar.vname
      | Set (lv, e, _) ->
          let accs = reads_first (List.rev (lval_write st (exp_reads st [] e) lv)) in
          if accs <> [] then begin
            let writes_global = match lv with Var g, _ -> g.vglob | _ -> true in
            let run = if writes_global then [] else [ stmt i ] in
            let is k = bin Eq (Cil.evar mode) (iconst k) in
            let body ops = List.concat_map (ops st fd) accs @ run in
            s.skind <-
              If
                ( is 0, Cil.mkBlock (body check),
                  Cil.mkBlock
                    [ if_stmt (is 1) (body mark)
                        [ if_stmt (is 2) (body unmark) [ stmt i ] ] ],
                  loc0 )
          end
      | _ -> ())
    fd.sbody.bstmts

(* ---- the program's functions ---- *)

(* The statements an instruction of [fd] becomes; [None] when it accesses no
   shared location. *)
let instr st fd i =
  match i with
  | Set (lv, e, _) -> (
      match lval_write st (exp_reads st [] e) lv with [] -> None | accs -> Some (dr st fd accs [ stmt i ]))
  | Call (lvo, callee, args, loc) ->
      let pre, args =
        List.fold_left
          (fun (pre, args) a ->
            let p, a = hoist st fd a in
            (pre @ p, args @ [ a ]))
          ([], []) args
      in
      (* the result written through a temporary, by a guarded instruction *)
      let lvo, post =
        match lvo with
        | Some lv when lval_write st [] lv <> [] ->
            let t = Cil.makeTempVar fd ~name:"__p2a_dr_r" (Cil.typeOfLval lv) in
            (Some (Cil.var t), dr st fd (lval_write st [] lv) [ set lv (Cil.evar t) ])
        | lvo -> (lvo, [])
      in
      let model = match callee with Var f -> Hashtbl.mem st.models f.vid | Mem _ -> false in
      if pre = [] && post = [] && not model then None
      else
        let call =
          if model then
            let with_mode r k = stmt (Call (r, callee, args @ [ iconst k ], loc)) in
            region st [ with_mode None 0; with_mode None 1 ] @ region st [ with_mode None 2; with_mode lvo 3 ]
          else [ stmt (Call (lvo, callee, args, loc)) ]
        in
        Some (pre @ call @ post)
  | _ -> None

(* The statements before a statement of [fd] that reads shared memory in its
   condition or returned value, and the expression it reads it from. *)
let guard st fd e = hoist st fd e

(* A model called by an uninstrumented statement runs (mode 3). *)
let run_mode st =
  object
    inherit Cil.nopCilVisitor

    method! vinst = function
      | Call (r, (Var f as callee), args, loc) when Hashtbl.mem st.models f.vid ->
          Cil.ChangeTo [ Call (r, callee, args @ [ iconst 3 ], loc) ]
      | Local_init (_, ConsInit (f, _, _), _) when Hashtbl.mem st.models f.vid ->
          unsupported "a local initialised by the model %s" f.vname
      | _ -> Cil.SkipChildren
  end

let rec stmts st fd ss = List.concat_map (statement st fd) ss

and statement st fd s =
  let replace ss = s.skind <- Block (Cil.mkBlock ss); [ s ] in
  if List.memq s st.single then begin
    (* no other thread runs beside it: no access of it can be in a race *)
    ignore (Cil.visitCilStmt (run_mode st) s);
    [ s ]
  end
  else
  match s.skind with
  | Instr (Local_init (v, init, loc)) -> (
      let pre, init =
        match init with
        | AssignInit i ->
            let pre = ref [] in
            let rec go = function
              | SingleInit e ->
                  let p, e = hoist st fd e in
                  pre := !pre @ p;
                  SingleInit e
              | CompoundInit (t, l) -> CompoundInit (t, List.map (fun (o, i) -> (o, go i)) l)
            in
            let i = go i in
            (!pre, AssignInit i)
        | ConsInit (f, args, k) ->
            if Hashtbl.mem st.models f.vid then
              unsupported "a local initialised by the model %s" f.vname;
            let pre, args =
              List.fold_left
                (fun (pre, args) a ->
                  let p, a = hoist st fd a in
                  (pre @ p, args @ [ a ]))
                ([], []) args
            in
            (pre, ConsInit (f, args, k))
      in
      match pre with
      | [] -> [ s ]
      | first :: _ ->
          (* the local is declared where it was: the statements go before it,
             and so do its labels *)
          if List.exists (function Case _ | Default _ -> true | _ -> false) s.labels then
            unsupported "a declaration with a case label reads shared memory";
          first.labels <- s.labels;
          s.labels <- [];
          s.skind <- Instr (Local_init (v, init, loc));
          pre @ [ s ])
  | Instr i -> ( match instr st fd i with None -> [ s ] | Some ss -> replace ss)
  | If (c, b1, b2, loc) ->
      b1.bstmts <- stmts st fd b1.bstmts;
      b2.bstmts <- stmts st fd b2.bstmts;
      let pre, c = guard st fd c in
      if pre = [] then [ s ]
      else replace (pre @ [ Cil.mkStmt ~valid_sid:true (If (c, b1, b2, loc)) ])
  | Switch (c, b, cases, loc) ->
      b.bstmts <- stmts st fd b.bstmts;
      let pre, c = guard st fd c in
      if pre = [] then [ s ]
      else replace (pre @ [ Cil.mkStmt ~valid_sid:true (Switch (c, b, cases, loc)) ])
  | Return (Some e, loc) ->
      let pre, e = guard st fd e in
      if pre = [] then [ s ] else replace (pre @ [ Cil.mkStmt ~valid_sid:true (Return (Some e, loc)) ])
  | Loop (a, b, l, c, br) ->
      b.bstmts <- stmts st fd b.bstmts;
      ignore (a, l, c, br);
      [ s ]
  | Block b ->
      b.bstmts <- stmts st fd b.bstmts;
      [ s ]
  | UnspecifiedSequence l ->
      (* each statement is rewritten in place; only a declaration would need
         statements before it *)
      List.iter
        (fun (s', _, _, _, _) ->
          match statement st fd s' with
          | [ s'' ] when s'' == s' -> ()
          | _ -> unsupported "a declaration inside an unspecified sequence reads shared memory")
        l;
      [ s ]
  | _ -> [ s ]

(* ---- the pass ---- *)

let find_function file name =
  List.find_map
    (function
      | GFun (fd, _) when fd.svar.vname = name -> Some fd.svar
      | GFunDecl (_, vi, _) when vi.vname = name -> Some vi
      | _ -> None)
    file.globals

let declare file name =
  match find_function file name with
  | Some vi -> (vi, [])
  | None ->
      let t = Cil_const.mk_tfun Cil_const.voidType (Some []) false in
      let vi = Cil.makeGlobalVar name t in
      Cil.setFormalsDecl vi t;
      (vi, [ GFunDecl (Cil.empty_funspec (), vi, loc0) ])

let run (ctx : Transform.ctx) =
  let file = Ast.get () in
  Transform.rename_input_error_events ctx file;
  if creates_threads file then begin
    if !CExtensions.atomic_in_memory then
      unsupported "an _Atomic object whose address is taken (it would live in a region)";
    let single = single_threaded file in
    let alone = alone_functions file single in
    let shared = shared_globals ctx file single alone in
    if Hashtbl.length shared > 0 then begin
      let begin_, d1 = declare file "__VERIFIER_atomic_begin" in
      let end_, d2 = declare file "__VERIFIER_atomic_end" in
      let st =
        { ctx; shared; shadows = Hashtbl.create 16; comps = Hashtbl.create 8; fields = Hashtbl.create 16;
          new_comps = []; new_vars = []; models = Hashtbl.create 4; single; marker = None; begin_; end_ }
      in
      let model_fns = Hashtbl.create 8 in
      Hashtbl.iter (fun k f -> if k <> "atexit" then Hashtbl.replace model_fns f.vid ()) ctx.fns;
      List.iter
        (function
          | GFun (fd, _) when Hashtbl.mem model_fns fd.svar.vid && model_accesses st fd ->
              instrument_model st fd;
              Hashtbl.replace st.models fd.svar.vid fd.svar
          | _ -> ())
        file.globals;
      (* a model called from a generated function runs (mode 3) *)
      let run_mode = run_mode st in
      List.iter
        (function
          | GFun (fd, _) when program_function ctx fd && Hashtbl.mem alone fd.svar.vid ->
              (* it runs while main's thread is alone: no access of it can be
                 in a race *)
              visit_function run_mode fd
          | GFun (fd, _) when program_function ctx fd ->
              fd.sbody.bstmts <- stmts st fd fd.sbody.bstmts
          | GFun (fd, _) when not (Hashtbl.mem st.models fd.svar.vid) ->
              visit_function run_mode fd
          | _ -> ())
        file.globals;
      let tags = List.rev_map (fun c -> GCompTag (c, loc0)) st.new_comps in
      let vars = List.rev_map (fun v -> GVar (v, { init = None }, loc0)) st.new_vars in
      let decls =
        d1 @ d2
        @ match st.marker with Some m -> [ GFunDecl (Cil.empty_funspec (), m, loc0) ] | None -> []
      in
      (* the shadow structures after the program's last type definition, the
         rest before its first function *)
      let is_type = function
        | GType _ | GCompTag _ | GCompTagDecl _ | GEnumTag _ | GEnumTagDecl _ -> true
        | _ -> false
      in
      let last =
        List.fold_left (fun (i, l) g -> (i + 1, if is_type g then i else l)) (0, -1) file.globals |> snd
      in
      let globals =
        if last < 0 then tags @ file.globals
        else List.concat (List.mapi (fun i g -> if i = last then g :: tags else [ g ]) file.globals)
      in
      let rec insert = function
        | (GFun _ as g) :: rest -> vars @ decls @ (g :: rest)
        | g :: rest -> g :: insert rest
        | [] -> vars @ decls
      in
      file.globals <- insert globals;
      ctx.race_marker <- st.marker;
      Fragment.mark_ast_changed ()
    end
  end
