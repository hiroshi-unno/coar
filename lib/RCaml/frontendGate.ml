(* RCaml and EffCaml update the process-wide LogicOld datatype and function
   environments while translating an OCaml program.  RCaml also reads its
   Cgen instance's per-program metadata until the corresponding solve has
   finished.  Keep that whole operation indivisible across both frontends and
   across different solver-functor instances.

   The gate must survive a fork taken while it is held.  A constraint solver
   called under the gate races forked copies of this process, and a copy that
   wins such a race takes the run over: it returns through [protect] in the
   child and prints the answers there.  OCaml 5's [Mutex] is an
   error-checking POSIX mutex whose owner is the locking thread's kernel id,
   which the child does not carry, so the child's [Mutex.unlock] fails with
   EPERM; [Mutex.protect] then raised [Fun.Finally_raised] after the answers
   had been printed, and the run exited 1 with the right verdicts on stdout.
   A [Mutex.lock] in the child would likewise wait forever on a mutex no
   thread of the child can release.

   Contract of [protect f]: runs [f ()] and returns its result or re-raises
   its exception unchanged.  Within one process at most one [protect] body
   runs at a time, across threads and domains.  A forked child starts with
   exactly one thread (the one that forked) and its own copy of every
   frontend state, so the exclusion is per process: in a child, a gate that
   an ancestor process held at the fork counts as held by that one thread.
   [protect] then neither blocks on it (a nested call proceeds) nor unlocks
   it; the child replaces it with a fresh, unlocked mutex instead.  The
   ancestor's mutex is untouched, since the child holds only a copy.
   Preserves: in the process that locked a mutex, the same [protect] unlocks
   it, so the parent's exclusion is unchanged. *)

(* the gate's mutex; replaced only in a forked child whose copy was locked by
   an ancestor, where no other thread exists to observe the replacement *)
let mutex = ref (Stdlib.Mutex.create ()) (* global-ok: one gate per process *)

(* the pid of the process whose thread holds [!mutex], written only by that
   holder; [Some p] with [p] not this process means the gate was inherited
   held across a fork *)
let holder : int option ref = ref None (* global-ok: one gate per process *)

let protect f =
  let pid = Caml_unix.getpid () in
  (match !holder with
  | Some p when p <> pid ->
      (* inherited held at a fork: this process's only thread is the one that
         held it in the ancestor *)
      mutex := Stdlib.Mutex.create ();
      holder := None
  | _ -> ());
  let m = !mutex in
  Stdlib.Mutex.lock m;
  holder := Some pid;
  Stdlib.Fun.protect
    ~finally:(fun () ->
      if Caml_unix.getpid () = pid then (
        holder := None;
        Stdlib.Mutex.unlock m)
      else (
        (* a copy forked inside [f] returns here: the lock belongs to the
           ancestor's thread, so the copy drops its inherited copy *)
        mutex := Stdlib.Mutex.create ();
        holder := None))
    f
