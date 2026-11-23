(* [LogicOld.share_checked] (on under COAR_SHARE_CHECK) runs a computation
   twice from one state of the process-global fresh-name counters, rewinding
   them between the runs, and compares the two results.  The property here is
   about two domains, which no benchmark can state: while one domain is
   inside such a check, another domain that draws fresh names must neither
   make the two runs draw different names nor be handed a name the rewind
   gives out again.  Before the draw gate both happened in MuVal's primal and
   dual domains: the check reported differences between alpha-variants, and
   one returned formula had two nested binders of one name.

   The main domain checks a computation that draws [per_run] names with a
   little work between draws, [rounds] times, while a second domain draws
   names in a loop.  Exit 0 when every check saw equal runs and every name
   either domain kept is distinct; exit 1 otherwise.  The variable must be
   set before the library initialises, so the program re-executes itself
   with it set. *)
open Core
open Ast

let rounds = 200
let per_run = 50

let () =
  if Option.is_none (Sys.getenv "COAR_SHARE_CHECK") then (
    Core_unix.putenv ~key:"COAR_SHARE_CHECK" ~data:"1";
    never_returns
      (Core_unix.exec ~prog:"/proc/self/exe"
         ~argv:(Array.to_list (Sys.get_argv ()))
         ()))

let spin () =
  let r = ref 0 in
  for i = 1 to 2_000 do
    r := !r lxor i
  done;
  ignore (Sys.opaque_identity !r)

let draw_run () =
  List.init per_run ~f:(fun _ ->
      spin ();
      Ident.name_of_tvar (Ident.mk_fresh_tvar ()))

let () =
  let stop = Atomic.make false in
  let started = Atomic.make false in
  let other =
    Stdlib.Domain.spawn (fun () ->
        let acc = ref [] in
        while not (Atomic.get stop) do
          acc := Ident.name_of_tvar (Ident.mk_fresh_tvar ()) :: !acc;
          Atomic.set started true;
          spin ()
        done;
        !acc)
  in
  while not (Atomic.get started) do
    Stdlib.Domain.cpu_relax ()
  done;
  let differing = ref 0 in
  let kept = ref [] in
  for _ = 1 to rounds do
    let plain = ref [] and shared = ref [] in
    let r =
      LogicOld.share_checked "fixture-two-domains"
        ~plain:(fun () ->
          plain := draw_run ();
          !plain)
        ~shared:(fun () ->
          shared := draw_run ();
          !shared)
    in
    if not (List.equal String.equal !plain !shared) then incr differing;
    kept := r @ !kept;
    (* outside a window, so that the other domain draws between rounds too *)
    for _ = 1 to 50 do
      spin ()
    done
  done;
  Atomic.set stop true;
  let other_names = Stdlib.Domain.join other in
  let all = !kept @ other_names in
  let distinct = Set.length (String.Set.of_list all) in
  let duplicates = List.length all - distinct in
  printf "share-check across domains: %d of %d checks differ; %d duplicate \
          names among %d kept (%d by the other domain)\n"
    !differing rounds duplicates (List.length all) (List.length other_names);
  if !differing > 0 || duplicates > 0 then exit 1
