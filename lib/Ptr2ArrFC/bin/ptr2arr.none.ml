(* The standalone [ptr2arr] command of a build without Frama-C: the plugin
   libraries were not available, so there is nothing to run. The uncaught
   exception ends the run with status 2 and the message. *)

let () =
  failwith
    "ptr2arr: built without Frama-C (library frama-c-ptr2arr.cli unavailable)"
