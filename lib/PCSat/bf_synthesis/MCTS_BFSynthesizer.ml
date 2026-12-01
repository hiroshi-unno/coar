open Core
open PCSatCommon

module Config = struct
  type t = { verbose : bool; [@default false] coeff : float; [@default 2.0] bias : int (* must be positive *) [@default 1] }
  [@@deriving yojson]

  module type ConfigType = sig
    val config : t
  end
end

module Make (Cfg : Config.ConfigType) = struct
  let search_tree = ref (DecisionTree.Select [])
  let total_num_visited = ref 0
  let active_table = ref None (* global-ok: retained per-functor learning state, serialized by [state_lock] *)
  let state_lock = Stdlib.Mutex.create ()

  (* One functor instance learns one search tree for the current truth table.
     A caller may retain that instance across tables and domains, so a table
     change starts fresh and reading, extending and installing one table's
     state is one transaction. *)
  let synthesize (ttable : TruthTable.table) (qlist, alist) =
    Stdlib.Mutex.protect state_lock (fun () ->
        let open Or_error in
        assert (Cfg.config.bias > 0);
        let tree, visits =
          match !active_table with
          | Some table when phys_equal table ttable ->
              (!search_tree, !total_num_visited)
          | _ -> (DecisionTree.Select [], 0)
        in
        DecisionTree.mcts ttable (qlist, alist) visits
          (Cfg.config.coeff, Cfg.config.bias)
          tree
        >>= fun search_tree' ->
        BoolFunction.of_dt search_tree' >>= fun result ->
        active_table := Some ttable;
        search_tree := search_tree';
        total_num_visited := visits + 1;
        return result)

  (* The number of committed visits.  The dispatcher hides it; the direct
     module exposes it for the state-ownership property. *)
  let visits () =
    Stdlib.Mutex.protect state_lock (fun () -> !total_num_visited)
end
