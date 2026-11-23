(* Replay the ground split ([MuStrat.GroundGoals.split]) on clause sets a
   solving run dumped under [COAR_GROUND_SPLIT_DUMP=DIR], outside the run, to
   time it and to print its outcome.

   Each file [split_<n>_b<budget>[_c<after>].smt2] is one split call, asked
   as the default asks it: the smallest search with the stop at the root, the
   stop when doomed, no Z3 question ([split_ground_alternative_max_asks = 0]),
   at the budget and the budget after a cut the name records.  Prints one
   line per file: the outcome, the derivation's sizes when one is found, and
   the seconds the split took (the reading of the file excluded).

   Build and run from the repository root with
     dune build test/ground_split_replay.exe &&
       ./_build/default/test/ground_split_replay.exe FILE.. *)

open Core
open Common.Ext
module G = MuStrat.GroundGoals

let budgets_of file =
  let base = Filename.basename file in
  let num prefix =
    match String.substr_index base ~pattern:prefix with
    | None -> None
    | Some i ->
        let rest = String.drop_prefix base (i + String.length prefix) in
        let digits = String.take_while rest ~f:Char.is_digit in
        if String.is_empty digits then None else Some (Int.of_string digits)
  in
  (Option.value (num "_b") ~default:200000, num "_c")

let describe = function
  | G.Not_shape -> "not-shape"
  | Undecided { leaves; derived; tried } ->
      let atoms, unknown, cut = !G.last_smallest_stats in
      sprintf
        "undecided leaves=%d derived=%d tried=%d last-explored=%d \
         unknown-tries=%d cut=%b"
        leaves derived tried atoms unknown cut
  | Won { leaves; proved } -> sprintf "won leaves=%d proved=%d" leaves proved
  | Underivable { leaves; proven; asked } ->
      sprintf "underivable leaves=%d proven=%d asked=%d" leaves proven asked
  | Derived { leaves; derived; root } ->
      sprintf "derived leaves=%d derived=%d nodes=%d distinct=%d" leaves derived
        (G.size root) (G.shared_size root)

let () =
  Common.PhaseTime.enable ();
  let files = List.tl_exn (Array.to_list (Sys.get_argv ())) in
  List.iter files ~f:(fun file ->
      let pcsp =
        PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file
      in
      match G.clauses_of_problem pcsp with
      | None -> printf "%s not-clausal\n%!" file
      | Some clauses ->
          if Option.is_some (Sys.getenv "GSPLIT_PRINT") then
            List.iter clauses ~f:(fun c ->
                let atom (p, _, args) =
                  sprintf "%s(%s)" (Ast.Ident.name_of_pvar p)
                    (String.concat_map_list ~sep:"," args
                       ~f:Ast.LogicOld.Term.str_of)
                in
                printf "  [%s] %s <= %s ; %s\n"
                  (String.concat_map_list ~sep:"," c.G.senv ~f:(fun (x, _) ->
                       Ast.Ident.name_of_tvar x))
                  (Option.value_map c.head ~default:"GOAL" ~f:atom)
                  (String.concat_map_list ~sep:", " c.body ~f:atom)
                  (Ast.LogicOld.Formula.str_of c.constr));
          let budget, budget_after_cut = budgets_of file in
          let ask, _ = G.bounded_ask ~max:0 G.ask_z3 in
          (* [GSPLIT_BOX=record|stop]: the split's literal box
             ([split ~literal_box]); the line then also prints the box and
             the number of explorations that left it *)
          let literal_box =
            match Sys.getenv "GSPLIT_BOX" with
            | Some "record" -> Some `Record
            | Some "stop" -> Some `Stop
            | _ -> None
          in
          let escapes0 = !G.smallest_escapes in
          let t0 = Common.Clock.now_s () in
          let r =
            G.split ~stop_when_doomed:true ~smallest:true ~stop_at_root:true
              ?budget_after_cut ?literal_box ~ask ~budget clauses
          in
          let secs = Common.Clock.now_s () -. t0 in
          printf "%s %s clauses=%d secs=%.3f%s\n%!" (Filename.basename file)
            (describe r) (List.length clauses) secs
            (match literal_box with
            | None -> ""
            | Some _ ->
                sprintf " box=%s escaped=%d"
                  (Option.value_map (G.literal_bound clauses) ~default:"none"
                     ~f:Z.to_string)
                  (!G.smallest_escapes - escapes0));
          (* the derivation itself, each distinct node once in first-visit
             order with the index of its clause, as a digest: two builds of
             the split that return the same derivation print the same line *)
          match r with
          | Derived { root; _ } ->
              let idx (c : G.clause) =
                match List.findi clauses ~f:(fun _ c' -> phys_equal c c') with
                | Some (i, _) -> i
                | None -> -1
              in
              let seen = Hash_set.create (module String) in
              let buf = Buffer.create 4096 in
              let rec go (n : G.node) =
                let k = G.key n.pvar n.args in
                if not (Hash_set.mem seen k) then (
                  Hash_set.add seen k;
                  Buffer.add_string buf
                    (sprintf "%s#%d[%s]\n" k (idx n.clause)
                       (String.concat_map_list ~sep:";" n.children
                          ~f:(fun (c : G.node) -> G.key c.pvar c.args)));
                  List.iter n.children ~f:go)
              in
              go root;
              printf "%s tree-md5=%s\n%!" (Filename.basename file)
                (Md5.to_hex (Md5.digest_string (Buffer.contents buf)))
          | _ -> ())
