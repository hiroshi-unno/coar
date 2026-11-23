(* Census, not a check: where two preprocessing switches can act, per input.
 * The input is read and preprocessed as the constraint solver reads and
 * preprocesses it (preprocessor configuration
 * [config/pcsat/preprocessor/enable.json] unless given), with one field set:
 *
 *   ibs        [pvar_elim_split_int_binders_at_ite = true].  Printed:
 *              "IBS raw=<clauses>/<rewritable>/<splits>
 *               elim=<asked>/<rewritten>/<splits>
 *               pre=<clauses>/<rewritable>/<splits> pvars=<n> secs=<s>
 *               hwm_kb=<k> FILE"
 *              where [raw] applies [IntBinderSplit.rewrite] to every formula
 *              as read, before any preprocessing (no solver; -1 when the
 *              formulas cannot be converted),
 *              [elim] is the tally of the predicate eliminator's validity
 *              questions handed to the rewrite during preprocessing (asked of
 *              Z3 as the preprocessing asks them), and [pre] applies the
 *              rewrite to every clause after preprocessing, the clauses the
 *              zero-unknown verdict's questions are built from when
 *              [pvars] is 0 (no solver).  A clause is [rewritable] when the
 *              rewrite made a split in it.  The tallies need no switch beside
 *              the one set: the eliminator's is filled by the questions the
 *              switch rewrites.
 *   share-off, share-on
 *              [sharing.formulas = No_sharing] or [Rebuilt_formulas].  Printed:
 *              "SHARE <off|on> before=<phys>/<distinct> after=<phys>/<distinct>
 *               clauses=<n> secs=<s> hwm_kb=<k> FILE"
 *              with [Common.DagCensus.count] of the problem's clauses (or its
 *              formulas while not clausal) before and after preprocessing:
 *              physically distinct heap blocks and structurally distinct ones.
 * or "<IBS|SHARE> err <reason> FILE" when the input cannot be read or
 * preprocessed.  [secs] is the preprocessing's wall clock and [hwm_kb] the
 * peak resident set of the preprocessing alone: the kernel's high-water mark
 * is reset ([/proc/self/clear_refs]) after the read and the first census, and
 * read before the second census, so neither census walk's tables are in it
 * (-1 where /proc does not offer this).
 *   ./_build/default/test/preproc_switch_census.exe MODE FILE.smt2 [PREPROCESSOR.json] *)
open Core
open Ast

let () =
  let args = Sys.get_argv () in
  let mode = args.(1) and file = args.(2) in
  let pre_cfg =
    if Array.length args > 3 then args.(3)
    else "./config/pcsat/preprocessor/enable.json"
  in
  let tag = if String.equal mode "ibs" then "IBS" else "SHARE" in
  let share_on = String.equal mode "share-on" in
  (* the peak resident set since the last reset, in kB, or -1 *)
  let hwm_kb () =
    try
      In_channel.read_lines "/proc/self/status"
      |> List.find_map ~f:(fun l ->
             Option.map (String.chop_prefix l ~prefix:"VmHWM:") ~f:(fun v ->
                 Int.of_string
                   (String.strip (String.chop_suffix_if_exists (String.strip v) ~suffix:"kB"))))
      |> Option.value ~default:(-1)
    with e when not (Common.Timer.is_async e) -> -1
  in
  let reset_hwm () =
    try Out_channel.write_all "/proc/self/clear_refs" ~data:"5"
    with e when not (Common.Timer.is_async e) -> ()
  in
  let err what e =
    printf "%s err %s:%s %s\n%!" tag what
      (String.tr ~target:'\n' ~replacement:' '
         (String.prefix (Exn.to_string e) 200))
      file;
    Stdlib.exit 0
  in
  let cfg =
    match
      Preprocessing.Preprocessor.Config.load_ext_file
        (Common.Util.ExtFile.Filename pre_cfg)
    with
    | Ok (Common.Util.ExtFile.Instance c) -> c
    | Ok _ -> failwith "config not loaded"
    | Error e -> failwith (Error.to_string_hum e)
  in
  let cfg =
    match mode with
    | "ibs" ->
        let q = cfg.elimination.questions in
        {
          cfg with
          elimination =
            {
              cfg.elimination with
              questions =
                {
                  q with
                  rewrites = { q.rewrites with split_int_binders_at_ite = true };
                };
            };
        }
    | "share-off" ->
        { cfg with sharing = { cfg.sharing with formulas = No_sharing } }
    | "share-on" ->
        { cfg with sharing = { cfg.sharing with formulas = Rebuilt_formulas } }
    | m -> failwith ("unknown mode " ^ m)
  in
  let pcsp =
    try
      PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
        ~skolem_pred:true file
    with e when not (Common.Timer.is_async e) -> err "read" e
  in
  (* the problem's formulas (its clauses once clausal) as LogicOld formulas,
     or [None] when they cannot be converted *)
  let old_clauses pcsp =
    try Some (Set.to_list (PCSP.Problem.old_formulas_of pcsp))
    with e when not (Common.Timer.is_async e) -> None
  in
  (* formulas, those the rewrite split, splits made *)
  let rewrite_census = function
    | None -> (-1, -1, -1)
    | Some phis ->
        List.fold phis ~init:(0, 0, 0) ~f:(fun (n, r, s) phi ->
            let _, k = IntBinderSplit.rewrite_counted phi in
            (n + 1, (if k > 0 then r + 1 else r), s + k))
  in
  let dag pcsp =
      match PCSP.Problem.clauses_of_opt ~full_clauses:false pcsp with
      | Some cls -> Common.DagCensus.count cls
      | None ->
          Common.DagCensus.count
            (PCSP.Problem.formulas_of ~full_clauses:false pcsp)
  in
  let raw = if String.equal mode "ibs" then rewrite_census (old_clauses pcsp) else (0, 0, 0) in
  let (module P) = Preprocessing.Preprocessor.make cfg in
  let pcsp =
    if cfg.clauses.relativise_prop_positions then
      PCSP.Problem.relativise_prop_positions pcsp
    else pcsp
  in
  let before = if String.equal mode "ibs" then (0, 0) else dag pcsp in
  reset_hwm ();
  let t0 = Core_unix.gettimeofday () in
  let pcsp =
    try snd (P.preprocess ~normalize_params:true pcsp)
    with e when not (Common.Timer.is_async e) -> err "preprocess" e
  in
  let secs = Core_unix.gettimeofday () -. t0 in
  let hwm = hwm_kb () in
  match mode with
  | "ibs" ->
      let t = IntBinderSplit.elim_tally in
      let n, r, s = raw in
      let pn, pr, ps = rewrite_census (old_clauses pcsp) in
      printf
        "IBS raw=%d/%d/%d elim=%d/%d/%d pre=%d/%d/%d pvars=%d secs=%.1f \
         hwm_kb=%d %s\n%!"
        n r s (Atomic.get t.asked) (Atomic.get t.changed) (Atomic.get t.splits)
        pn pr ps
        (PCSP.Problem.num_pvars pcsp)
        secs hwm file
  | _ ->
      let bp, bd = before and ap, ad = dag pcsp in
      printf
        "SHARE %s before=%d/%d after=%d/%d clauses=%d secs=%.1f hwm_kb=%d %s\n%!"
        (if share_on then "on" else "off")
        bp bd ap ad (PCSP.Problem.num_constrs pcsp) secs hwm file
