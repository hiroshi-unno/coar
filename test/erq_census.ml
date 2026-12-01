(* Census for the two optional rules of the muCLP optimizer's quantifier erasure
   (the [keep_query_binder] and [same_scc_calls] choices of [quantifier_erasure]'s [Erase]): per input, whether the optimized problem MuVal
   solves changes when each rule is turned on, with no solver asked beyond the optimizer's own
   validity questions.  An input whose optimized problem is the same under two settings cannot
   be answered differently by them, so a measurement of the rules needs only the inputs this
   reports as changed.

   Usage: erq_census.exe FILE...   (a [.hes] file is read as muCLP, a [.smt2] file as an
   integer transition system whose termination is asked, as [-p pltsterm] reads it)
   Output, one line per file:
     ERQ <file> base=<digest> r1=<same|CHANGED> r12=<same|CHANGED> r2=<same|CHANGED>
       r12vs1=<same|CHANGED> ctrl=<same|DIFF> r1gvs1=<same|CHANGED> r1gvs12=<same|CHANGED>
       r0gvs0=<same|CHANGED> noerqvs1g=<same|CHANGED> r1svs1g=<same|CHANGED>
   (r1, r12, r2 against the baseline; r12vs1 the second rule's effect on top of the first;
   r1g is the first rule with the restricted second rule [Keep_same_scc_if_grows], compared
   with the first rule alone and with both; r0g is the restricted rule alone, as MuStrat would
   use it, against the baseline; noerq is the optimizer with no erasure at all, as the
   configurations without erasure run it, against r1g, the shipped erasure; r1s is the first
   rule with [Keep_same_scc_if_grows_or_splits], against r1g),
   where [ctrl] optimizes the baseline twice and must be [same] for the line to mean anything.
   The optimizer runs twice, as MuVal's parallel exchange mode does (once in [solve], once
   more on the result), and the dual problem is the dual of that result, so comparing the
   result compares both sides.  Each run starts from the same fresh-name counters, and the
   generated names are also renamed by first occurrence before comparing. *)
open Core

(* [r2] is [Keep_same_scc], [r2g] [Keep_same_scc_if_grows]; [r2] wins when both are given *)
let cfg ?(none = false) ?(r2s = false) ?(r2g = false) ~r1 ~r2 () =
  MuCLP.Optimizer.Config.
    {
      enable = true;
      quantifier_erasure =
        if none then No_erasure
        else
        Erase
          {
            keep_query_binder = r1;
            same_scc_calls =
              (if r2 then Keep_same_scc
               else if r2s then Keep_same_scc_if_grows_or_splits
               else if r2g then Keep_same_scc_if_grows
               else Erase_same_scc);
            made_bodies = Copy_and_erase;
          };
      elim_irrelevant_args = false;
      erase_determined_args = false;
      inline_cycle_passthrough = No_passthrough;
      passthrough_growth_bound = None;
      passthrough_size_cap = None;
      one_point_quantifiers = false;
      one_point_split = false;
      one_point_split_factor = false;
      one_point_linear_real = false;
      one_point_linear_real_atomic = false;
      topbot_exact_qe = false;
      verbose = false;
    }

let optimize c muclp =
  let (module O : MuCLP.Optimizer.OptimizerType) = MuCLP.Optimizer.make c in
  let once m =
    O.f ~elim_forall:true ~elim_exists:true ~elim_pvar_args:true
      (MuCLP.Problem.simplify m)
  in
  muclp |> once |> once

(* rename every generated name (a [#]-prefixed identifier with a numeric suffix) by first
   occurrence, so two runs that drew different fresh names print alike *)
let canon s =
  let re = Str.regexp "#[A-Za-z_]*[0-9]+" in
  let tbl = Hashtbl.create (module String) in
  Str.global_substitute re
    (fun s ->
      let m = Str.matched_string s in
      match Hashtbl.find tbl m with
      | Some v -> v
      | None ->
          let v = sprintf "#g%d" (Hashtbl.length tbl) in
          Hashtbl.set tbl ~key:m ~data:v;
          v)
    s

let load file =
  let print = fun _ -> () in
  if String.is_suffix file ~suffix:".hes" then MuCLP.Util.from_file ~print file
  else
    let open Or_error.Monad_infix in
    PLTS.Parser.from_file ~print file >>= fun plts ->
    let lts = PLTS.Problem.lts_of ~print plts in
    let mode = PLTS.Problem.lts_mode_of PLTS.Problem.Term in
    let lvs, cps, lts = LTS.Problem.analyze ~print lts in
    Ok
      (MuCLP.Util.of_lts ~print ~live_vars:(Some lvs) ~cut_points:(Some cps)
         (lts, mode))

let () =
  let files = List.tl_exn (Array.to_list (Sys.get_argv ())) in
  List.iter files ~f:(fun file ->
      match load file with
      | Error e -> printf "ERQ %s ERROR %s\n%!" file (Error.to_string_hum e)
      | Ok muclp -> (
          try
            (* every run starts from the same fresh-name counters, so the conjunct order, which
               follows the names, is the same in two runs that build the same problem *)
            let p0 = Atomic.get Ast.Ident.pvar_count
            and t0 = Atomic.get Ast.Ident.tvar_count in
            let run ?none ?r2s ?r2g ~r1 ~r2 () =
              Atomic.set Ast.Ident.pvar_count p0;
              Atomic.set Ast.Ident.tvar_count t0;
              canon @@ MuCLP.Problem.str_of @@ optimize (cfg ?none ?r2s ?r2g ~r1 ~r2 ()) muclp
            in
            let base = run ~r1:false ~r2:false () in
            let ctrl = run ~r1:false ~r2:false () in
            let r1 = run ~r1:true ~r2:false () in
            let r12 = run ~r1:true ~r2:true () in
            let r2 = run ~r1:false ~r2:true () in
            let r1g = run ~r2g:true ~r1:true ~r2:false () in
            let r0g = run ~r2g:true ~r1:false ~r2:false () in
            (* no erasure at all, as the [woerq] configurations optimize *)
            let noerq = run ~none:true ~r1:false ~r2:false () in
            (* the splitting refinement of the restricted second rule, with the first rule *)
            let r1s = run ~r2s:true ~r1:true ~r2:false () in
            let vs a b = if String.equal a b then "same" else "CHANGED" in
            let c b = if String.equal b base then "same" else "CHANGED" in
            printf
              "ERQ %s base=%s r1=%s r12=%s r2=%s r12vs1=%s ctrl=%s r1gvs1=%s \
               r1gvs12=%s r0gvs0=%s noerqvs1g=%s r1svs1g=%s\n\
               %!"
              file
              (String.prefix (Md5.to_hex (Md5.digest_string base)) 8)
              (c r1) (c r12) (c r2)
              (if String.equal r12 r1 then "same" else "CHANGED")
              (if String.equal ctrl base then "same" else "DIFF")
              (vs r1g r1) (vs r1g r12) (vs r0g base) (vs noerq r1g) (vs r1s r1g);
            if Sys.getenv "ERQ_PRINT" |> Option.is_some then
              printf
                "--- base\n%s\n--- r1\n%s\n--- r12\n%s\n--- r1g\n%s\n--- r0g\n%s\n--- ctrl\n%s\n--- noerq\n%s\n--- r1s\n%s\n%!"
                base r1 r12 r1g r0g ctrl noerq r1s
          with exn -> printf "ERQ %s EXN %s\n%!" file (Exn.to_string exn)))
