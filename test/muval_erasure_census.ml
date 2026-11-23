(* Census of the muCLP optimizer under given optimizer configurations, as MuVal's
   [ParallelExc] mode applies it (the optimizer run twice on the simplified problem).  Reads
   an input as MuVal does ([.hes], or a TermCOMP ITS [.smt2] read as [-p pltsterm] does).
   For each configuration it prints one stdout line
     MEC FILE ARM md5=<8 hex of the canonicalised optimized problem> vs_first=same|CHANGED len=<its length>
   and, before each of the two optimizer passes, one stderr line
     MEC-PASS FILE ARM <pass>
   so that the optimizer's own census lines (printed when COAR_ERASURE_CENSUS is set, among
   them [erasure-census-cover:]) can be attributed to a file, an arm and a pass.  Every arm
   starts from the same fresh-name counters, so two arms that build the same problem print
   the same digest.  With MEC_ONCE set the optimizer runs once, as MuStrat applies it, and with
   MEC_PRINT set each optimized problem is printed after its line.

   Usage: muval_erasure_census.exe ARM=OPT.json... -- FILE... *)
open Core

let load file =
  let print = fun _ -> () in
  if String.is_suffix file ~suffix:".hes" then MuCLP.Util.from_file ~print file
  else
    let open Or_error.Monad_infix in
    PLTS.Parser.from_file ~print file >>= fun plts ->
    let lts = PLTS.Problem.lts_of ~print plts in
    let mode = PLTS.Problem.lts_mode_of PLTS.Problem.Term in
    (* the conversion MuVal runs: its default shares a choice's continuation
       above 256 formula nodes *)
    LTS.Problem.set_wp_share_choice true;
    LTS.Problem.set_wp_share_choice_min_size 256;
    let lvs, cps, lts = LTS.Problem.analyze ~print lts in
    Ok
      (MuCLP.Util.of_lts ~print ~live_vars:(Some lvs) ~cut_points:(Some cps)
         (lts, mode))

(* rename every generated name by first occurrence, so two runs that drew different fresh
   names print alike *)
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

let () =
  let args = List.tl_exn (Array.to_list (Sys.get_argv ())) in
  let arms, files =
    match List.split_while args ~f:(fun a -> not (String.equal a "--")) with
    | arms, _ :: files -> (arms, files)
    | _ ->
        eprintf "usage: muval_erasure_census.exe ARM=OPT.json... -- FILE...\n";
        exit 2
  in
  let arms =
    List.map arms ~f:(fun a ->
        match String.lsplit2 a ~on:'=' with
        | Some (name, file) ->
            ( name,
              Or_error.ok_exn
                (MuCLP.Optimizer.Config.of_yojson (Yojson.Safe.from_file file)
                |> Result.map_error ~f:Error.of_string) )
        | None -> failwithf "bad arm %s" a ())
  in
  List.iter files ~f:(fun file ->
      match load file with
      | Error e -> printf "MEC %s ERROR %s\n%!" file (Error.to_string_hum e)
      | Ok muclp -> (
          let p0 = Atomic.get Ast.Ident.pvar_count
          and t0 = Atomic.get Ast.Ident.tvar_count in
          let first = ref None in
          List.iter arms ~f:(fun (arm, c) ->
              try
                Atomic.set Ast.Ident.pvar_count p0;
                Atomic.set Ast.Ident.tvar_count t0;
                let (module O : MuCLP.Optimizer.OptimizerType) =
                  MuCLP.Optimizer.make c
                in
                let once pass m =
                  eprintf "MEC-PASS %s %s %d\n%!" file arm pass;
                  O.f ~elim_forall:true ~elim_exists:true ~elim_pvar_args:true
                    (MuCLP.Problem.simplify m)
                in
                let s =
                  canon @@ MuCLP.Problem.str_of
                  @@
                  if Option.is_some (Sys.getenv "MEC_ONCE") then once 1 muclp
                  else muclp |> once 1 |> once 2
                in
                let vs =
                  match !first with
                  | None ->
                      first := Some s;
                      "same"
                  | Some f -> if String.equal f s then "same" else "CHANGED"
                in
                printf "MEC %s %s md5=%s vs_first=%s len=%d\n%!" file arm
                  (String.prefix (Md5.to_hex (Md5.digest_string s)) 8)
                  vs (String.length s);
                if Option.is_some (Sys.getenv "MEC_PRINT") then
                  printf "--- %s\n%s\n%!" arm s
              with exn ->
                printf "MEC %s %s EXN %s\n%!" file arm (Exn.to_string exn))))
