(* Does the PolyQEnt wrapper read back a value that Z3 printed over several
   lines, and does it answer [unknown] -- never raise -- when PolyQEnt's
   answer cannot be read?

   PolyQEnt asks Z3 for its template coefficients with [(get-value ...)] and
   reads Z3's answer one line per coefficient: it drops each line's first and
   last character and splits off the name.  Z3 5.1.0 breaks an entry whose
   value is a quotient of long numerals over two lines,
     ((c (/ N.0
        D.0))
      (d 1.0))
   so PolyQEnt reported [c: (/ N.] (the denominator lost), which CoAR's
   reader rejects; the parse error then escaped the wrapper as an exception
   and ended the whole run of an omega-regular QFL problem.  The wrapper now
   runs Z3 through a script that joins each entry onto one line, and reads
   any answer it cannot parse as [unknown].

   No external tool runs here: the "Z3" is a script printing the layout above
   (captured from Z3 5.1.0 on a system whose only model has c = 3^300/2^400),
   and the "PolyQEnt" is a script that runs [z3] from its [PATH] -- the
   wrapper's joining script, which runs the fake Z3 -- and reads the answer
   the way PolyQEnt's [run_on_solver] does.  Cases:
   - the two-line value is read back exactly (c = 3^300/2^400, d = 1);
   - a PolyQEnt answer with a truncated value is [unknown], not an exception;
   - a verdict line that is none of PolyQEnt's three is [unknown]. *)

open Core
open Ast

let fails = ref 0
let oks = ref 0

let check name ok =
  if ok then incr oks
  else (
    incr fails;
    printf "FAIL %s\n" name)

let num = Z.pow (Z.of_int 3) 300
let den = Z.pow (Z.of_int 2) 400

let write_exe path text =
  Out_channel.write_all path ~data:text;
  Core_unix.chmod path ~perm:0o755

(* the layout Z3 5.1.0 prints for this answer: the entry for [c] is broken
   after its numerator *)
let fake_z3 dir =
  let path = Filename.concat dir "fake_z3" in
  write_exe path
    (sprintf
       "#!/bin/sh\nprintf 'sat\\n((c (/ %s.0\\n   %s.0))\\n (d 1.0))\\n'\n"
       (Z.to_string num) (Z.to_string den));
  path

(* PolyQEnt's reading of Z3's answer (src/polyqent/PositiveModel.py,
   run_on_solver): the first line is the verdict; of the rest, joined, the
   first and last characters are dropped; then each line is stripped, loses
   its first and last characters, and is split at its first space into a name
   and a value; names other than the template's are ignored. *)
let fake_polyqent_reading dir =
  let path = Filename.concat dir "fake_polyqent" in
  write_exe path
    "#!/bin/sh\n\
     echo 'Running solver...'\n\
     z3 system.smt2 | awk '\n\
     NR == 1 { if ($0 != \"sat\") bad = 1; next }\n\
     { l[++n] = $0 }\n\
     END {\n\
    \  if (bad) { print \"The system is unknown\"; exit }\n\
    \  print \"The system is sat\"; print \"Model:\"\n\
    \  l[1] = substr(l[1], 2); l[n] = substr(l[n], 1, length(l[n]) - 1)\n\
    \  for (i = 1; i <= n; i++) {\n\
    \    s = l[i]; gsub(/^[ \\t]+|[ \\t]+$/, \"\", s)\n\
    \    s = substr(s, 2, length(s) - 2); gsub(/^[ \\t]+|[ \\t]+$/, \"\", s)\n\
    \    k = index(s, \" \"); if (k == 0) continue\n\
    \    name = substr(s, 1, k - 1)\n\
    \    if (name == \"c\" || name == \"d\") print name \": \" substr(s, k + 1)\n\
    \  }\n\
     }'\n";
  path

let fake_polyqent_printing dir name lines =
  let path = Filename.concat dir name in
  write_exe path
    ("#!/bin/sh\n"
    ^ String.concat (List.map lines ~f:(fun l -> sprintf "echo '%s'\n" l)));
  path

(* forall x. x >= 0 => c * x >= 0 /\ d * x >= 0, over the real unknowns c, d *)
let problem =
  let c = Ident.Tvar "c" and d = Ident.Tvar "d" and x = Ident.Tvar "x" in
  let open LogicOld in
  let tx = Term.mk_var x T_real.SReal in
  let nonneg t = Formula.mk_atom (T_real.mk_rgeq t (T_real.rzero ())) in
  let phi =
    Formula.mk_imply (nonneg tx)
      (Formula.mk_and
         (nonneg (T_real.mk_rmul (Term.mk_var c T_real.SReal) tx))
         (nonneg (T_real.mk_rmul (Term.mk_var d T_real.SReal) tx)))
  in
  let exi_senv =
    Map.Poly.of_alist_exn
      [ (c, Logic.RealTerm.SReal); (d, Logic.RealTerm.SReal) ]
  in
  PCSP.Problem.of_formulas
    ~params:(PCSP.Params.make exi_senv)
    (Set.Poly.singleton
       ( Map.Poly.singleton x Logic.RealTerm.SReal,
         Logic.ExtTerm.of_old_formula phi ))

let solve ~path ~z3 =
  let module S =
    (val PolyQEnt.Solver.make
           {
             PolyQEnt.Config.path;
             config_path = None;
             timeout_ms = None;
             z3_path = Some z3;
             query_copy_dir = None;
             prune_infeasible_guards = false;
             backend = PolyQEnt.Config.External;
             native_degree = 1;
             native_infeasibility = true;
             native_check_timeout_ms = 20000;
             native_sample_refuter = false;
             native_sample_rounds = 30;
             native_sample_conjuncts = 200;
             native_sample_gate = false;
             native_candidate_file = None;
             native_smt = PolyQEnt.Config.Z3;
             native_int_tighten = false;
             native_linear_emptiness = false;
             native_fixed_multipliers = PolyQEnt.Config.Off;
             native_sos = false;
             native_putinar = 0;
             native_putinar_univariate_skip = true;
             native_sdp = false;
             native_sdp_path = "./csdp";
             native_candidate_diagnostic = false;
             native_affine_refutation = true;
             native_presolve = true;
             native_int_search = true;
             native_int_beside = true;
             native_farkas_first = true;
             int_reading = PolyQEnt.Config.Declared;
             verbose = false;
           })
  in
  S.solve problem

let real_of sol x =
  match Map.Poly.find sol (Ident.Tvar x) with
  | Some (Logic.Con (Logic.RealTerm.Real q, _)) -> Some q
  | _ -> None

let () =
  let dir = Filename_unix.temp_dir "polyqent_long_values" "" in
  let z3 = fake_z3 dir in
  (match solve ~path:(fake_polyqent_reading dir) ~z3 with
  | Ok (PCSP.Problem.Sat sol) ->
      check "c is read back as 3^300/2^400"
        (match real_of sol "c" with
        | Some q -> Q.equal q (Q.make num den)
        | None -> false);
      check "d is read back as 1"
        (match real_of sol "d" with Some q -> Q.equal q Q.one | None -> false)
  | Ok _ -> check "a value Z3 printed over two lines gives sat" false
  | Error e ->
      check
        ("a value Z3 printed over two lines: " ^ Error.to_string_hum e)
        false
  | exception exn ->
      check
        ("a value Z3 printed over two lines raised " ^ Exn.to_string exn)
        false);
  let unknown_without_raising name path =
    match solve ~path ~z3 with
    | Ok PCSP.Problem.Unknown -> check name true
    | Ok _ -> check (name ^ ": not unknown") false
    | Error e -> check (name ^ ": error " ^ Error.to_string_hum e) false
    | exception exn -> check (name ^ ": raised " ^ Exn.to_string exn) false
  in
  unknown_without_raising "a truncated value is unknown"
    (fake_polyqent_printing dir "fake_truncated"
       [
         "Running solver...";
         "The system is sat";
         "Model:";
         "c: (/ 1483924143385048519439424741857253991298429444155455776000.";
         "d: 1.0";
       ]);
  unknown_without_raising "a value that is not a number is unknown"
    (fake_polyqent_printing dir "fake_symbolic"
       [ "Running solver..."; "The system is sat"; "Model:"; "c: (+ x 1.0)" ]);
  unknown_without_raising "an unexpected verdict line is unknown"
    (fake_polyqent_printing dir "fake_verdict"
       [ "Running solver..."; "The system is confused" ]);
  ignore (Sys_unix.command (sprintf "rm -rf %s" (Filename.quote dir)));
  printf "DONE polyqent_long_values: %d checks passed, %d failed\n" !oks !fails;
  if !fails > 0 then exit 1
