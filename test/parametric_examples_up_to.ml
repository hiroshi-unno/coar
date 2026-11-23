open Core
open Ast
open Ast.LogicOld

let checks = ref 0
let failures = ref 0

let check name condition =
  incr checks;
  if condition then printf "ok %s\n%!" name
  else (
    incr failures;
    printf "FAILED %s\n%!" name)

let parse text =
  let file = Filename_unix.temp_file "parametric_examples_up_to" ".smt2" in
  Out_channel.write_all file ~data:text;
  let problem =
    PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file
    |> PCSP.Problem.to_cnf
  in
  Sys_unix.remove file;
  problem

let problem =
  parse {|(set-logic HORN)
(declare-fun P () Bool)
(assert P)
(check-sat)
|}

let base_config () =
  match
    Validation.Validator.Config.load_ext_file
      (Common.Util.ExtFile.Filename "./config/pcsat/validator/nce.json")
  with
  | Ok (Common.Util.ExtFile.Instance c) -> c
  | Ok _ -> failwith "validator config not loaded"
  | Error e -> failwith (Error.to_string_hum e)

let candidate () =
  let p = Ident.Tvar "candidate_parameter" in
  let params_senv = Map.Poly.singleton p T_int.SInt in
  let body = Formula.eq (Term.mk_var p T_int.SInt) (T_int.mk_int Z.one) in
  CandSol.of_old (params_senv, Set.Poly.singleton (Ident.Pvar "P", ([], body)))

let run strategy =
  let module V =
    Validation.Validator.Make
      (struct
        let config = PCSatCommon.RLConfig.disabled
      end)
      (struct
        let config =
          {
            (base_config ()) with
            Validation.Validator.Config.cex_strategy = strategy;
          }
      end)
      (struct
        let problem = problem
      end)
  in
  let vs =
    PCSatCommon.VersionSpace.init None
    |> PCSatCommon.VersionSpace.set_fenv (PCSP.Problem.fenv_of problem)
  in
  V.validate vs [ (candidate (), CandSol.Total false) ]

let accepted = function Ok (PCSatCommon.State.Sat _) -> true | _ -> false

let () =
  check "AllExamples accepts the satisfiable parametric candidate"
    (accepted (run Validation.Validator.Config.AllExamples));
  check "ExamplesUpTo accepts the same parametric candidate"
    (accepted (run (Validation.Validator.Config.ExamplesUpTo 1)));
  printf "DONE %d checks, %d failures\n%!" !checks !failures;
  if !failures <> 0 then exit 1
