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

let config () =
  match
    Validation.Validator.Config.load_ext_file
      (Common.Util.ExtFile.Filename "./config/pcsat/validator/nce.json")
  with
  | Ok (Common.Util.ExtFile.Instance c) -> c
  | Ok _ -> failwith "validator config not loaded"
  | Error e -> failwith (Error.to_string_hum e)

module V =
  Validation.Validator.Make
    (struct
      let config = PCSatCommon.RLConfig.disabled
    end)
    (struct
      let config = config ()
    end)
    (struct
      let problem = PCSP.Problem.of_clauses Set.Poly.empty
    end)

let () =
  let p = Ident.mk_fresh_tvar () in
  let params = Map.Poly.singleton p (Logic.ExtTerm.of_old_sort T_int.SInt) in
  let vp = Term.mk_var p T_int.SInt in
  let phi = Formula.eq vp (T_int.mk_int Z.one) in
  V.param_values := Map.Poly.empty;
  let result =
    V.check_clause_param_strat_synth Map.Poly.empty params Map.Poly.empty phi
  in
  check "strategy route proves that a parameter valuation exists"
    (match result with `Unsat -> true | _ -> false);
  check "the proved parameter valuation is retained"
    (match Map.Poly.find !V.param_values p with
    | Some t ->
        Z.equal
          (T_int.let_int
             (Logic.ExtTerm.to_old_trm Map.Poly.empty Map.Poly.empty t))
          Z.one
    | None -> false);
  printf "DONE %d checks, %d failures\n%!" !checks !failures;
  if !failures <> 0 then exit 1
