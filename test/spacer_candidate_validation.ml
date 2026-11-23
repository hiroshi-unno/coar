(* Validate actual returned predicates against original clauses in a fresh
   ordinary Solver, separately from Spacer's optional internal callback.
   Expected feasibility is lower-set inclusion in the upper set. *)
open Core
open Ast

let config () =
  match Yojson.Safe.from_file "config/solver/spacer.json" with
  | `List [ `String _; obj ] ->
      SPACER.Config.of_yojson obj
      |> Result.ok_or_failwith |> SPACER.Config.instantiate_ext_files
      |> Or_error.ok_exn
  | _ -> failwith "bad Spacer config"

let read input =
  let file = Filename_unix.temp_file "spacer_candidate" ".smt2" in
  let saved = LogicOld.get_fenv () in
  Exn.protect
    ~finally:(fun () ->
      LogicOld.set_fenv saved;
      Sys_unix.remove file)
    ~f:(fun () ->
      LogicOld.set_fenv Map.Poly.empty;
      Out_channel.write_all file ~data:input;
      PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file)

let verdicts pcsp sol =
  Set.to_list (PCSP.Problem.formulas_of pcsp)
  |> List.map ~f:(fun (uni, phi) ->
      let phi = Logic.Term.subst sol phi in
      let phi = Logic.ExtTerm.to_old_fml (PCSP.Problem.senv_of pcsp) uni phi in
      let phi =
        LogicOld.Formula.mk_forall_if_bounded
          (Map.Poly.to_alist (Logic.to_old_sort_env_map uni))
          phi
      in
      Z3Smt.Z3interface.check_sat_base ~timeout:(Some 1000) ~fresh_solver:true
        ~id:None Map.Poly.empty
        [ LogicOld.Formula.negate phi ])

let valid pcsp sol =
  List.for_all (verdicts pcsp sol) ~f:(function `Unsat -> true | _ -> false)

let checks = ref 0
let bad = ref 0
let default_valid = ref 0
let default_invalid = ref 0
let mutation_checks = ref 0

let run label input =
  let pcsp = read input in
  List.iter [ "default"; "check_only"; "full" ] ~f:(fun mode ->
      let base = config () in
      let config =
        {
          base with
          solution_needed = String.equal mode "full";
          check_validity = not (String.equal mode "default");
          solve_again_if_invalid = false;
        }
      in
      let module S = SPACER.Solver.Make (struct
        let config = config
      end) in
      try
        match S.solve ~timeout:(Some 2) pcsp with
        | Ok (PCSP.Problem.Sat sol) ->
            let is_valid = valid pcsp sol in
            printf "CASE %s %s valid=%b input=%S candidate=%S\n%!" label mode
              is_valid input
              (PCSP.Problem.str_of_sygus_solution (PCSP.Problem.Sat sol));
            if String.equal mode "default" then (
              if is_valid then incr default_valid else incr default_invalid;
              if not is_valid then
                printf "DEFAULT INVALID %s: %s\n%!" label
                  (PCSP.Problem.str_of_sygus_solution (PCSP.Problem.Sat sol)))
            else (
              incr checks;
              if not is_valid then (
                incr bad;
                printf "FAIL %s %s: %s\n%!" label mode
                  (PCSP.Problem.str_of_sygus_solution (PCSP.Problem.Sat sol))))
        | Ok other ->
            incr bad;
            printf "FAIL %s %s: %s\n%!" label mode
              (PCSP.Problem.str_of_solution other)
        | Error err ->
            incr bad;
            printf "FAIL %s %s: %s\n%!" label mode (Error.to_string_hum err)
      with exn ->
        incr bad;
        printf "FAIL %s %s: %s\n%!" label mode (Exn.to_string exn))

let bool b = if b then "true" else "false"
let bit mask i = mask land (1 lsl i) <> 0

let finite arity lower upper =
  let n = 1 lsl arity in
  let args i =
    List.init arity ~f:(fun j -> bool (bit i j)) |> String.concat ~sep:" "
  in
  let lines =
    List.concat_map (List.range 0 n) ~f:(fun i ->
        (if bit lower i then [ sprintf "(assert (P %s))" (args i) ] else [])
        @
        if not (bit upper i) then [ sprintf "(assert (not (P %s)))" (args i) ]
        else [])
  in
  sprintf "(set-logic HORN)\n(declare-fun P (%s) Bool)\n%s\n(check-sat)\n"
    (String.concat ~sep:" " (List.init arity ~f:(fun _ -> "Bool")))
    (String.concat ~sep:"\n" lines)

let mutation value =
  let input =
    "(set-logic HORN)\n\
     (declare-fun P (Int) Bool)\n\
     (assert (P 0))\n\
     (assert (forall ((x Int)) (=> (P x) (= x 0))))\n\
     (check-sat)\n"
  in
  let pcsp = read input in
  let sol =
    Map.Poly.map (PCSP.Problem.senv_of pcsp) ~f:(fun sort ->
        let args, _ = Logic.Sort.args_ret_of sort in
        Logic.ExtTerm.mk_lambda
          (Logic.sort_env_list_of_sorts args)
          (Logic.BoolTerm.mk_bool value))
  in
  let witness =
    List.exists (verdicts pcsp sol) ~f:(function `Sat _ -> true | _ -> false)
  in
  incr mutation_checks;
  printf "MUTATION constant=%b counterexample=%b input=%S candidate=%S\n%!"
    value witness input
    (PCSP.Problem.str_of_sygus_solution (PCSP.Problem.Sat sol));
  if (not witness) || valid pcsp sol then (
    incr bad;
    printf "FAIL mutated candidate accepted or counterexample missing\n%!")

let () =
  mutation false;
  mutation true;
  for lower = 0 to 3 do
    for upper = 0 to 3 do
      if lower land upper = lower then
        run (sprintf "unary %d/%d" lower upper) (finite 1 lower upper)
    done
  done;
  for mask = 0 to 15 do
    run (sprintf "binary exact %d" mask) (finite 2 mask mask)
  done;
  run "singleton"
    "(set-logic HORN)\n\
     (declare-fun P (Int) Bool)\n\
     (assert (P 0))\n\
     (assert (forall ((x Int)) (=> (P x) (= x 0))))\n\
     (check-sat)\n";
  run "boolean quantified"
    "(set-logic HORN)\n\
     (declare-fun P (Bool) Bool)\n\
     (assert (P true))\n\
     (assert (forall ((x Bool)) (=> (P x) x)))\n\
     (check-sat)\n";
  run "Boolean dependency chain"
    "(set-logic HORN)\n\
     (declare-fun P (Bool) Bool)\n\
     (declare-fun Q (Bool) Bool)\n\
     (declare-fun R (Bool) Bool)\n\
     (assert (P false))\n\
     (assert (forall ((x Bool)) (=> (P x) (Q (not x)))))\n\
     (assert (forall ((x Bool)) (=> (Q x) (R (not x)))))\n\
     (assert (forall ((x Bool)) (=> (R x) (not x))))\n\
     (check-sat)\n";
  run "unused lower relation"
    "(set-logic HORN)\n\
     (declare-fun P (Bool) Bool)\n\
     (declare-fun Q (Bool) Bool)\n\
     (assert (P false))\n\
     (assert (Q true))\n\
     (assert (forall ((x Bool)) (=> (Q x) x)))\n\
     (check-sat)\n";
  printf
    "%d checked candidates, %d mutation checks, %d failed; default %d valid, \
     %d invalid\n\
     %!"
    !checks !mutation_checks !bad !default_valid !default_invalid;
  if !bad > 0 then exit 1
