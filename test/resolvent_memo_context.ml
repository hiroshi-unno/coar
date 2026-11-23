(* A memoised resolvent must observe the current defining environment. *)
open Core
open Ast
module Old = Ast.LogicOld

let passed = ref 0
let failed = ref 0

let check name good =
  if good then incr passed
  else (
    incr failed;
    eprintf "FAIL: %s\n%!" name)

let () =
  if not ClauseGraph.resolvent_memo_on then (
    Core_unix.putenv ~key:"COAR_RESOLVENT_MEMO" ~data:"1";
    never_returns
      (Core_unix.exec ~prog:Stdlib.Sys.executable_name
         ~argv:(Array.to_list (Sys.get_argv ()))
         ()));
  let original_fenv = Old.get_fenv () in
  Common.Timer.protect
    ~finally:(fun () -> Old.set_fenv original_fenv)
    (fun () ->
      let predicate = Ident.Pvar "memo_context_p" in
      let function_ = Ident.Tvar "memo_context_f" in
      let zero = Old.T_int.zero () in
      let atom = Old.Atom.mk_pvar_app predicate [ Old.T_int.SInt ] [ zero ] in
      let literal = Logic.ExtTerm.of_old_atom atom in
      let pure =
        Logic.ExtTerm.of_old_formula
          (Old.Formula.eq
             (Old.Term.mk_fvar_app function_ [ Old.T_int.SInt ] Old.T_int.SInt
                [ zero ])
             zero)
      in
      let clause =
        Clause.canon
          (Map.Poly.empty, Set.Poly.empty, Set.Poly.singleton literal, pure)
      in
      let environment () =
        Map.Poly.singleton
          (Ident.pvar_to_tvar predicate)
          (Logic.Sort.mk_fun [ Logic.IntTerm.SInt; Logic.BoolTerm.SBool ])
      in
      let exi = environment () in
      let define value =
        Old.set_fenv
          (Map.Poly.singleton function_
             ( [ (Ident.Tvar "memo_context_arg", Old.T_int.SInt) ],
               Old.T_int.SInt,
               Old.T_int.mk_int (Z.of_int value),
               false,
               Old.Formula.mk_true () ))
      in
      let resolve exi ~pure_first =
        let _, stage =
          ClauseGraph.resolve_one_step_staged
            ~print:(fun _ -> ())
            `Forward
            ((Map.Poly.empty, literal), Set.Poly.empty)
            exi (clause, Set.Poly.empty)
        in
        let result =
          match stage literal with
          | None -> `No_unifier
          | Some finish -> (
              match finish ~pure_first with
              | None -> `Dropped
              | Some (((_, _, _, phi), _), _, _) ->
                  if Logic.BoolTerm.is_true phi then `True
                  else if Logic.BoolTerm.is_false phi then `False
                  else `Other)
        in
        result
      in
      List.iter [ true; false ] ~f:(fun pure_first ->
          let label = if pure_first then "pure first" else "full" in
          define 0;
          check
            (label ^ ": initial definition")
            (Poly.equal (resolve exi ~pure_first)
               (if pure_first then `Dropped else `True));
          define 1;
          check
            (label ^ ": changed definition")
            (Poly.equal (resolve exi ~pure_first) `False);
          let cold = environment () in
          check (label ^ ": cold control")
            (Poly.equal (resolve cold ~pure_first) `False);
          define 0;
          check
            (label ^ ": definition restored")
            (Poly.equal (resolve cold ~pure_first)
               (if pure_first then `Dropped else `True))));
  printf "resolvent_memo_context: %d ok, %d failed\n%!" !passed !failed;
  if !failed > 0 then exit 1
