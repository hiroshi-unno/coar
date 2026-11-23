(* An instrument, not a check: what the file entry's known-function context
   admission asks on one input.  Reads the input as the entry point does,
   builds the original constraints the admission asserts, and prints their
   number and size, which of them apply a known function, and how many are
   left after pure-unknown elimination (an unknown occurring only positively
   is set true, only negatively false, the constraints simplified and the
   true ones dropped, to a fixed point), with no solver asked.

     dune build test/admission_census.exe && ./_build/default/test/admission_census.exe FILE *)
open Core
open Ast
open Ast.LogicOld

(* the polarities at which each unknown occurs; an occurrence inside a term,
   an [iff], an [xor] or a [let] definition counts as both *)
let polarities phis =
  let tbl = Hashtbl.Poly.create () in
  let add p pol =
    Hashtbl.update tbl p ~f:(function
      | None -> (pol, not pol)
      | Some (pos, neg) -> (pos || pol, neg || not pol))
  in
  let both_term t = Set.iter (Term.pvs_of t) ~f:(fun p -> add p true; add p false) in
  let both phi = Set.iter (Formula.pvs_of phi) ~f:(fun p -> add p true; add p false) in
  let rec go pol = function
    | Formula.Atom (Atom.App (Predicate.Var (p, _), args, _), _) ->
        add p pol;
        List.iter args ~f:both_term
    | Formula.Atom (a, _) -> Set.iter (Atom.pvs_of a) ~f:(fun p -> add p true; add p false)
    | Formula.UnaryOp (Not, phi, _) -> go (not pol) phi
    | Formula.BinaryOp ((And | Or), a, b, _) -> go pol a; go pol b
    | Formula.BinaryOp (Imply, a, b, _) -> go (not pol) a; go pol b
    | Formula.BinaryOp ((Iff | Xor), a, b, _) -> both a; both b
    | Formula.Bind (_, _, phi, _) -> go pol phi
    | Formula.LetRec _ as phi -> both phi
    | Formula.LetFormula (_, _, def, body, _) -> both_term def; go pol body
  in
  List.iter phis ~f:(go true);
  tbl

let () =
  let file = (Sys.get_argv ()).(1) in
  let pcsp =
    PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
      ~skolem_pred:true file
  in
  let fenv = PCSP.Problem.fenv_of pcsp in
  let known_senv =
    Logic.of_old_sort_env_map
      (Map.Poly.map fenv ~f:(fun (formals, sret, _, _, _) ->
           Sort.mk_fun (List.map formals ~f:snd @ [ sret ])))
  in
  let phis =
    PCSP.Problem.formulas_of pcsp |> Set.to_list
    |> List.map ~f:(fun (uni_senv, phi) ->
           Formula.mk_forall_if_bounded
             (Map.Poly.to_alist @@ Logic.to_old_sort_env_map uni_senv)
             (Logic.ExtTerm.to_old_fml (PCSP.Problem.senv_of pcsp)
                (Map.Poly.merge known_senv uni_senv ~f:(fun ~key:_ -> function
                   | `Left sort | `Right sort -> Some sort
                   | `Both (_, sort) -> Some sort))
                phi))
  in
  let size phis = List.sum (module Int) phis ~f:Formula.ast_size in
  let applies_known phi =
    Set.exists (Formula.fvar_apps_of phi) ~f:(function
      | Term.FunApp (FVar (v, _, _), _, _) -> Map.Poly.mem fenv v
      | _ -> false)
  in
  printf "FENV %d entries: %s\n" (Map.Poly.length fenv)
    (String.concat ~sep:" " (List.map (Map.Poly.keys fenv) ~f:Ident.name_of_tvar));
  printf "PHIS %d size %d; %d apply a known function (size %d)\n%!"
    (List.length phis) (size phis)
    (List.count phis ~f:applies_known)
    (size (List.filter phis ~f:applies_known));
  let rec pure round phis =
    let tbl = polarities phis in
    let sub =
      Hashtbl.fold tbl ~init:Map.Poly.empty ~f:(fun ~key ~data sub ->
          match data with
          | true, false -> Map.Poly.set sub ~key ~data:true
          | false, true -> Map.Poly.set sub ~key ~data:false
          | _ -> sub)
    in
    if Map.Poly.is_empty sub then (round, phis)
    else
      let phis =
        List.filter_map phis ~f:(fun phi ->
            let phi =
              Formula.map_atom phi ~f:(function
                | Atom.App (Predicate.Var (p, _), _, _) as a -> (
                    match Map.Poly.find sub p with
                    | Some true -> Formula.mk_true ()
                    | Some false -> Formula.mk_false ()
                    | None -> Formula.mk_atom a)
                | a -> Formula.mk_atom a)
              |> Evaluator.simplify
            in
            if Formula.is_true phi then None else Some phi)
      in
      printf "ROUND %d: %d pure unknowns, %d constraints left, size %d\n%!"
        round (Map.Poly.length sub) (List.length phis) (size phis);
      pure (round + 1) phis
  in
  let rounds, left = pure 1 phis in
  printf "PURE %d rounds: %d constraints left, size %d; %d apply a known function\n"
    rounds (List.length left) (size left) (List.count left ~f:applies_known)
