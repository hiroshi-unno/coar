(* Does [CheckCnf.name_problem] return what it returned before the merged
   environment ([exi_senv] with the names drawn so far) was kept up to date
   instead of rebuilt at every node?  The previous function is copied here as
   the reference.  On random problems of formulas in negation normal form over
   unary predicates (atoms mostly negative, as in a check's body) and pure
   comparisons of the universals, at several bounds, with and without
   [by_size], both are run from the same fresh-name counter and must return
   the same count of replaced formulas, the same names, the same formulas and
   the same predicates.  The reference follows the current function in
   everything but the environment it reads, including the rule that a
   formula with no name drawn is replaced by its rebuilt form when that form
   counts fewer clauses.  Mutation: the reference run from another counter
   differs on some problem, so the comparison can fail.

   Build and run from the repository root with
     dune build test/name_problem_merged.exe && ./_build/default/test/name_problem_merged.exe *)

open Core
open Common.Ext
open Ast
module C = MuStrat.Solver.CheckCnf

let reference_name_problem ?(by_size = false) ~bound pcsp =
  if PCSP.Problem.is_cnf pcsp then (0, 0, pcsp)
  else
    let params = PCSP.Problem.params_of pcsp in
    let exi_senv = PCSP.Problem.senv_of pcsp in
    let formulas = Set.to_list (PCSP.Problem.formulas_of pcsp) in
    let taken =
      Set.Poly.union_list
        (List.concat_map formulas ~f:(fun (uni_senv, phi) ->
             [ Map.Poly.key_set uni_senv; Logic.ExtTerm.fvs_of phi ]))
    in
    let new_senv = ref Map.Poly.empty in
    let fresh sort =
      let n =
        Ident.mk_fresh_tvar_avoiding ~prefix:"Dsj_"
          ~taken:(fun v ->
            Map.Poly.mem exi_senv v || Set.mem taken v
            || Map.Poly.mem !new_senv v)
          ()
      in
      new_senv := Map.Poly.set !new_senv ~key:n ~data:sort;
      n
    in
    let exi_senv_of () = Map.force_merge exi_senv !new_senv in
    let replaced = ref 0 in
    let simplified = ref 0 in
    let formulas =
      List.concat_map formulas ~f:(fun (uni_senv, phi) ->
          (* the steps below are phases of the account (a phase returns
             what its body returns, so they change nothing computed) *)
          let nnf =
            Common.PhaseTime.with_phase "nnf" (fun () ->
                Logic.BoolTerm.nnf_of phi)
          in
          let counted =
            Common.PhaseTime.with_phase "count" @@ fun () ->
            try Some (C.cnf_size exi_senv uni_senv nnf)
            with exn when not (Common.Timer.is_async exn) -> None
          in
          let size = Option.value counted ~default:0 in
          if
            (match counted with
            | Some n -> n < C.min_multiplying_count
            | None -> false)
            || (size <= bound && not by_size)
          then [ (uni_senv, phi) ]
          else
            let names_before = !new_senv in
            let phi', defs =
              Common.PhaseTime.with_phase "name" (fun () ->
                  C.name_disjunctions ~fresh ~exi_senv_of uni_senv nnf)
            in
            let smaller () =
              Common.PhaseTime.with_phase "smaller" @@ fun () ->
              let exi = exi_senv_of () in
              let named =
                List.fold
                  ((uni_senv, phi') :: defs)
                  ~init:0
                  ~f:(fun acc (senv, t) ->
                    C.cnf_add acc
                      (snd (C.cnf_weight exi senv (Logic.BoolTerm.nnf_of t))))
              in
              named < snd (C.cnf_weight exi_senv uni_senv nnf)
            in
            if List.is_empty defs then
              if Option.is_some counted
                 && C.cnf_size exi_senv uni_senv phi' < size
              then (
                incr simplified;
                [ (uni_senv, phi') ])
              else [ (uni_senv, phi) ]
            else if size > bound then (
              incr replaced;
              (uni_senv, phi') :: defs)
            else if smaller () then (
              incr replaced;
              (* one stderr line per formula named by size alone, for a
                 census of where the field acts; nothing without the
                 variable *)
              if false then
                eprintf "mustrat-size-naming: clauses=%d names=%d\n%!" size
                  (List.length defs);
              (uni_senv, phi') :: defs)
            else (
              new_senv := names_before;
              [ (uni_senv, phi) ]))
    in
    if Map.Poly.is_empty !new_senv && !simplified = 0 then (0, 0, pcsp)
    else
      let params =
        {
          params with
          PCSP.Params.senv = Map.force_merge params.PCSP.Params.senv !new_senv;
          kind_map =
            Kind.add_kinds (Map.Poly.key_set !new_senv) Kind.Ord
              params.PCSP.Params.kind_map;
        }
      in
      ( !replaced,
        Map.Poly.length !new_senv,
        PCSP.Problem.of_formulas ~params (Set.Poly.of_list formulas) )

let oks = ref 0
let fails = ref 0

let check name ok =
  if ok then incr oks
  else (
    incr fails;
    printf "FAIL %s
" name)

let preds = List.init 4 ~f:(fun i -> Ident.Tvar (sprintf "P%d" i))
let xs = List.init 2 ~f:(fun i -> Ident.Tvar (sprintf "x%d" i))

let exi_senv =
  Map.Poly.of_alist_exn
    (List.map preds ~f:(fun p ->
         (p, Logic.Sort.mk_fun [ Logic.IntTerm.SInt; Logic.BoolTerm.SBool ])))

let uni_senv =
  Map.Poly.of_alist_exn (List.map xs ~f:(fun x -> (x, Logic.IntTerm.SInt)))

let rand_x rng =
  Logic.ExtTerm.mk_var (List.random_element_exn ~random_state:rng xs)

let rec random_nnf rng depth =
  if depth = 0 || Random.State.int rng 5 = 0 then
    if Random.State.int rng 3 > 0 then
      let p =
        Logic.ExtTerm.mk_var_app
          (List.random_element_exn ~random_state:rng preds)
          [ rand_x rng ]
      in
      if Random.State.int rng 5 = 0 then p else Logic.BoolTerm.neg_of p
    else
      Logic.ExtTerm.geq_of (rand_x rng)
        (Logic.ExtTerm.mk_int (Z.of_int (Random.State.int rng 5)))
  else
    let k = 2 + Random.State.int rng 2 in
    let args = List.init k ~f:(fun _ -> random_nnf rng (depth - 1)) in
    if Random.State.bool rng then Logic.BoolTerm.and_of args
    else Logic.BoolTerm.or_of args

let summary (replaced, names, pcsp) =
  ( replaced,
    names,
    PCSP.Problem.formulas_of pcsp,
    PCSP.Problem.senv_of pcsp )

let same (r1, n1, f1, s1) (r2, n2, f2, s2) =
  r1 = r2 && n1 = n2 && Set.equal f1 f2
  && Map.Poly.equal Stdlib.( = ) s1 s2

let () =
  let rng = Random.State.make [| 29102026 |] in
  let named = ref 0 and mutant_differs = ref 0 in
  for i = 1 to 400 do
    let formulas =
      List.init
        (1 + Random.State.int rng 6)
        ~f:(fun _ -> (uni_senv, random_nnf rng (2 + Random.State.int rng 4)))
    in
    let pcsp =
      PCSP.Problem.of_formulas
        ~params:(PCSP.Params.make exi_senv)
        (Set.Poly.of_list formulas)
    in
    List.iter [ (false, 4); (false, 30); (true, 1000) ] ~f:(fun (by_size, bound) ->
        let start = Atomic.get Ident.tvar_count + 100_000 in
        Atomic.set Ident.tvar_count start;
        let r = summary (C.name_problem ~by_size ~bound pcsp) in
        Atomic.set Ident.tvar_count start;
        let r' = summary (reference_name_problem ~by_size ~bound pcsp) in
        let (_, names, _, _) = r in
        if names > 0 then incr named;
        check
          (sprintf "problem %d by_size=%b bound=%d" i by_size bound)
          (same r r');
        if names > 0 then (
          Atomic.set Ident.tvar_count (start + 77);
          let m = summary (reference_name_problem ~by_size ~bound pcsp) in
          if not (same r m) then incr mutant_differs))
  done;
  check (sprintf "%d runs drew names" !named) (!named > 100);
  (* the cost the change removes, printed (not checked: a time): one problem
     of many formulas, each naming several disjunctions, so that the names
     drawn grow while every later formula is walked *)
  (* with as many predicates as a strategy check has (150 more, unused by
     the formulas): the merge folded the smaller of the two maps into the
     larger at every node *)
  let wide_senv =
    List.fold (List.init 150 ~f:Fn.id) ~init:exi_senv ~f:(fun m i ->
        Map.Poly.set m
          ~key:(Ident.Tvar (sprintf "Q%d" i))
          ~data:(Logic.Sort.mk_fun [ Logic.IntTerm.SInt; Logic.BoolTerm.SBool ]))
  in
  let big =
    PCSP.Problem.of_formulas
      ~params:(PCSP.Params.make wide_senv)
      (Set.Poly.of_list
         (List.init 300 ~f:(fun _ -> (uni_senv, random_nnf rng 7))))
  in
  let time f =
    let t0 = Time_float.now () in
    let r = f () in
    (r, Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) t0))
  in
  let start = Atomic.get Ident.tvar_count + 100_000 in
  Atomic.set Ident.tvar_count start;
  let r, t_new = time (fun () -> summary (C.name_problem ~by_size:true ~bound:1000 big)) in
  Atomic.set Ident.tvar_count start;
  let r', t_old =
    time (fun () -> summary (reference_name_problem ~by_size:true ~bound:1000 big))
  in
  let (_, names, _, _) = r in
  check "the large problem: the same result" (same r r');
  printf "large problem: %d names, %.3f s kept up to date, %.3f s rebuilt per node\n"
    names t_new t_old;
  check
    (sprintf "mutation: another counter differs on %d runs" !mutant_differs)
    (!mutant_differs > 0);
  printf "name_problem_merged: %d passed, %d failed
" !oks !fails;
  if !fails > 0 then exit 1
