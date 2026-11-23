(* Does the finite instance of a problem carry the substituted copy of the
 * problem's OWN function environment, rather than of the process-global one?
 *
 * The finite instantiation of a universally quantified sort replaces the sort
 * by an n-constructor enumeration in a problem, its unknowns and its
 * environments.  The process-global function environment also holds every
 * definition the input declared, including ones preprocessing has stopped
 * applying; handed to the instance as the problem's environment, they become
 * vocabulary for the hypothesis space, which applies every function of the
 * problem's environment to every combination of terms of its argument sorts.
 *
 * Checked, for each size n in {1, 2}, on a problem whose own environment holds
 * one recursive function over the quantified sort while the global one holds
 * that function and a second, unapplied one:
 *   - the instance's environment has exactly the problem's functions;
 *   - each entry is the one the substituted global environment holds (the
 *     same substitution), and no quantified sort is left in it;
 *   - the clauses and the unknowns' signatures are those the instance had
 *     before (only the environment changed);
 *   - the hypothesis space's function applications built from the instance's
 *     environment apply no function the problem does not have, while those
 *     built from the substituted global environment do (the check is not
 *     vacuous: that is what the instance offered before).
 *
 * Run from the repository root:
 *   dune build test/finite_instance_fenv.exe && ./_build/default/test/finite_instance_fenv.exe *)

open Core
open Ast
open Ast.LogicOld
module P = Preprocessing.Preprocessor

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

let text =
  "(set-logic DQHORN)\n\
   (declare-forall-sort T)\n\
   (declare-datatypes ((Lst 1)) ((par (A) ((nil) (cons (hd A) (tl (Lst A)))))))\n\
   (define-fun-rec len ((l (Lst T))) Int (ite ((_ is cons) l) (+ 1 (len (tl l))) 0))\n\
   (define-fun-rec cnt ((l (Lst T)) (x T)) Int (ite ((_ is cons) l) (+ (ite (= (hd l) x) 1 0) (cnt (tl l) x)) 0))\n\
   (declare-fun X (T (Lst T) Int) Bool)\n\
   (assert (forall ((x T) (l (Lst T)) (n Int)) (=> (= n (len l)) (X x l n))))\n\
   (assert (forall ((x T) (l (Lst T)) (n Int)) (=> (X x l n) (>= n 0))))\n\
   (check-sat)\n"

let parse () =
  let file = Filename_unix.temp_file "finite_instance_fenv" ".smt2" in
  Out_channel.write_all file ~data:text;
  let pcsp =
    PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
      ~skolem_pred:true file
  in
  Sys_unix.remove file;
  pcsp

let enumeration n name =
  List.fold (List.init n ~f:Fn.id)
    ~init:(Datatype.make name [ Datatype.mk_dt name [] ] Datatype.FDt)
    ~f:(fun dt i ->
      Datatype.add_cons dt @@ Datatype.mk_cons @@ sprintf "%s_%d" name i)

let svars_of pcsp =
  Set.Poly.union_list
  @@ List.map (Map.Poly.data (PCSP.Problem.senv_of pcsp)) ~f:(fun so ->
      Term.svs_of_sort @@ Logic.ExtTerm.to_old_sort so)

let names fenv = List.map ~f:Ident.name_of_tvar (Map.Poly.keys fenv)

(* an entry as a value [Stdlib.compare] can read *)
let entry_key (args, ret, body, is_rec, prop) = (args, ret, body, is_rec, prop)

let entry_svars (args, ret, _, _, _) =
  Set.Poly.union_list
    (Term.svs_of_sort ret :: List.map args ~f:(fun (_, s) -> Term.svs_of_sort s))

let clauses_key p =
  ( Map.Poly.to_alist (PCSP.Problem.senv_of p),
    List.map (Set.to_list (PCSP.Problem.formulas_of p)) ~f:(fun (senv, t) ->
        (Map.Poly.to_alist senv, t)) )

let applies fenv name =
  Set.exists (Qual.mk_func_app_terms Map.Poly.empty fenv) ~f:(fun t ->
      match t with
      | Term.FunApp (FVar (f, _, _), _, _) ->
          String.equal (Ident.name_of_tvar f) name
      | _ -> false)

let () =
  let pcsp = parse () in
  let global = get_fenv () in
  let find name =
    List.find_map (Map.Poly.to_alist global) ~f:(fun (k, v) ->
        if String.equal (Ident.name_of_tvar k) name then Some (k, v) else None)
  in
  match (find "len", find "cnt") with
  | None, _ | _, None ->
      printf "FAIL setup: the reader did not register len and cnt (global: %s)\n"
        (String.concat ~sep:"," (names global));
      exit 1
  | Some (len_k, len_v), Some (cnt_k, cnt_v) ->
      (* the problem's own environment: [len] only; [cnt] is a definition the
         input declared and no clause applies *)
      let pcsp =
        PCSP.Problem.map_params pcsp ~f:(fun params ->
            { params with PCSP.Params.fenv = Map.Poly.singleton len_k len_v })
      in
      let global =
        Map.Poly.set ~key:cnt_k ~data:cnt_v
          (Map.Poly.set ~key:len_k ~data:len_v global)
      in
      List.iter [ 1; 2 ] ~f:(fun n ->
          let svars = svars_of pcsp in
          check (sprintf "n=%d a quantified sort to substitute" n)
            (not (Set.is_empty svars));
          let smap =
            Map.Poly.of_alist_exn
            @@ List.map (Set.to_list svars) ~f:(fun sv ->
                let name =
                  PCSatCommon.CellQual.finite_sort_instance_name n
                    (Ident.name_of_svar sv)
                in
                let dt = enumeration n name in
                update_dtenv @@ DTEnv.update_dt (get_dtenv ()) dt;
                (sv, T_dt.SDT dt))
          in
          let dtenv = get_dtenv () in
          let dtenv_substituted, fenv_substituted =
            P.finite_instance_envs smap dtenv global
          in
          set_dtenv dtenv_substituted;
          set_fenv fenv_substituted;
          Exn.protect
            ~finally:(fun () ->
              set_dtenv dtenv;
              set_fenv global)
            ~f:(fun () ->
              let inst =
                P.finite_instance_problem smap ~dtenv_substituted
                  ~fenv_substituted pcsp
              in
              let inst_t =
                P.finite_instance_problem ~targeted:true ~fenv:global smap
                  ~dtenv_substituted ~fenv_substituted pcsp
              in
              let ifenv = PCSP.Problem.fenv_of inst in
              check (sprintf "n=%d only the problem's functions" n)
                (List.equal String.equal (names ifenv) [ Ident.name_of_tvar len_k ]);
              check (sprintf "n=%d targeted build the same environment" n)
                (List.equal String.equal (names (PCSP.Problem.fenv_of inst_t))
                   (names ifenv));
              (match (Map.Poly.find ifenv len_k, Map.Poly.find fenv_substituted len_k) with
              | Some e, Some g ->
                  check (sprintf "n=%d entry equals the global substitution" n)
                    (Stdlib.compare (entry_key e) (entry_key g) = 0);
                  check (sprintf "n=%d no quantified sort left" n)
                    (Set.is_empty (Set.inter (entry_svars e) svars))
              | _ -> check (sprintf "n=%d entry present" n) false);
              (* the clauses: as built with the global environment in the
                 problem, i.e. only the environment differs *)
              let old_style =
                P.finite_instance_problem smap ~dtenv_substituted
                  ~fenv_substituted
                  (PCSP.Problem.map_params pcsp ~f:(fun params ->
                       { params with PCSP.Params.fenv = global }))
              in
              check (sprintf "n=%d clauses and signatures unchanged" n)
                (Stdlib.compare (clauses_key inst) (clauses_key old_style) = 0);
              let cnt_name = Ident.name_of_tvar cnt_k in
              check (sprintf "n=%d no application of an unapplied definition" n)
                (not (applies ifenv cnt_name));
              check (sprintf "n=%d non-vacuous: the global one offers it" n)
                (applies fenv_substituted cnt_name)));
      printf "finite_instance_fenv: %d ok, %d failed\n" !ok !bad;
      if !bad > 0 then exit 1
