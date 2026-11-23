(* Replays dumped binary interpolation queries against interpolation
   engines, in one process, to decide whether a new engine is worth wiring
   into a solver before any solver uses it.

   Input: a directory of query files written by [Interpolation.QueryDump]
   (MuCyc writes one per call of its interpolation when
   COAR_INTERP_DUMP_DIR is set).  Each query [(args, phi1, phi2)] asks for
   [I] over [args] with [phi1 => I] and [I => phi2] valid.  The engines:
   - [spacer]: the CHC leaf ([Interpolant.Spacer_chc]) with Spacer through
     the constraint-solver interface (config/solver/spacer_sol.json, a 10 s
     budget per query), MuCyc's own route;
   - [sr_farkas]: the recursion-free search [Single_refutation] over the
     two-clause system [I(args) <= phi1], [bot <= I(args) /\ not phi2] with
     the leaf list [Farkas_lra];
   - [farkas]: the leaf [Farkas_lra] asked the binary query directly
     (a decline printed with its reason);
   - [farkas_lia]: the leaf [Farkas_lia] likewise (integer queries only).
   Every answer is checked here, independently of each engine's own check:
   quantifier-free, free variables among [args], [phi1 => I] valid and
   [I /\ not phi2] unsatisfiable, each by Z3 with a 10 s budget; an answer a
   check refutes is a FAILURE and is printed first.  Per engine: answered,
   declined, "none" (the engine says no interpolant exists), errors, check
   failures, median and maximum time, and the distribution of interpolant
   sizes (atom occurrences).

   Run from the repository root:
     ./_build/default/test/interp_replay.exe DIR [ENGINE...] *)

open Core
open Ast
open Ast.LogicOld
module I = Interpolation.Interpolant
module R = Interpolation.RecursionFreeChc

let rec size = function
  | Formula.Atom _ -> 1
  | Formula.UnaryOp (_, p, _) -> size p
  | Formula.BinaryOp (_, a, b, _) -> size a + size b
  | Formula.Bind (_, _, p, _) -> size p
  | _ -> 1

let now () = Time_float.now ()
let secs t0 = Time_float.Span.to_sec (Time_float.diff (now ()) t0)

type outcome =
  | Answer of Formula.t
  | Declined of string
  | None_exists
  | Failed of string

let spacer_solver =
  lazy
    (let cfg =
       match
         PCSPSolver.Config.load_ext_file
           (Common.Util.ExtFile.Filename "./config/solver/spacer_sol.json")
       with
       | Ok c -> Common.Util.ExtFile.unwrap_or_abort c
       | Error e -> failwith (Error.to_string_hum e)
     in
     let module S = PCSPSolver.Solver.Make (struct
       let config = cfg
     end) in
     fun ~bpvs chcs ->
       S.reset ();
       S.solve ~timeout:(Some 10) ~bpvs chcs)

let engine_spacer args phi1 phi2 =
  match
    I.binary ~leaves:[ I.Spacer_chc ] ~solve_chc:(Lazy.force spacer_solver)
      ~qelim:Fn.id args phi1 phi2
  with
  | I.Interpolant i -> Answer i
  | I.No_interpolant -> None_exists
  | I.Declined -> Declined "unknown or timeout"

(* the leaf [Farkas_lra] as [Interpolant.binary] asks it, with the reason
   for a decline *)
let engine_farkas_of ~integer args phi1 phi2 =
  match I.farkas_leaf_why ~integer args phi1 phi2 with
  | Ok i -> Answer i
  | Error reason -> Declined reason

let engine_sr args phi1 phi2 =
  let p = Ident.Pvar "replay_I" in
  let app =
    { R.pred = p; args = List.map args ~f:(fun (v, s) -> Term.mk_var v s) }
  in
  let sys =
    {
      R.preds = [ (p, args) ];
      clauses =
        [
          { R.head = Some app; body = []; phi = phi1 };
          { R.head = None; body = [ app ]; phi = Formula.mk_neg phi2 };
        ];
    }
  in
  match
    R.solve ~search:R.Single_refutation ~leaves:[ I.Farkas_lra ]
      ~solve_chc:(fun ~bpvs:_ _ -> failwith "no CHC leaf")
      ~qelim:Fn.id ~timeout:10000 ~id:None sys
  with
  | R.Solved theta -> (
      match List.Assoc.find theta p ~equal:Ident.pvar_equal with
      | Some i -> Answer i
      | None -> Failed "no solution for the predicate")
  | R.No_solution _ -> None_exists
  | R.Declined reason -> Declined reason

let engines =
  [
    ("spacer", engine_spacer);
    ("sr_farkas", engine_sr);
    ("farkas", engine_farkas_of ~integer:false);
    ("farkas_lia", engine_farkas_of ~integer:true);
  ]

(* the independent check of an answer; [None] when it passes *)
let check args phi1 phi2 i =
  let fenv = get_fenv () in
  let fvs = Set.Poly.map (Formula.term_sort_env_of i) ~f:fst in
  if not (Formula.is_quantifier_free i) then Some "quantified"
  else if not (Set.is_subset fvs ~of_:(Set.Poly.of_list (List.map args ~f:fst)))
  then Some "vocabulary"
  else
    let valid phi =
      Z3Smt.Z3interface.is_valid ~timeout:(Some 10000) ~id:None fenv phi
    in
    if not (valid (Formula.mk_imply phi1 i)) then Some "A does not imply I"
    else
      match
        Z3Smt.Z3interface.check_sat ~timeout:(Some 10000) ~id:None fenv
          [ i; Formula.mk_neg phi2 ]
      with
      | `Unsat -> None
      | `Sat _ -> Some "I /\\ B satisfiable"
      | _ -> Some "I /\\ B undecided"

type stats = {
  mutable answered : int;
  mutable declined : int;
  mutable none : int;
  mutable errors : int;
  mutable check_failed : int;
  mutable times : float list;
  mutable sizes : int list;
}

let () =
  let argv = Sys.get_argv () in
  if Array.length argv < 2 then (
    eprintf "usage: interp_replay.exe DIR [ENGINE...]\n";
    exit 2);
  let dir = argv.(1) in
  let wanted =
    if Array.length argv > 2 then
      Array.to_list (Array.sub argv ~pos:2 ~len:(Array.length argv - 2))
    else List.map engines ~f:fst
  in
  let engines =
    List.filter engines ~f:(fun (n, _) -> List.mem wanted n ~equal:String.equal)
  in
  let files =
    Sys_unix.readdir dir |> Array.to_list
    |> List.filter ~f:(fun f -> Filename.check_suffix f ".smt2")
    |> List.sort ~compare:String.compare
  in
  let stats =
    List.map engines ~f:(fun (n, _) ->
        ( n,
          {
            answered = 0;
            declined = 0;
            none = 0;
            errors = 0;
            check_failed = 0;
            times = [];
            sizes = [];
          } ))
  in
  let failures = ref [] and unreadable = ref 0 in
  List.iter files ~f:(fun f ->
      let path = Filename.concat dir f in
      match Interpolation.QueryDump.read path with
      | exception exn when not (Common.Timer.is_async exn) ->
          incr unreadable;
          printf "%s\tunreadable\t%s\n%!" f (Exn.to_string exn)
      | args, phi1, phi2, source ->
          List.iter engines ~f:(fun (name, run) ->
              let st = List.Assoc.find_exn stats name ~equal:String.equal in
              let t0 = now () in
              let outcome =
                try run args phi1 phi2
                with exn when not (Common.Timer.is_async exn) ->
                  Failed (Exn.to_string exn)
              in
              let t = secs t0 in
              st.times <- t :: st.times;
              let detail =
                match outcome with
                | Answer i -> (
                    st.answered <- st.answered + 1;
                    st.sizes <- size i :: st.sizes;
                    match check args phi1 phi2 i with
                    | None ->
                        sprintf "answer\t%d\t%s" (size i) (Formula.str_of i)
                    | Some why ->
                        st.check_failed <- st.check_failed + 1;
                        failures :=
                          sprintf "%s %s: %s (I = %s)" f name why
                            (Formula.str_of i)
                          :: !failures;
                        sprintf "CHECK-FAILED %s\t%d\t%s" why (size i)
                          (Formula.str_of i))
                | Declined r ->
                    st.declined <- st.declined + 1;
                    "declined\t\t" ^ r
                | None_exists ->
                    st.none <- st.none + 1;
                    "none\t\t"
                | Failed e ->
                    st.errors <- st.errors + 1;
                    "error\t\t" ^ String.prefix e 200
              in
              printf "%s\t%s\t%s\t%.3f\t%s\n%!" f (Filename.basename source)
                name t detail));
  let median l =
    match List.sort l ~compare:Float.compare with
    | [] -> Float.nan
    | s -> List.nth_exn s (List.length s / 2)
  in
  let maxf l = List.fold l ~init:0. ~f:Float.max in
  let buckets l =
    let b lo hi = List.count l ~f:(fun x -> x >= lo && x <= hi) in
    sprintf "1:%d 2-3:%d 4-7:%d 8-15:%d 16+:%d" (b 1 1) (b 2 3) (b 4 7) (b 8 15)
      (b 16 Int.max_value)
  in
  printf "\n== check failures: %d\n" (List.length !failures);
  List.iter (List.rev !failures) ~f:(printf "  %s\n");
  printf "== queries: %d (unreadable %d)\n" (List.length files) !unreadable;
  List.iter stats ~f:(fun (n, st) ->
      printf
        "== %s: answered %d, declined %d, none %d, errors %d, check failures \
         %d; time median %.3f s max %.3f s; sizes %s\n"
        n st.answered st.declined st.none st.errors st.check_failed
        (median st.times) (maxf st.times) (buckets st.sizes));
  printf "DONE\n"
