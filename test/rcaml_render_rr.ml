(* Is RCaml's rendering of a result refinement as an OCaml predicate
   ([RCaml.ConcreteEval.render_refinement]) an upper approximation of the
   refinement, and exact when it says so?

   The native replay of a failing run applies that predicate to the native
   result, and an [invalid] whose run returned a value outside its result
   type rests on the predicate being false there.  That is sound only if
   the predicate is implied by the refinement (read with its free variables
   universally quantified, as in the subtyping constraint the assertion
   stands for): a predicate false where the refinement holds would confirm a
   wrong [invalid].  When the rendering is marked exact, a predicate true
   where the refinement fails would make the replay report a disagreement
   with a correct evaluator.

   For each input (default: every [.ml] file under the directories given by
   [RCAML_RR_DIRS], or [benchmarks/OCaml/safety]), the program is read as
   RCaml reads it, and for each assertion, each small first-order valuation
   of its first-order arguments (sizes 0-2, at most 12 valuations) and each
   small first-order result value (sizes 0-4, at most 48), it
   - renders the result type's refinement under the argument values;
   - decides the refinement itself with Z3, independently of the evaluator:
     the result type's own refinements (a datatype's parameter refinements
     excluded, as the rendering excludes them) with the values substituted,
     valid or not with the remaining variables universally quantified;
     a formula Z3 may not return on, with a predicate variable, with a sort
     variable, ill-sorted, or naming a top-level binding is not decided;
   - evaluates the predicate on the value natively, with the [ocaml]
     toplevel, in a script holding the program's type and exception
     declarations and the overflow-recording integer operations the replay
     defines.
   A case is UNSOUND when Z3 says valid and the predicate is false natively
   without overflow, and INEXACT when the rendering is marked exact, Z3 says
   not valid and the predicate is true.  Prints one FAIL line per such case
   and ends with "DONE files=N ... unsound=U inexact=E"; exit 1 when either
   is non-zero.  Needs [ocaml] on PATH; run from the repository root. *)
open Core
module CE = RCaml.ConcreteEval
module LO = Ast.LogicOld
module Rtype = Ast.Rtype

let rcaml_config =
  match Yojson.Safe.from_file "config/solver/rcaml.json" with
  | `List [ _; json ] -> Result.ok_or_failwith (RCaml.Config.of_yojson json)
  | _ -> failwith "expected an RCaml configuration"

module Cgen = RCaml.Cgen.Make (struct
  let config = rcaml_config
end)

let fails = ref 0

let fail fmt =
  ksprintf
    (fun s ->
      incr fails;
      print_endline ("FAIL " ^ s))
    fmt

let max_results = 48
let max_valuations = 12

(* the values of [sort] of sizes [lo..hi], at most [n] *)
let values sort ~hi ~n =
  Sequence.to_list
  @@ Sequence.take
       (Sequence.concat_map (Sequence.range 0 hi ~stop:`inclusive) ~f:(fun s ->
            CE.values_of_sort sort s))
       n

(* the result type's own refinements as one formula over the refined value
   [r] of sort [sort] and the bound argument values: the top-level refinement
   and, for a tuple, its components', with the values substituted *)
let rec truth_formula env sort (t : Rtype.t) (r : CE.AValue.t) =
  let subst x phi =
    let sub =
      Map.Poly.fold env ~init:(Map.Poly.singleton x (CE.term_of_value sort r))
        ~f:(fun ~key ~data:(s, v) acc ->
          if Ast.Ident.tvar_equal key x then acc
          else Map.Poly.set acc ~key ~data:(CE.term_of_value s v))
    in
    LO.Formula.subst sub phi
  in
  match (t, sort, r) with
  | Rtype.RGeneral (_, _, (x, phi)), _, _ -> subst x phi
  | Rtype.RTuple (ts, (x, phi)), LO.T_tuple.STuple sorts, CE.AValue.TupleCons vs
    when List.length ts = List.length vs && List.length sorts = List.length vs
    ->
      LO.Formula.and_of
        (subst x phi
        :: List.map3_exn ts sorts vs ~f:(fun t s v -> truth_formula env s t v))
  | _ -> CE.stuck "a result type the test does not read"

(* why a refinement was not decided, by reason, for the final line *)
let undecided_reasons = Hashtbl.create (module String)

let undecided why =
  Hashtbl.incr undecided_reasons why;
  None

let decide ~toplevel phi =
  let sorts = LO.Formula.term_sort_env_of phi in
  let ground s =
    match LO.Term.svs_of_sort s with
    | svs -> Set.is_empty svs
    | exception exn_ when not (Common.Timer.is_async exn_) -> false
  in
  if not (Set.is_empty (LO.Formula.pvs_of phi)) then undecided "pvar"
  else if Set.length (Set.Poly.map sorts ~f:fst) <> Set.length sorts then
    undecided "ill-sorted"
  else if Set.exists sorts ~f:(fun (_, s) -> not (ground s)) then
    undecided "sort-var"
  else if
    Set.exists (LO.Formula.tvs_of phi) ~f:(fun x ->
        Set.mem toplevel (Ast.Ident.name_of_tvar x))
  then undecided "toplevel-name"
  else if Z3Smt.Z3interface.may_not_return phi then undecided "may-not-return"
  else
    match
      Z3Smt.Z3interface.decide_valid ~timeout:(Some 2000) ~id:None
        (LO.get_fenv ()) phi
    with
    | `Valid -> Some true
    | `Invalid -> Some false
    | `Undecided _ -> undecided "z3-undecided"
    | exception exn_ when not (Common.Timer.is_async exn_) ->
        undecided ("z3-raised:" ^ String.prefix (Exn.to_string exn_) 40)

(* the native prelude: the overflow-recording integer operations the
   rendering names, as the replay defines them *)
let prelude =
  String.concat
    [
      "let coar_overflowed = ref false\n";
      "let coar_add (a : int) (b : int) : int = let r = Stdlib.( + ) a b in\n";
      "  if Stdlib.( && ) (Stdlib.( = ) (a >= 0) (b >= 0)) (Stdlib.( <> ) (r >= 0) (a >= 0))\n";
      "  then coar_overflowed := true; r\n";
      "let coar_sub (a : int) (b : int) : int = let r = Stdlib.( - ) a b in\n";
      "  if Stdlib.( && ) (Stdlib.( <> ) (a >= 0) (b >= 0)) (Stdlib.( <> ) (r >= 0) (a >= 0))\n";
      "  then coar_overflowed := true; r\n";
      "let coar_mul (a : int) (b : int) : int = let r = Stdlib.( * ) a b in\n";
      "  if Stdlib.( && ) (a <> 0)\n";
      "       (Stdlib.( || ) (Stdlib.( <> ) (Stdlib.( / ) r a) b)\n";
      "          (Stdlib.( && ) (a = -1) (b = Stdlib.min_int)))\n";
      "  then coar_overflowed := true; r\n";
      "let coar_neg (a : int) : int = if a = Stdlib.min_int then coar_overflowed := true; Stdlib.( ~- ) a\n";
      "let coar_abs (a : int) : int = if a = Stdlib.min_int then coar_overflowed := true; Stdlib.abs a\n";
    ]

(* the program's type and exception declarations, as OCaml source *)
let declarations (program : Typedtree.structure) =
  let items =
    List.filter program.Typedtree.str_items ~f:(fun it ->
        match it.Typedtree.str_desc with
        | Typedtree.Tstr_type _ | Typedtree.Tstr_exception _
        | Typedtree.Tstr_typext _ ->
            true
        | _ -> false)
  in
  Pprintast.string_of_structure
    (Untypeast.untype_structure { program with Typedtree.str_items = items })
  ^ "\n"

type case = {
  where : string;
  pred : string;
  exact : bool;
  value : string;
  truth : bool option;
}

(* runs the cases' predicates natively in one script; per case, [Some
   (result, overflowed)] or [None] when the script did not run *)
let run_native decls cases =
  let buf = Buffer.create 4096 in
  Buffer.add_string buf prelude;
  Buffer.add_string buf decls;
  List.iteri cases ~f:(fun i c ->
      Buffer.add_string buf
        (sprintf
           "let () = coar_overflowed := false; let b = (try Some ((%s) (%s)) \
            with _ -> None) in print_endline (Printf.sprintf \"RR %d %%s %%b\" \
            (match b with Some true -> \"true\" | Some false -> \"false\" | \
            None -> \"raised\") !coar_overflowed)\n"
           c.pred c.value i));
  let file = Filename_unix.temp_file "rcaml_rr" ".ml" in
  Out_channel.write_all file ~data:(Buffer.contents buf);
  let out = file ^ ".out" in
  let rc = Sys_unix.command (sprintf "ocaml %s > %s 2> %s.err" file out out) in
  let lines = try In_channel.read_lines out with _ -> [] in
  let err = try In_channel.read_all (out ^ ".err") with _ -> "" in
  let tbl = Hashtbl.create (module Int) in
  List.iter lines ~f:(fun l ->
      match String.split l ~on:' ' with
      | [ "RR"; i; r; o ] ->
          Hashtbl.set tbl ~key:(Int.of_string i) ~data:(r, Bool.of_string o)
      | _ -> ());
  List.iter [ file; out; out ^ ".err" ] ~f:(fun f ->
      try Core_unix.unlink f with _ -> ());
  (rc, err, List.mapi cases ~f:(fun i _ -> Hashtbl.find tbl i))

let () =
  let args = List.tl_exn (Array.to_list (Sys.get_argv ())) in
  let inputs =
    if not (List.is_empty args) then args
    else
      let dirs =
        match Sys.getenv "RCAML_RR_DIRS" with
        | Some d -> String.split d ~on:':'
        | None -> [ "benchmarks/OCaml/safety" ]
      in
      List.concat_map dirs ~f:(fun d ->
          let ic =
            Core_unix.open_process_in
              (sprintf "find %s -name '*.ml' | sort" (Filename.quote d))
          in
          let l = In_channel.input_lines ic in
          ignore (Core_unix.close_process_in ic);
          l)
  in
  let asserts = ref 0 and ncases = ref 0 and skipped_asserts = ref 0 in
  let tvalid = ref 0 and tinvalid = ref 0 and tnone = ref 0 in
  let nfalse = ref 0 and ntrue = ref 0 and nexact = ref 0 in
  let unsound = ref 0 and inexact = ref 0 and raised = ref 0 in
  let overflow = ref 0 and unread = ref 0 and nonative = ref 0 in
  List.iter inputs ~f:(fun file ->
      match Cgen.from_ml_file rcaml_config.cgen_config file with
      | exception exn_ when not (Common.Timer.is_async exn_) -> incr unread
      | Error _ -> incr unread
      | Ok _ -> (
          match !Cgen.typed_program with
          | None -> incr unread
          | Some program ->
              let ctx = CE.make_ctx ~closed_only:false program in
              let toplevel = ctx.CE.toplevel_names in
              let cases =
                List.concat_map (Hashtbl.to_alist Cgen.assertion_specs)
                  ~f:(fun (info, (_, rty)) ->
                    match
                      let spec = CE.spec_of rty in
                      let rsort = CE.sort_of_arg spec.CE.result in
                      let fo =
                        List.filter_map spec.CE.args ~f:(fun (y, t) ->
                            match CE.sort_of_arg t with
                            | s -> Some (y, s)
                            | exception CE.Stuck _ -> None)
                      in
                      let valuations =
                        List.fold fo ~init:[ Map.Poly.empty ]
                          ~f:(fun envs (y, s) ->
                            List.concat_map envs ~f:(fun env ->
                                List.map (values s ~hi:2 ~n:3) ~f:(fun v ->
                                    Map.Poly.set env ~key:y ~data:(s, v))))
                        |> fun l -> List.take l max_valuations
                      in
                      let results = values rsort ~hi:4 ~n:max_results in
                      (spec, rsort, valuations, results)
                    with
                    | exception CE.Stuck _ ->
                        incr skipped_asserts;
                        []
                    | spec, rsort, valuations, results ->
                        incr asserts;
                        List.concat_map valuations ~f:(fun senv ->
                            let env = Map.Poly.map senv ~f:snd in
                            match
                              CE.render_refinement ~toplevel env spec.CE.result
                            with
                            | None -> []
                            | Some (pred, exact) ->
                                List.filter_map results ~f:(fun r ->
                                    match CE.ocaml_of_avalue r with
                                    | None -> None
                                    | Some value ->
                                        let truth =
                                          match
                                            truth_formula senv rsort
                                              spec.CE.result r
                                          with
                                          | phi -> decide ~toplevel phi
                                          | exception CE.Stuck _ ->
                                              undecided "truth-stuck"
                                        in
                                        Some
                                          {
                                            where =
                                              sprintf "%s %s [%s]" file info
                                                (String.concat ~sep:" "
                                                   (List.map
                                                      (Map.Poly.data env)
                                                      ~f:(fun v ->
                                                        Option.value ~default:"?"
                                                          (CE.ocaml_of_avalue v))));
                                            pred;
                                            exact;
                                            value;
                                            truth;
                                          })))
              in
              if not (List.is_empty cases) then (
                let rc, err, natives = run_native (declarations program) cases in
                if List.for_all natives ~f:Option.is_none then (
                  incr nonative;
                  printf "NO-NATIVE %s rc=%d %s\n" file rc
                    (String.prefix (String.strip err) 300))
                else
                  List.iter2_exn cases natives ~f:(fun c n ->
                      incr ncases;
                      if c.exact then incr nexact;
                      (match c.truth with
                      | Some true -> incr tvalid
                      | Some false -> incr tinvalid
                      | None -> incr tnone);
                      match n with
                      | None -> incr raised
                      | Some ("raised", _) -> incr raised
                      | Some (_, true) -> incr overflow
                      | Some (b, false) -> (
                          let b = String.equal b "true" in
                          if b then incr ntrue else incr nfalse;
                          match (c.truth, b) with
                          | Some true, false ->
                              incr unsound;
                              fail "UNSOUND %s: value %s, predicate %s"
                                c.where c.value c.pred
                          | Some false, true when c.exact ->
                              incr inexact;
                              fail "INEXACT %s: value %s, predicate %s"
                                c.where c.value c.pred
                          | _ -> ())))));
  printf
    "DONE files=%d unread=%d asserts=%d skipped_asserts=%d no_native=%d \
     cases=%d exact=%d truth_valid=%d truth_invalid=%d truth_undecided=%d \
     native_true=%d native_false=%d raised=%d overflow=%d unsound=%d \
     inexact=%d\n"
    (List.length inputs) !unread !asserts !skipped_asserts !nonative !ncases
    !nexact !tvalid !tinvalid !tnone !ntrue !nfalse !raised !overflow !unsound
    !inexact;
  Hashtbl.iteri undecided_reasons ~f:(fun ~key ~data ->
      printf "UNDECIDED %s %d\n" key data);
  exit (if !unsound = 0 && !inexact = 0 then 0 else 1)
