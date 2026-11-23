open Core
open Common.Ext
open Ast
open Ast.LogicOld

(* Minimise the real-valued [obj] subject to [constrs] with the external
   OptiMathSAT, over the variables the two mention, all of which must be real.
   [Some (None, None, model)] is a model of [constrs] assigning every one of
   those variables (OptiMathSAT is asked for an optimum, but with
   [-opt.abort_interval] its search may stop at a model that is not one, so
   the caller may rely on feasibility only); [None] is no model: OptiMathSAT
   answered [unsat] or [unknown].  Any other answer, a non-zero exit, or a
   model that cannot be read is an exception, never [None] or a model. *)
let minimize constrs obj =
  let senv =
    Set.union (Formula.term_sort_env_of (Formula.and_of constrs))
      (Term.term_sort_env_of obj)
  in
  (* output generated OMT *)
  let s =
    String.concat
      ("(set-logic OMT_QF_NRA)"
       :: Set.to_list
            (Set.Poly.map senv ~f:(fun (x, s) ->
                 assert (Term.is_real_sort s);
                 "(declare-const " ^ Ident.name_of_tvar x ^ " Real)\n"))
      @ List.filter_map constrs ~f:(fun phi ->
          let phi = Evaluator.simplify phi in
          if LogicOld.Formula.is_true phi then None
          else
            Option.return
            @@ sprintf "(assert %s)\n" (SMT.Smtlib2.str_of_formula phi))
      @ [ sprintf "(minimize %s)\n" (SMT.Smtlib2.str_of_term obj) ]
      @ [ "(check-sat)\n"; "(get-objectives)\n"; "(get-model)\n" ])
  in
  let res =
    (* The Linux binary when it is linked; the Windows one runs through WSL's
       interop.  The shared owner closes stdin (OptiMathSAT otherwise reads it
       after the file), gives every call a fresh query file, and kills and
       reaps the child when an outer timeout abandons the read. *)
    let bin =
      if Stdlib.Sys.file_exists "./optimathsat" then "./optimathsat"
      else "./optimathsat.exe"
    in
    let text, status =
      ExternalSmt.ExtProcess.run_with_status ~bin
        ~args:
          [
            "-optimization=true";
            "-model_generation=true";
            "-opt.strategy=ada";
            "-opt.abort_interval=2";
          ]
        ~prefix:"coar_optimathsat" s
    in
    let s0, lines =
      match String.split_lines text with [] -> (None, []) | x :: xs -> (Some x, xs)
    in
    match (status, s0) with
    | Error _err, _ -> None
    | Ok _, Some "sat" ->
        if List.is_empty lines then None
        else
          let responses =
            try SMT.Parser.program SMT.Lexer.token
                  (Lexing.from_string (String.concat ~sep:"\n" lines))
            with exn_ when not (Common.Timer.is_async exn_) -> failwith "invalid OMT response"
          in
          let open Ppx_sexp_conv_lib.Sexp in
          (match responses with
          | [ List objectives; List entries ]
            when (match objectives with
                  | Atom "objectives" :: _ | List _ :: _ -> true
                  | _ -> false) ->
              let entries = match entries with Atom "model" :: rest -> rest | _ -> entries in
              Some (Some entries)
          | _ -> failwith "invalid OMT response")
    | Ok _, Some "unsat" -> Some None
    (* the solver's own unknown is no optimum, like unsat: the caller reads
       [None] as the question left unsettled, never as a closest point *)
    | Ok _, Some "unknown" -> Some None
    | Ok _, Some s -> failwith s
    | Ok _, None -> None
  in
  match res with
  | None -> (*Or_error.error_string*) failwith "OMT solving failed"
  | Some (Some ss) ->
      let seen = Hash_set.create (module String) in
      let model =
        List.map ss ~f:(fun entry ->
            let open Ppx_sexp_conv_lib.Sexp in
            match entry with
            | List [ Atom "define-fun"; Atom name; List []; Atom "Real"; body ] ->
              if Hash_set.mem seen name then failwith "duplicate OMT model entry";
              Hash_set.add seen name;
              let t =
                try
                  Option.return
                  @@ Typeinf.typeinf_term
                       ~print:(fun _ -> ())
                       ~sort_opt:(Some LogicOld.T_real.SReal)
                       ~default:(Some LogicOld.T_real.SReal (*ToDo*))
                  @@ SMT.Smtlib2.of_term
                       ~print:(fun _ -> ())
                       ~inline:true
                       SMT.Problem.
                         {
                           decl_reading = SMT.Problem.Synthesize;
                           lifted_universals = Map.Poly.empty;
                           candidates = Map.Poly.empty;
                           uni_sort = Set.Poly.empty;
                           uni_senv = Map.Poly.empty;
                           exi_senv = Map.Poly.empty;
                           dep_map = Map.Poly.empty;
                           kind_map = Map.Poly.empty;
                           fenv = Map.Poly.empty;
                           dtenv = Map.Poly.empty;
                         }
                  @@ body
                with exn_ when not (Common.Timer.is_async exn_) -> failwith "invalid OMT model value"
              in
              ((Ident.Tvar name, T_real.SReal), t)
            | _ -> failwith "invalid OMT model entry")
      in
      (* Callers substitute this model before evaluating the objective and bounds.
         A structurally valid partial model leaves those expressions open. *)
      Set.iter senv ~f:(fun (x, _) ->
          if not (Hash_set.mem seen (Ident.name_of_tvar x)) then
            failwith "incomplete OMT model");
      Some (None, None, model)
  | Some None -> None
