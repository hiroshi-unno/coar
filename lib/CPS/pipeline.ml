(* The framework's entry point for a frontend: an OCaml file to the
   model-checking problems of its [check_toplevel] attributes, through
   elaboration ([CpsElab]), a scheme and the HORS back end ([CpsHors]).

   [Selective_atp] is the selective transformation of Sekiyama, Dal Lago and
   Unno (OOPSLA 2025, scheme [SchemeO25], back end [CpsEpcf]), over an
   elaboration that reads each operation's kind (ATP or ATM) from its
   performs, so a call and a clause of one operation have one kind.  [O24] is
   the scheme of Sekiyama and Unno (OOPSLA 2024) as today's generator applies
   it, over the generator's own reading of kinds.

   Contract: [Ok problems] lists one [HOMC.Problem.RSFD] per [check_toplevel]
   attribute, in source order, each over the items before its attribute; an
   input the framework does not translate is an [Error] naming why.

   [buchi_of_ml_file] is the order-1 route ([CpsBuchi]): one muCLP problem
   per [check_ltl] attribute (an LTL formula over the program's operations
   and events), over the whole program, valid exactly when every run of
   [main] satisfies the formula; [has_check_ltl] says whether a file has such
   an attribute, which is what selects the route. *)

open Core

type scheme = O24 | Selective_atp

let from_ml_file ~verbose ~mbcsol ?(options = CpsHors.legacy_options)
    ?coerce_branches ?answer_coercion ?narrow_rec_sig scheme filename =
  let atp_operations =
    match scheme with
    | O24 -> RCaml.MBcgen.Config.Off
    | Selective_atp -> RCaml.MBcgen.Config.Annotated
  in
  let module E = CpsElab.Make (struct
    let config =
      CpsElab.Config.
        {
          verbose;
          mbcsol;
          atp_operations;
          guard_handled_rec_calls =
            (match scheme with O24 -> true | Selective_atp -> false);
        }
  end) in
  let print =
    if verbose then fun s -> prerr_endline (Lazy.force s) else fun _ -> ()
  in
  match E.elaborate_file filename with
  | Error msg -> Or_error.error_string msg
  | Ok { program; checks; _ } ->
      List.map checks ~f:(fun (ta, n) ->
          let rules =
            match scheme with
            | O24 -> CpsHors.of_program ~options program n
            | Selective_atp ->
                CpsEpcf.of_program ~print ?coerce_branches ?answer_coercion
                  ?narrow_rec_sig program n
          in
          match rules with
          | Ok rules ->
              print
                (lazy
                  ("[cps] recursion scheme:\n"
                  ^ String.concat ~sep:"\n" (CpsHors.canonical rules)));
              Ok
                ( Format.asprintf "type_of(_) <: %s"
                    (Automata.TreeAutomaton.init_state_of ta),
                  HOMC.Problem.RSFD ([], rules, ta) )
          | Error msg -> Or_error.error_string msg)
      |> Or_error.combine_errors

(* whether the file carries a [check_ltl] attribute, read from its parse
   tree alone (no typing) *)
let has_check_ltl filename =
  try
    In_channel.with_file filename ~f:(fun ic ->
        let lexbuf = Lexing.from_channel ic in
        Lexing.set_filename lexbuf filename;
        List.exists (Parse.implementation lexbuf) ~f:(fun item ->
            match item.Parsetree.pstr_desc with
            | Parsetree.Pstr_attribute a ->
                String.equal a.attr_name.txt "check_ltl"
            | _ -> false))
  with exn_ when not (Common.Timer.is_async exn_) -> false

let buchi_of_ml_file ~verbose ~mbcsol filename =
  let module E = CpsElab.Make (struct
    let config =
      CpsElab.Config.
        {
          verbose;
          mbcsol;
          atp_operations = RCaml.MBcgen.Config.Off;
          guard_handled_rec_calls = false;
        }
  end) in
  let print =
    if verbose then fun s -> prerr_endline (Lazy.force s) else fun _ -> ()
  in
  match E.elaborate_file filename with
  | Error msg -> Or_error.error_string msg
  | Ok { program; ltl_checks; _ } -> (
      try
        Ok
          (List.map ltl_checks ~f:(fun (ltl, _) ->
               (ltl, CpsBuchi.problem ~print program ~ltl)))
      with Common.Refusal.Refused msg -> Or_error.error_string msg)
