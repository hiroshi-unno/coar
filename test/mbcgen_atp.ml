(* Properties of the annotated reading of answer-type-polymorphic (ATP)
   operations in RCaml's effect constraint generator ([MBcgen], driven
   through [Cgen.cgen_expr]):

   1. on a program with no [perform_atp], the effect and operation-signature
      constraints generated under [atp_operations = Annotated] are the ones
      generated under [Off], text for text (the fresh-variable counters are
      reset before each run, so equal paths give equal text);
   2. [atp_ops] returns exactly the constructors performed only by
      [perform_atp]; one also performed by [perform] is not ATP;
   3. under [Annotated], a [perform_atp] call of an ATP operation is generated
      with a pure control effect and an operation entry that is a function
      sort with no continuation, and a [perform] of an ATM operation is
      generated as under [Off];
   4. under [Annotated], an ATP operation handled by a clause that does not
      resume its continuation in tail position is refused, and a
      tail-resumptive clause for it is accepted; under [Off] neither is
      refused;
   5. the exact final [| _ -> None] case required by OCaml's open effect
      interface is ignored by the shared handler reader, while other wildcard
      cases are not mistaken for it.

   Run from the repository root (it reads the RCaml solver configuration).
   Prints one line per check and exits non-zero on a failure. *)
open Core
open Ast
open Ast.LogicOld
open Common.Ext

let base_config =
  match Yojson.Safe.from_file "config/solver/rcaml.json" with
  | `List [ _; json ] ->
      {
        (Result.ok_or_failwith (RCaml.Config.of_yojson json)) with
        verbose = false;
      }
  | _ -> failwith "expected an RCaml configuration"

module CgenOff = RCaml.Cgen.Make (struct
  let config = { base_config with atp_operations = RCaml.MBcgen.Config.Off }
end)

module CgenAnn = RCaml.Cgen.Make (struct
  let config =
    { base_config with atp_operations = RCaml.MBcgen.Config.Annotated }
end)

let cgen_config = base_config.cgen_config

let header =
  {|type 'a eff = Ask : int eff | Get : int eff | Tick : unit eff
[@@boxed]
type ('a, 'b) continuation = K
type ('a, 'b) handler = {
  retc : 'a -> 'b;
  exnc : exn -> 'b;
  effc : 'c. 'c eff -> (('c, 'b) continuation -> 'b) option;
}
external perform : 'a eff -> 'a = "unknown"
external perform_atp : 'a eff -> 'a = "unknown"
external match_with : ('a -> 'b) -> 'a -> ('b, 'c) handler -> 'c = "unknown"
external continue : ('a, 'b) continuation -> 'a -> 'b = "unknown"
|}

let typed_of_source src =
  Compmisc.init_path ();
  let lexbuf = Lexing.from_string (header ^ src) in
  let parsed = Parse.implementation lexbuf in
  let typed, _, _, _, _ =
    Typemod.type_structure (Compmisc.initial_env ()) parsed
  in
  typed

(* the envs after the declarations of [typed] (types and externals), and the
   expressions of its value bindings *)
let declarations_and_values (typed : Typedtree.structure) =
  ignore (Or_error.ok_exn (CgenOff.top_level ~config:cgen_config []));
  let envs =
    CgenOff.
      {
        mode = OCaml;
        constrs = Set.Poly.empty;
        exi_senv = Map.Poly.empty;
        kind_map = Map.Poly.empty;
        fenv = get_fenv ();
        lifted_universals = Map.Poly.empty;
        dtenv = get_dtenv ();
        renv = Rtype.Env.mk_empty ();
        eff_schemes = Map.Poly.empty;
      }
  in
  List.fold typed.str_items ~init:(envs, []) ~f:(fun (envs, exprs) item ->
      match item.str_desc with
      | Tstr_type _ | Tstr_primitive _ ->
          (fst (CgenOff.of_struct_item ~config:cgen_config envs item), exprs)
      | Tstr_value (_, vbs) ->
          (envs, exprs @ List.map vbs ~f:(fun vb -> vb.Typedtree.vb_expr))
      | _ -> (envs, exprs))

let reset_counters () =
  Atomic.set Ident.svar_count 0;
  Atomic.set Ident.evar_count 0;
  Atomic.set Ident.rvar_count 0

let str_of_constrs (econstrs, oconstrs) =
  String.concat ~sep:"\n"
  @@ List.map (Set.to_list econstrs) ~f:(fun (effs, eff) ->
      String.concat_map_list ~sep:" " effs ~f:Term.str_of_cont
      ^ " <: " ^ Term.str_of_cont eff)
  @ List.map (Set.to_list oconstrs) ~f:(fun (o1, o2) ->
      Term.str_of_opsig o1 ^ " <: " ^ Term.str_of_opsig o2)

(* the constraints of [expr] under the generator [cgen], with the per-file
   ATP decision taken from [typed] *)
let constraints_of ~annotated typed dtenv fenv expr =
  reset_counters ();
  let c0 sort =
    Sort.
      {
        op_sig = Sort.mk_fresh_empty_open_opsig ();
        val_type = sort;
        cont_eff = Sort.mk_fresh_evar ();
      }
  in
  if annotated then (
    CgenAnn.MBcgen.set_atp_operations typed;
    let sort = CgenAnn.MBcgen.sort_of_expr ~lift:true dtenv expr in
    let e, o, _ =
      CgenAnn.cgen_expr ~config:cgen_config CgenAnn.OCaml fenv dtenv
        Map.Poly.empty expr (c0 sort)
    in
    (e, o))
  else (
    CgenOff.MBcgen.set_atp_operations typed;
    let sort = CgenOff.MBcgen.sort_of_expr ~lift:true dtenv expr in
    let e, o, _ =
      CgenOff.cgen_expr ~config:cgen_config CgenOff.OCaml fenv dtenv
        Map.Poly.empty expr (c0 sort)
    in
    (e, o))

let failures = ref 0

let check name ok =
  printf "%s %s\n%!" (if ok then "PASS" else "FAIL") name;
  if not ok then incr failures

(* sources with no [perform_atp]: handlers that resume, abort, forward and
   pass state, an operation performed under a recursion, and a pure value *)
let no_atp_sources =
  [
    ( "resuming handler",
      {|let main () =
  match_with (fun () -> perform Ask + 1) ()
    { retc = (fun x -> x); exnc = raise;
      effc = (fun (type b) (e : b eff) -> match e with
        | Ask -> Some (fun (k : (b, _) continuation) -> continue k 41)
        | Get -> Some (fun (k : (b, _) continuation) -> continue k 0)
        | Tick -> Some (fun (k : (b, _) continuation) -> continue k ())) }
|}
    );
    ( "aborting handler",
      {|let main () =
  match_with (fun () -> perform Ask + 1) ()
    { retc = (fun x -> x); exnc = raise;
      effc = (fun (type b) (e : b eff) -> match e with
        | Ask -> Some (fun (k : (b, _) continuation) -> 0)
        | Get -> Some (fun (k : (b, _) continuation) -> 1)
        | Tick -> Some (fun (k : (b, _) continuation) -> 2)) }
|}
    );
    ( "tail-resumptive form with perform",
      {|let main () =
  match_with (fun () ->
      match_with (fun () -> perform Ask) ()
        { retc = (fun x -> x); exnc = raise;
          effc = (fun (type b) (e : b eff) -> match e with
            | Ask -> Some (fun (k : (b, _) continuation) -> let r = perform Get in continue k r)
            | Get -> Some (fun (k : (b, _) continuation) -> continue k 0)
            | Tick -> Some (fun (k : (b, _) continuation) -> continue k ())) }) ()
    { retc = (fun x -> x); exnc = raise;
      effc = (fun (type b) (e : b eff) -> match e with
        | Ask -> Some (fun (k : (b, _) continuation) -> continue k 1)
        | Get -> Some (fun (k : (b, _) continuation) -> continue k 2)
        | Tick -> Some (fun (k : (b, _) continuation) -> continue k ())) }
|}
    );
    ( "state passing",
      {|let main () =
  match_with (fun () -> let x = perform Get in x + perform Get) ()
    { retc = (fun x _s -> x); exnc = raise;
      effc = (fun (type b) (e : b eff) -> match e with
        | Ask -> Some (fun (k : (b, _) continuation) (s : int) -> continue k s s)
        | Get -> Some (fun (k : (b, _) continuation) (s : int) -> continue k s (s + 1))
        | Tick -> Some (fun (k : (b, _) continuation) (s : int) -> continue k () s)) } 0
|}
    );
    ( "recursion under a handler",
      {|let main () =
  let rec loop n = if n > 0 then (perform Tick; loop (n - 1)) else n in
  match_with (fun () -> loop 3) ()
    { retc = (fun x -> x); exnc = raise;
      effc = (fun (type b) (e : b eff) -> match e with
        | Ask -> Some (fun (k : (b, _) continuation) -> continue k 0)
        | Get -> Some (fun (k : (b, _) continuation) -> continue k 0)
        | Tick -> Some (fun (k : (b, _) continuation) -> continue k ())) }
|}
    );
    ("pure value", {|let main x = if x > 0 then x else 0 - x
|});
  ]

let () =
  (* 1: no perform_atp, identical constraints *)
  List.iter no_atp_sources ~f:(fun (name, src) ->
      let typed = typed_of_source src in
      let envs, exprs = declarations_and_values typed in
      check
        ("no ATP operation in " ^ name)
        (Set.is_empty (CgenAnn.MBcgen.atp_ops typed));
      List.iter exprs ~f:(fun expr ->
          let off =
            str_of_constrs
              (constraints_of ~annotated:false typed envs.dtenv envs.fenv expr)
          in
          let ann =
            str_of_constrs
              (constraints_of ~annotated:true typed envs.dtenv envs.fenv expr)
          in
          check
            ("identical constraints under Off and Annotated: " ^ name)
            (String.equal off ann && not (String.is_empty off))));
  (* 2: the annotated census *)
  let typed =
    typed_of_source
      {|let f () = perform_atp Ask + perform_atp Get
let g () = perform Get
let h () = perform_atp Tick
|}
  in
  check "atp_ops is the constructors performed only by perform_atp"
    (Set.equal
       (CgenAnn.MBcgen.atp_ops typed)
       (Set.Poly.of_list [ "Ask"; "Tick" ]));
  (* 3: an ATP call is pure and its entry has no continuation *)
  let typed =
    typed_of_source {|let main () = perform_atp Ask + perform Get
|}
  in
  let envs, exprs = declarations_and_values typed in
  let expr = List.hd_exn exprs in
  let entries_of oconstrs name =
    Set.to_list oconstrs
    |> List.concat_map ~f:(fun (o1, o2) -> [ o1; o2 ])
    |> List.filter_map ~f:(function
      | Sort.OpSig (map, _) -> List.Assoc.find map ~equal:String.equal name
      | _ -> None)
  in
  let count econstrs ~f =
    Set.count econstrs ~f:(fun (effs, _) ->
        match effs with [ eff ] -> f eff | _ -> false)
  in
  let e_ann, o_ann =
    constraints_of ~annotated:true typed envs.dtenv envs.fenv expr
  in
  let e_off, o_off =
    constraints_of ~annotated:false typed envs.dtenv envs.fenv expr
  in
  (* the perform of an operation with no argument contributes the one-element
     composition [[op_cont] <: c0.cont_eff]; only Ask's differs *)
  check "Annotated: the perform_atp call has a pure control effect"
    (count e_ann ~f:Sort.is_pure = count e_off ~f:Sort.is_pure + 1);
  check "Off: the perform_atp call answer-type modifies"
    (count e_off ~f:Sort.is_eff = count e_ann ~f:Sort.is_eff + 1);
  check "Annotated: the ATP entry is the result sort, with no continuation"
    (List.for_all (entries_of o_ann "Ask") ~f:(Stdlib.( = ) T_int.SInt)
    && not (List.is_empty (entries_of o_ann "Ask")));
  check "Off: the perform_atp entry takes a continuation"
    (List.for_all (entries_of o_off "Ask") ~f:Sort.is_arrow
    && not (List.is_empty (entries_of o_off "Ask")));
  check "Annotated: the ATM entry is generated as under Off"
    (List.for_all (entries_of o_ann "Get") ~f:Sort.is_arrow
    && List.length (entries_of o_ann "Get")
       = List.length (entries_of o_off "Get"));
  (* 4: clauses for an ATP operation *)
  let refused ~annotated src =
    let typed = typed_of_source src in
    let envs, exprs = declarations_and_values typed in
    try
      List.iter exprs ~f:(fun expr ->
          ignore
            (constraints_of ~annotated typed envs.dtenv envs.fenv expr : _ * _));
      false
    with Common.Refusal.Refused _ -> true
  in
  let handler clause =
    sprintf
      {|let main () =
  match_with (fun () -> perform_atp Ask + 1) ()
    { retc = (fun x -> x); exnc = raise;
      effc = (fun (type b) (e : b eff) -> match e with
        | Ask -> Some (fun (k : (b, _) continuation) -> %s)
        | Get -> Some (fun (k : (b, _) continuation) -> continue k 0)
        | Tick -> Some (fun (k : (b, _) continuation) -> continue k ())) }
|}
      clause
  in
  List.iter
    [
      ("discarding", "0", true);
      ("resuming under an addition", "1 + continue k 41", true);
      ("resuming twice", "let _ = continue k 1 in continue k 2", true);
      ( "resuming with a value that mentions k",
        "continue k (if continue k 0 > 0 then 1 else 2)",
        true );
      ("tail-resumptive", "continue k 41", false);
      ("tail-resumptive after a let", "let r = 40 + 1 in continue k r", false);
      ( "tail-resumptive after nested lets",
        "let r = 40 in let s = r + 1 in continue k s",
        false );
    ]
    ~f:(fun (name, clause, expect_refused) ->
      check
        (sprintf "Annotated: a %s clause for an ATP operation is %s" name
           (if expect_refused then "refused" else "accepted"))
        (Bool.equal (refused ~annotated:true (handler clause)) expect_refused);
      check
        (sprintf "Off: a %s clause is not refused" name)
        (not (refused ~annotated:false (handler clause))));
  (* 5: the declared-interface spelling of an exhaustive handler.  This goes
     through [RCaml.MBcgen], the generator instantiated by both RCaml and
     EffCaml; the switch changes ATP classification, not catch-all reading. *)
  let handler_with_tail tail =
    sprintf
      {|let main () =
  match_with (fun () -> perform Ask + 1) ()
    { retc = (fun x -> x); exnc = raise;
      effc = (fun (type b) (e : b eff) -> match e with
        | Ask -> Some (fun (k : (b, _) continuation) -> continue k 41)
        | Get -> Some (fun (k : (b, _) continuation) -> continue k 0)
        | Tick -> Some (fun (k : (b, _) continuation) -> continue k ())
        %s) }
|}
      tail
  in
  let accepted ~annotated src =
    try not (refused ~annotated src) with _ -> false
  in
  List.iter [ false; true ] ~f:(fun annotated ->
      let mode = if annotated then "Annotated" else "Off" in
      check (mode ^ ": final wildcard None is ignored")
        (accepted ~annotated (handler_with_tail "| _ -> None"));
      check (mode ^ ": wildcard Some is not ignored")
        (not
           (accepted ~annotated
              (handler_with_tail
                 "| _ -> Some (fun (_ : (b, _) continuation) -> 0)")));
      check (mode ^ ": a non-final wildcard None is not ignored")
        (let src =
           {|let main () =
  match_with (fun () -> perform Ask) ()
    { retc = (fun x -> x); exnc = raise;
      effc = (fun (type b) (e : b eff) -> match e with
        | _ -> None
        | Ask -> Some (fun (k : (b, _) continuation) -> continue k 41)) }
|}
         in
         not (accepted ~annotated src));
      check (mode ^ ": a sole wildcard None is not ignored")
        (let src =
           {|let main () =
  match_with (fun () -> perform Ask) ()
    { retc = (fun x -> x); exnc = raise;
      effc = (fun (type b) (_e : b eff) -> match _e with | _ -> None) }
|}
         in
         not (accepted ~annotated src)));
  printf "%d failed\n" !failures;
  if !failures > 0 then exit 1
