(* Property tests of the CPS framework (lib/CPS), run from the repository root:
     ./_build/default/test/cps_framework.exe
   1. elaboration preserves evaluation: small closed OCaml programs with
      effects and handlers are elaborated and run by the source calculus's
      reference interpreter, and the printed effect tree must equal the one
      the program's OCaml meaning gives (written beside each program);
   2. the generic traversal with the identity scheme returns its input, up to
      the renaming of bound variables, on every program of (1) and on the
      oopsla24 corpus;
   3. scheme O24 through the framework gives the same recursion scheme as
      EffCaml's generator on every file of benchmarks/OCaml/temporal/oopsla24, up to
      the renaming of generated nonterminals and parameters, and the result is
      well sorted.
   Diagnostics, printed and not asserted: the effect-annotation contract
   violations per file, and whether the answer-type eta-expansion agrees
   with the generator's.  Exit status 1 on any failed assertion. *)

open Core

let failures = ref 0
let passes = ref 0

let check name ok detail =
  if ok then incr passes
  else (
    incr failures;
    printf "FAIL %s: %s\n%!" name detail)

let mbcsol = Common.Util.config_default RCaml.MBcsol.Config.of_yojson "{}"

module E = CPS.CpsElab.Make (struct
  let config =
    CPS.CpsElab.Config.
      {
        verbose = false;
        mbcsol;
        atp_operations = Off;
        guard_handled_rec_calls = true;
      }
end)

module Id = CPS.CpsScheme.Traverse (CPS.CpsScheme.Identity)

let prelude =
  {|
type 'a eff = Get : bool eff | Set : bool -> unit eff
[@@boxed]
type ('a, 'b) continuation = K
type 'a effect_handler = { effc : 'b. 'b eff -> (('b, 'a) continuation -> 'a) option }
type ('a, 'b) handler = {
  retc : 'a -> 'b;
  exnc : exn -> 'b;
  effc : 'c. 'c eff -> (('c, 'b) continuation -> 'b) option;
}
external perform : 'a eff -> 'a = "unknown"
external perform_atp : 'a eff -> 'a = "unknown"
external try_with : ('a -> 'b) -> 'a -> 'b effect_handler -> 'b = "unknown"
external match_with : ('a -> 'b) -> 'a -> ('b, 'c) handler -> 'c = "unknown"
external continue : ('a, 'b) continuation -> 'a -> 'b = "unknown"
|}

(* (name, program, expected effect tree).  An escaping operation prints as
   op[args](resumed with tt | with ff | with unit), "!" for an ill-typed
   resumption. *)
let programs =
  [
    ("apply a lambda", "let main = (fun x -> not x) true", "ff");
    ("top-level function", "let f x = x || false\nlet main = f true", "tt");
    ("let and sequence", "let main = let x = not true in (); x", "ff");
    ( "escaping get",
      "let main = if perform Get then false else true",
      "Get[](ff|tt|!)" );
    ( "escaping set then get",
      "let main = perform (Set true); perform Get",
      "Set[tt](Get[](tt|ff|unit)|Get[](tt|ff|unit)|Get[](tt|ff|unit))" );
    ("assert", "let main = assert (not false)", "unit");
    ("failing assert", "let main = assert false", "fail");
    ( "handled get, state-passing",
      {|let main =
  match_with (fun () -> not (perform Get)) ()
    { retc = (fun x _s -> x); exnc = raise;
      effc = (fun (type b) (e : b eff) -> match e with
        | Get -> Some (fun (k : (b, _) continuation) (s : bool) -> continue k (not s) s)
        | Set z -> Some (fun (k : (b, _) continuation) (_s : bool) -> continue k () z)) }
    true|},
      "tt" );
    ( "state handler",
      {|let main =
  match_with (fun () -> perform (Set false); let y = perform Get in not y) ()
    { retc = (fun x s -> (x, s)); exnc = raise;
      effc = (fun (type b) (e : b eff) -> match e with
        | Set z -> Some (fun (k : (b, _) continuation) (_s : bool) -> continue k () z)
        | Get -> Some (fun (k : (b, _) continuation) (s : bool) -> continue k s s)) }
    true|},
      "(tt,ff)" );
    ( "forwarding clause",
      {|let main =
  match_with (fun () -> perform Get) ()
    { retc = (fun x _s -> x); exnc = raise;
      effc = (fun (type b) (e : b eff) -> match e with
        | Get -> Some (fun (k : (b, _) continuation) (s : bool) -> let r = perform Get in continue k r s)
        | Set z -> Some (fun (k : (b, _) continuation) (_s : bool) -> continue k () z)) }
    false|},
      "Get[](tt|ff|unit)" );
    ( "multi-shot, state-passing",
      {|let main =
  match_with (fun () -> perform Get) ()
    { retc = (fun x _s -> x); exnc = raise;
      effc = (fun (type b) (e : b eff) -> match e with
        | Get -> Some (fun (k : (b, _) continuation) (s : bool) -> continue k true s && continue k false s)
        | Set z -> Some (fun (k : (b, _) continuation) (_s : bool) -> continue k () z)) }
    true|},
      "ff" );
  ]

let test_evaluation () =
  List.iter programs ~f:(fun (name, src, expected) ->
      match E.elaborate_string (prelude ^ src) with
      | Error msg -> check ("elaborate: " ^ name) false msg
      | Ok { program; _ } ->
          let got = CPS.CpsLang.run_program program in
          check ("evaluate: " ^ name)
            (String.equal got expected)
            (sprintf "expected %s, got %s" expected got);
          List.iter program.items ~f:(fun it ->
              check ("identity: " ^ name)
                (CPS.CpsLang.equal_alpha_comp it.body (Id.comp () it.body))
                (Ast.Ident.name_of_tvar it.name)))

let oopsla24 () =
  let dir = "benchmarks/OCaml/temporal/oopsla24" in
  Sys_unix.readdir dir |> Array.to_list
  |> List.filter ~f:(String.is_suffix ~suffix:".ml")
  |> List.sort ~compare:String.compare
  |> List.map ~f:(fun f -> dir ^ "/" ^ f)

let legacy_rsfd file =
  let cfg =
    match EffCaml.Config.of_yojson (`Assoc []) with
    | Ok c -> c
    | Error e -> failwith e
  in
  let module C = EffCaml.Cgen.Make (struct
    let config = cfg
  end) in
  match C.from_ml_file file with
  | Ok [ (_, HOMC.Problem.RSFD (_, rules, _)) ] -> Ok rules
  | Ok _ -> Error "not one RSFD problem"
  | Error e -> Error (Error.to_string_hum e)

let test_o24 () =
  List.iter (oopsla24 ()) ~f:(fun file ->
      let base = Filename.basename file in
      match (legacy_rsfd file, E.elaborate_file file) with
      | Error e, _ -> check ("legacy: " ^ base) false e
      | _, Error e -> check ("elaborate: " ^ base) false e
      | Ok legacy, Ok { program; checks; _ } -> (
          List.iter program.items ~f:(fun it ->
              check ("identity: " ^ base)
                (CPS.CpsLang.equal_alpha_comp it.body (Id.comp () it.body))
                (Ast.Ident.name_of_tvar it.name));
          let n =
            match checks with [ (_, n) ] -> n | _ -> List.length program.items
          in
          let viol = CPS.CpsAnnot.check program in
          printf "  %s: %d annotation-contract notes (%s)\n" base
            (List.length viol)
            (String.concat ~sep:"; "
               (List.map ~f:(fun s -> String.prefix s 2) viol
               |> List.dedup_and_sort ~compare:String.compare));
          match CPS.CpsHors.of_program program n with
          | Error e -> check ("O24: " ^ base) false e
          | Ok ours ->
              let a = CPS.CpsHors.canonical legacy
              and b = CPS.CpsHors.canonical ours in
              let diff =
                match List.zip a b with
                | Ok pairs -> (
                    match
                      List.findi pairs ~f:(fun _ (x, y) ->
                          not (String.equal x y))
                    with
                    | Some (i, (x, y)) ->
                        sprintf "rule %d:\n  legacy %s\n  ours   %s" i x y
                    | None -> "")
                | Unequal_lengths ->
                    sprintf "%d rules vs %d" (List.length a) (List.length b)
              in
              printf "  %s: legacy HORS sorts %s\n" base
                (match CPS.CpsHors.check_sorts legacy with
                | Ok _ -> "ok"
                | Error e -> "ill: " ^ e);
              check ("O24 = legacy: " ^ base) (List.equal String.equal a b) diff;
              (match CPS.CpsHors.check_sorts ours with
              | Ok _ -> check ("sorts: " ^ base) true ""
              | Error e -> check ("sorts: " ^ base) false e);
              printf "  %s: complete enum_values %s\n" base
                (match
                   CPS.CpsHors.of_program
                     ~options:
                       { CPS.CpsHors.legacy_options with complete_enum = true }
                     program n
                 with
                | Ok r ->
                    if List.equal String.equal (CPS.CpsHors.canonical r) b then
                      "same"
                    else "differs"
                | Error e -> "refused: " ^ e);
              let answer =
                CPS.CpsHors.of_program
                  ~options:
                    { CPS.CpsHors.legacy_options with eta_mode = Answer_type }
                  program n
              in
              printf "  %s: answer-type eta %s\n" base
                (match answer with
                | Ok r ->
                    if List.equal String.equal (CPS.CpsHors.canonical r) b then
                      "agrees"
                    else
                      sprintf "differs (%s)"
                        (match CPS.CpsHors.check_sorts r with
                        | Ok _ -> "well sorted"
                        | Error e -> "ill sorted: " ^ e)
                | Error e -> "refused: " ^ e)))

(* Rule identity of scheme O24 on hand-built terms, one per row of Fig. 7 of
   Sekiyama and Unno (OOPSLA 2024): the expected image is written out from
   the figure, with each dynamic abstraction shown as [\captured;params.body]
   (lifted later) and the contextual argument [h1 h2 | k]. *)
let test_o24_rules () =
  let open CPS.CpsLang in
  let open Ast.LogicOld in
  let tv s = Ast.Ident.Tvar s in
  let rec pr = function
    | TVar x | TNt x -> Ast.Ident.name_of_tvar x
    | TTerm t -> t
    | TApp (a, b) -> sprintf "(%s %s)" (pr a) (pr b)
    | TLam (_, cs, ps, b) ->
        sprintf "\\%s;%s.%s"
          (String.concat ~sep:"," (List.map cs ~f:Ast.Ident.name_of_tvar))
          (String.concat ~sep:"," (List.map ps ~f:Ast.Ident.name_of_tvar))
          (pr b)
  in
  let ty = Sort.mk_triple_from_sort T_bool.SBool in
  let c d = mk_comp ty d in
  let st =
    CPS.SchemeO24.
      {
        scope = [];
        ntenv = Map.Poly.empty;
        taken = (fun _ -> false);
        eff_ops = Some [ ("A", T_bool.SBool); ("B", T_bool.SBool) ];
        eta_mode = Legacy_guess;
      }
  in
  let ctx =
    CPS.SchemeO24.
      {
        hs = [ ("A", TVar (tv "hA")); ("B", TVar (tv "hB")) ];
        k = TVar (tv "k");
      }
  in
  let module T = CPS.CpsScheme.Traverse (CPS.SchemeO24) in
  let row name m expected =
    let got = pr (fst (T.comp st m ctx)) in
    (* fresh names differ run to run: compare with digits erased *)
    let norm = String.filter ~f:(Fn.non Char.is_digit) in
    check ("O24 rule: " ^ name)
      (String.equal (norm got) (norm expected))
      (sprintf "expected %s, got %s" expected got)
  in
  let x = tv "x" and f = tv "f" in
  row "return V = vk V" (c (Return (Const (Bool true)))) "(k tt)";
  row "V1 V2 = V1 V2 vh vk" (c (App (var f, var x))) "((((f x) hA) hB) k)";
  row "op(V) = vh_op V vk" (c (Op ("B", [ var x ], ATM))) "((hB x) k)";
  row "let x = M1 in M2 = M1[vh | lam x. M2[vh | vk]]"
    (c
       (Let
          ({ var = x; scoped = true }, c (Op ("A", [], ATM)), c (Return (var x)))))
    "(hA \\;x.(k x))";
  row "with H handle M = M[V1..Vn | lam x. M_r] vh vk"
    (c
       (Handle
          ( {
              ret = ({ var = x; scoped = true }, c (Return (var x)));
              clauses =
                List.map [ "A"; "B" ] ~f:(fun op ->
                    {
                      op;
                      params = [];
                      kont = { var = tv "kk"; scoped = true };
                      body = c (App (var (tv "kk"), Const (Bool false)));
                      kind = Clause_ATM;
                    });
            },
            c (Op ("A", [], ATM)) )))
    "((((\\;kk,h,h,k.((((kk ff) h) h) k) \\;x,h,h,k.(k x)) hA) hB) k)";
  row "fun x -> M = lam x, h, k. M[h | k]"
    (c (Return (Fun ({ var = x; scoped = true }, c (Return (var x))))))
    "(k \\;x,h,h,k.(k x))"

let test_rec_vars_exception_scope () =
  let saved = !(E.MBcgen.rec_vars) in
  E.MBcgen.rec_vars := Set.Poly.empty;
  Exn.protect
    ~f:(fun () ->
      let source =
        "let main = let rec f x = let module M = struct end in x in f 0"
      in
      check "recursive scope fixture is refused"
        (Result.is_error (E.elaborate_string source))
        "expected the unsupported local module to be refused";
      check "recursive scope restored after refusal"
        (Set.is_empty !(E.MBcgen.rec_vars))
        "rec_vars retained the failed recursive binding")
    ~finally:(fun () -> E.MBcgen.rec_vars := saved)

let mutual_handler clause =
  prelude
  ^ sprintf
      {|let rec f () =
  match_with (fun () -> g ()) ()
    { retc = (fun x -> x); exnc = raise;
      effc = (fun (type b) (e : b eff) -> match e with
        | Get -> Some (fun (k : (b, _) continuation) -> %s)
        | Set _ -> None) }
and g () = perform_atp Get
let main = f ()
|}
      clause

let recursive_bindings source =
  Compmisc.init_path ();
  let parsed = Parse.implementation (Lexing.from_string source) in
  let typed, _, _, _, _ =
    Typemod.type_structure (Compmisc.initial_env ()) parsed
  in
  List.find_map_exn typed.str_items ~f:(fun item ->
      match item.str_desc with
      | Tstr_value (Recursive, vbs) -> Some vbs
      | _ -> None)

let test_mutual_handled_calls () =
  let forwarding = mutual_handler "let r = perform_atp Get in continue k r" in
  check "forwarding mutual call passes the soundness guard"
    (Result.is_ok
       (RCaml.HandledRecGuard.check (recursive_bindings forwarding)))
    "the exact forwarding clause was rejected";
  let f = Ast.Ident.Tvar "f" and g = Ast.Ident.Tvar "g" in
  let group =
    E.MBcgen.recursive_group_vars Recursive
      [ Set.Poly.singleton f; Set.Poly.singleton g ]
  in
  check "mutual group retains every recursive sibling"
    (Set.mem group f && Set.mem group g && Set.length group = 2)
    "the recursive-name union lost a group member";
  check "non-forwarding mutual call is refused"
    (Result.is_error (E.elaborate_string (mutual_handler "continue k false")))
    "the O24 cast would skip the Get clause"

let () =
  test_rec_vars_exception_scope ();
  test_mutual_handled_calls ();
  test_o24_rules ();
  test_evaluation ();
  test_o24 ();
  printf "cps_framework: %d passed, %d failed\n" !passes !failures;
  if !failures > 0 then exit 1
