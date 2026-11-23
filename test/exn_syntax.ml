(* Does RCaml's rewrite of OCaml's exceptions ([RCaml.ExnSyntax.desugar])
   keep its contract?

   Over every [.ml] file under the given directory (default
   [benchmarks/OCaml]), after the native-effect rewrite the front end runs
   first:
   - a file that uses none of OCaml's exception constructs comes back
     physically unchanged;
   - a rewritten file has no [exception] item, [try] or exception pattern
     left, every [exnc] of a handler has exactly one clause per constructor
     of the declared [exn], and the result type-checks in OCaml whenever the
     input did (typing preservation, checked per file: evidence, not a
     proof);
   - a refusal is a [Common.Refusal.Refused], never another exception, and
     only on a file that uses an exception construct.
   Then a few small programs whose rewrite must have a given shape: a
   constructor no case of a [try] can match is raised again by its clause;
   a guarded case ends in an explicit re-raise; [raise] of a variable is
   expanded over the signature; [failwith] raises [Failure]; an existing
   handler's [exnc = raise] becomes explicit clauses; [/], [mod] and
   [Random.int] (below 1 and above 2^30 - 1), a failed [assert] and a match
   that falls through raise where a handler can catch their exception and
   keep their reading elsewhere; the refusals fire.

   Prints one FAIL line per violation and ends with "DONE files=N fails=K". *)

open Parsetree

let fails = ref 0

let fail fmt =
  Printf.ksprintf
    (fun s ->
      incr fails;
      print_endline ("FAIL " ^ s))
    fmt

let rec walk dir acc =
  Array.fold_left
    (fun acc f ->
      let p = Filename.concat dir f in
      if Sys.is_directory p then walk p acc
      else if Filename.check_suffix p ".ml" then p :: acc
      else acc)
    acc (Sys.readdir dir)

let parse_file f =
  In_channel.with_open_bin f (fun ic ->
      let lb = Lexing.from_channel ic in
      Lexing.set_filename lb f;
      Parse.implementation lb)

let typed str =
  try
    ignore (Typemod.type_structure (Compmisc.initial_env ()) str);
    true
  with _ -> false

(* the values a structure defines at its top level *)
let defined str =
  List.concat_map
    (fun si ->
      match si.pstr_desc with
      | Pstr_primitive vd -> [ vd.pval_name.txt ]
      | Pstr_value (_, vbs) ->
          List.filter_map
            (fun vb ->
              match vb.pvb_pat.ppat_desc with
              | Ppat_var { txt; _ } -> Some txt
              | _ -> None)
            vbs
      | _ -> [])
    str

(* constructs the rewrite must leave none of ([failwith] and the like only
   where the program does not define them itself) *)
let leftover str =
  let own = defined str in
  let found = ref None in
  let open Ast_iterator in
  let it =
    {
      default_iterator with
      structure_item =
        (fun it si ->
          (match si.pstr_desc with
          | Pstr_exception _ -> found := Some "an exception item"
          | _ -> ());
          default_iterator.structure_item it si);
      expr =
        (fun it e ->
          (match e.pexp_desc with
          | Pexp_try _ -> found := Some "a try"
          | Pexp_ident { txt = Longident.Lident (("failwith" | "invalid_arg" | "raise_notrace") as x); _ }
            when not (List.mem x own) ->
              found := Some x
          | _ -> ());
          default_iterator.expr it e);
      pat =
        (fun it p ->
          (match p.ppat_desc with
          | Ppat_exception _ -> found := Some "an exception pattern"
          | _ -> ());
          default_iterator.pat it p);
    }
  in
  it.structure it str;
  !found

(* the constructors of the declared [exn] *)
let exn_ctors str =
  List.concat_map
    (fun si ->
      match si.pstr_desc with
      | Pstr_type (_, decls) ->
          List.concat_map
            (fun d ->
              match (d.ptype_name.txt, d.ptype_kind) with
              | "exn", Ptype_variant cds -> List.map (fun cd -> cd.pcd_name.txt) cds
              | _ -> [])
            decls
      | _ -> [])
    str

(* the [exnc] functions of every handler record: their cases *)
let exnc_functions str =
  let r = ref [] in
  let open Ast_iterator in
  let it =
    {
      default_iterator with
      expr =
        (fun it e ->
          (match e.pexp_desc with
          | Pexp_record (fields, _) ->
              List.iter
                (fun ({ Location.txt; _ }, v) ->
                  match (txt, v.pexp_desc) with
                  | Longident.Lident "exnc", Pexp_function ([], None, Pfunction_cases (cases, _, _))
                    ->
                      r := cases :: !r
                  | _ -> ())
                fields
          | _ -> ());
          default_iterator.expr it e);
    }
  in
  it.structure it str;
  List.rev !r

let case_ctor c =
  match c.pc_lhs.ppat_desc with
  | Ppat_construct ({ txt = Longident.Lident n; _ }, _) -> Some n
  | _ -> None

let check_exnc ~what str =
  let ctors = List.sort compare (exn_ctors str) in
  if ctors = [] then fail "%s: no declared exn after the rewrite" what;
  List.iter
    (fun cases ->
      let names = List.sort compare (List.filter_map case_ctor cases) in
      if names <> ctors || List.length cases <> List.length ctors then
        fail "%s: an exnc has clauses for [%s], the signature is [%s]" what
          (String.concat "; " names) (String.concat "; " ctors))
    (exnc_functions str)

let desugar str =
  RCaml.ExnSyntax.desugar
    ~native_effects:(RCaml.EffectSyntax.uses_native str)
    (RCaml.EffectSyntax.desugar str)

(* --- the corpus --------------------------------------------------------- *)

let corpus root =
  let files = List.sort compare (walk root []) in
  let n = ref 0 and unparsable = ref 0 and effect_refused = ref 0 in
  let identical = ref 0 and rewritten = ref 0 and refused = ref 0 in
  let typed_both = ref 0 and input_untyped = ref 0 in
  List.iter
    (fun f ->
      incr n;
      match parse_file f with
      | exception _ -> incr unparsable
      | str -> (
          match RCaml.EffectSyntax.desugar str with
          | exception _ -> incr effect_refused
          | str1 -> (
              let uses = RCaml.ExnSyntax.uses_native_exn str1 in
              match
                RCaml.ExnSyntax.desugar
                  ~native_effects:(RCaml.EffectSyntax.uses_native str)
                  str1
              with
              | exception Common.Refusal.Refused msg ->
                  incr refused;
                  if not uses then fail "%s: refused without an exception construct: %s" f msg
                  else Printf.printf "refused %s: %s\n" f msg
              | exception e -> fail "%s: the rewrite raised %s" f (Printexc.to_string e)
              | out ->
                  if not uses then (
                    if out != str1 then fail "%s: changed, but uses no exception construct" f
                    else incr identical)
                  else (
                    incr rewritten;
                    Printf.printf "rewritten %s\n" f;
                    (match leftover out with
                    | Some what -> fail "%s: %s is left after the rewrite" f what
                    | None -> ());
                    check_exnc ~what:f out;
                    if typed str1 then (
                      if typed out then incr typed_both
                      else fail "%s: the input type-checks in OCaml, the rewrite does not" f)
                    else incr input_untyped))))
    files;
  Printf.printf
    "corpus %s: files=%d unparsable=%d effect_refused=%d identical=%d rewritten=%d \
     (typed_both=%d input_untyped=%d) refused=%d\n"
    root !n !unparsable !effect_refused !identical !rewritten !typed_both !input_untyped
    !refused;
  !n

(* --- small programs ------------------------------------------------------- *)

let parse s = Parse.implementation (Lexing.from_string s)

let is_raise_of name e =
  match e.pexp_desc with
  | Pexp_apply
      ( { pexp_desc = Pexp_ident { txt = Longident.Lident "raise"; _ }; _ },
        [ (Nolabel, { pexp_desc = Pexp_construct ({ txt = Longident.Lident c; _ }, Some _); _ }) ]
      ) ->
      c = name
  | _ -> false

let rewrite_ok ~what src =
  match desugar (parse src) with
  | exception e ->
      fail "%s: the rewrite raised %s" what (Printexc.to_string e);
      None
  | out ->
      (match leftover out with
      | Some l -> fail "%s: %s is left" what l
      | None -> ());
      check_exnc ~what out;
      if not (typed out) then
        fail "%s: the rewrite does not type-check in OCaml:\n%s" what
          (Pprintast.string_of_structure out);
      Some out

let clause_of out name =
  List.concat_map
    (fun cases -> List.filter (fun c -> case_ctor c = Some name) cases)
    (exnc_functions out)

let small () =
  (* a constructor no case can match is raised again *)
  (match
     rewrite_ok ~what:"unmatched constructor"
       "exception A\nexception B\nlet g f x = try f x with A -> 1"
   with
  | Some out -> (
      match clause_of out "B" with
      | [ c ] when is_raise_of "B" c.pc_rhs -> ()
      | _ -> fail "unmatched constructor: the clause for B does not raise B again")
  | None -> ());
  (* a guarded case ends in an explicit re-raise *)
  (match
     rewrite_ok ~what:"guarded case"
       "exception A of int\nlet g f x = try f x with A n when n > 0 -> n"
   with
  | Some out -> (
      match clause_of out "A" with
      | [ { pc_rhs = { pexp_desc = Pexp_match (_, cases); _ }; _ } ] -> (
          match List.rev cases with
          | { pc_lhs = { ppat_desc = Ppat_any; _ }; pc_rhs; _ } :: _ when is_raise_of "A" pc_rhs -> ()
          | _ -> fail "guarded case: the clause for A does not end in a re-raise of A")
      | _ -> fail "guarded case: the clause for A is not a match")
  | None -> ());
  (* raise of a variable is expanded over the signature *)
  (match
     rewrite_ok ~what:"raise of a variable"
       "exception A\nexception B of int\nlet h (e : exn) = raise e"
   with
  | Some out ->
      let n = ref 0 in
      let open Ast_iterator in
      let it =
        {
          default_iterator with
          expr =
            (fun it e ->
              (match e.pexp_desc with
              | Pexp_match (_, cases) when List.for_all (fun c -> is_raise_of (Option.value ~default:"" (case_ctor c)) c.pc_rhs) cases ->
                  n := List.length cases
              | _ -> ());
              default_iterator.expr it e);
        }
      in
      it.structure it out;
      if !n <> 2 then fail "raise of a variable: no match raising each of A, B again"
  | None -> ());
  (* failwith raises Failure *)
  (match rewrite_ok ~what:"failwith" "let k x = if x < 0 then failwith \"neg\" else x" with
  | Some out ->
      if exn_ctors out <> [ "Failure" ] then fail "failwith: the signature is not [Failure]"
  | None -> ());
  (* an existing handler's exnc = raise *)
  (match
     rewrite_ok ~what:"exnc = raise"
       "type 'a eff = Get : unit -> int eff\n\
        type ('a, 'b) continuation = K\n\
        type ('a,'b) handler = { retc: 'a -> 'b; exnc: exn -> 'b; effc: 'c.'c eff -> (('c,'b) continuation -> 'b) option }\n\
        external perform : 'a eff -> 'a = \"unknown\"\n\
        external match_with : ('a -> 'b) -> 'a -> ('b, 'c) handler -> 'c = \"unknown\"\n\
        external continue : ('a, 'b) continuation -> 'a -> 'b = \"unknown\"\n\
        exception E\n\
        let f () = if perform (Get ()) > 0 then raise E else 0\n\
        let g () = match_with f () { retc = (fun x -> x); exnc = raise; effc = fun (type a) (e : a eff) -> match e with Get u -> Some (fun (k : (a, _) continuation) -> continue k 1) }"
   with
  | Some out -> (
      match exnc_functions out with
      | [ [ c ] ] when is_raise_of "E" c.pc_rhs -> ()
      | _ -> fail "exnc = raise: not rewritten into one clause raising E again")
  | None -> ());
  (* library raises, read as OCaml raises them where a handler can catch them *)
  let raises name out =
    let n = ref 0 in
    let open Ast_iterator in
    let it =
      {
        default_iterator with
        expr =
          (fun it e ->
            if is_raise_of name e then incr n;
            default_iterator.expr it e);
      }
    in
    it.structure it out;
    !n
  in
  (match
     rewrite_ok ~what:"division under a Division_by_zero handler"
       "let f x y = try x / y + x mod y with Division_by_zero -> 0"
   with
  | Some out ->
      if raises "Division_by_zero" out <> 2 then
        fail "division under a Division_by_zero handler: / and mod do not both raise Division_by_zero"
  | None -> ());
  (match
     rewrite_ok ~what:"division under a handler that cannot catch it"
       "exception E\nlet f x y = try x / y with E -> 0"
   with
  | Some out ->
      if raises "Division_by_zero" out <> 0 then
        fail "division under a handler that cannot catch it: rewritten to raise"
  | None -> ());
  (match rewrite_ok ~what:"Random.int under a catch-all" "let f n = try Random.int n with _ -> 0" with
  | Some out ->
      if raises "Invalid_argument" out <> 1 then
        fail "Random.int under a catch-all: no raise of Invalid_argument"
  | None -> ());
  (* a failed assert and a match that falls through raise where a handler
     can catch their exception, and stay failures elsewhere *)
  let asserts out =
    let n = ref 0 in
    let open Ast_iterator in
    let it =
      {
        default_iterator with
        expr =
          (fun it e ->
            (match e.pexp_desc with Pexp_assert _ -> incr n | _ -> ());
            default_iterator.expr it e);
      }
    in
    it.structure it out;
    !n
  in
  (match
     rewrite_ok ~what:"assert under an Assert_failure handler"
       "let c x = assert (x >= 0); x\nlet f x = try c x with Assert_failure _ -> 0\nlet g () = assert false\n\
        let h () = try g () with _ -> 1\nlet k x = assert (x > 0)"
   with
  | Some out ->
      (* [c]'s and [g]'s asserts raise; [k] is never mentioned, so it runs
         with no handler around it and its assert stays; the two other
         asserts left are the generated handlers' clauses for the operation
         nothing performs *)
      if raises "Assert_failure" out <> 2 || asserts out <> 3 then
        fail "assert under an Assert_failure handler: not exactly the asserts of c and g raise Assert_failure"
  | None -> ());
  (match
     rewrite_ok ~what:"assert under a handler that cannot catch it"
       "exception E\nlet f x = try (assert (x > 0); x) with E -> 0"
   with
  | Some out ->
      if raises "Assert_failure" out <> 0 || asserts out <> 2 then
        fail "assert under a handler that cannot catch it: rewritten to raise"
  | None -> ());
  (match
     rewrite_ok ~what:"match under a Match_failure handler"
       "let g o = match o with Some v -> v\nlet h = function 0 -> 1 | _ -> 2\nlet f o = try g o with Match_failure _ -> 0"
   with
  | Some out ->
      if raises "Match_failure" out <> 1 then
        fail "match under a Match_failure handler: not exactly the open match raises Match_failure"
  | None -> ());
  (match
     rewrite_ok ~what:"Random.int bound above the limit"
       "let f n = try Random.int n with Invalid_argument _ -> 0"
   with
  | Some out ->
      let limit = ref false in
      let open Ast_iterator in
      let it =
        {
          default_iterator with
          expr =
            (fun it e ->
              (match e.pexp_desc with
              | Pexp_constant { pconst_desc = Pconst_integer ("1073741823", None); _ } -> limit := true
              | _ -> ());
              default_iterator.expr it e);
        }
      in
      it.structure it out;
      if not !limit then fail "Random.int bound above the limit: the bound 2^30 - 1 is not checked"
  | None -> ());
  (* refusals *)
  let refused ~what src =
    match desugar (parse src) with
    | exception Common.Refusal.Refused _ -> ()
    | exception e -> fail "%s: raised %s, not a refusal" what (Printexc.to_string e)
    | _ -> fail "%s: not refused" what
  in
  refused ~what:"let exception" "let f x = let exception E in try if x then raise E else 0 with E -> 1";
  refused ~what:"Stack_overflow handler" "let f g x = try g x with Stack_overflow -> 0";
  refused ~what:"refutable let under a Match_failure handler"
    "let f o = try (let (Some v) = o in v) with Match_failure _ -> 0";
  refused ~what:"record payload" "exception E of { x : int }\nlet f () = raise (E { x = 1 })";
  refused ~what:"native effects beside exceptions"
    "type _ Effect.t += Get : int Effect.t\nexception E\nlet f () = if Effect.perform Get > 0 then raise E else 0"

let () =
  Warnings.parse_options false "-a" |> ignore;
  Compmisc.init_path ();
  let ready = Atomic.make 0 and go = Atomic.make false in
  let opened deep =
    Domain.spawn (fun () ->
        RCaml.EffectSyntax.with_open_modules ~effect_opened:deep
          ~deep_opened:deep (fun () ->
            ignore (Atomic.fetch_and_add ready 1 : int);
            while not (Atomic.get go) do
              Domain.cpu_relax ()
            done;
            RCaml.EffectSyntax.value_name Location.none
              (Longident.Lident "continue")))
  in
  let deep = opened true and plain = opened false in
  while Atomic.get ready < 2 do
    Domain.cpu_relax ()
  done;
  Atomic.set go true;
  let deep_result = Domain.join deep and plain_result = Domain.join plain in
  if deep_result <> Some "continue" || plain_result <> None then
    fail "native-effect open state leaked between concurrent rewrites (deep=%s plain=%s)"
      (Option.value ~default:"none" deep_result)
      (Option.value ~default:"none" plain_result);
  let root = if Array.length Sys.argv > 1 then Sys.argv.(1) else "benchmarks/OCaml" in
  let n = corpus root in
  small ();
  Printf.printf "DONE files=%d fails=%d\n" n !fails;
  exit (if !fails = 0 then 0 else 1)
