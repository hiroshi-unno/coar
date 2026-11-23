(* Is every recursive function declared at most once per Z3 context when a
   problem's clauses are converted one by one into one context?

   A constraint problem over a datatype carries a recursive size function per
   datatype, and each backend that hands the clauses to Z3's fixedpoint engine
   (Spacer, the SMT-LIB2 printer) converts them one clause at a time into a
   single context.  Converting each clause with its own [of_formula] declared
   every such function again for each clause.  Z3 4.x accepted the repeated
   declaration; Z3 5.1.0 refuses it with "recursive function ... already
   defined", so Spacer died on every problem with a datatype and two clauses.
   A Z3 4.x library cannot show the difference, so this counts the declarations
   through [Z3interface.rec_func_decl_hook] and requires each (context, name)
   pair at most once -- and at least one declaration, so the check cannot pass
   vacuously.  The fixture applies a recursive function of its own in two
   clauses, since a generated size function no clause applies may be dropped
   before conversion.  The printer no longer declares recursive functions in a
   context at all (see [printed_once]), so for it the printed file is read.

   Build and run from the repository root with
     dune build test/rec_fun_once.exe && ./_build/default/test/rec_fun_once.exe *)

open Core

let ok = ref 0
let bad = ref 0

(* a datatype, a recursive function [g] that two clauses apply, and five
   clauses: satisfiable, so Spacer answers quickly.  [g] has a Bool and an Int
   argument and calls itself at its own Int formal, the family the SMT-LIB2
   printer can carry as a definition; the datatype gives the problem builder's
   generated size function too, which no clause applies *)
let fixture_text =
  "(set-logic HORN)\n\
   (declare-datatypes ((L 0)) (((nil) (cons (hd Int) (tl L)))))\n\
   (define-fun-rec g ((b Bool) (x Int)) Int (ite b x (g true x)))\n\
   (declare-fun P (L) Bool)\n\
   (declare-fun Q (Int) Bool)\n\
   (assert (P nil))\n\
   (assert (forall ((x L)) (=> (P x) (P (cons 1 x)))))\n\
   (assert (forall ((x L)) (=> (and (P x) ((_ is cons) x)) (>= (hd x) 1))))\n\
   (assert (forall ((x Int)) (=> (>= x 0) (Q (g false x)))))\n\
   (assert (forall ((x Int)) (=> (Q x) (>= (g false x) 0))))\n\
   (check-sat)\n"

let fixture () =
  let file = Filename_unix.temp_file "rec_fun_once" ".smt2" in
  Out_channel.write_all file ~data:fixture_text;
  let pcsp =
    PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:false file
  in
  Sys_unix.remove file;
  pcsp

(* each entry: a context (compared physically) and the names declared in it *)
let decls : (Z3.context * string list ref) list ref = ref []

let record ctx name =
  match List.find !decls ~f:(fun (c, _) -> phys_equal c ctx) with
  | Some (_, names) -> names := name :: !names
  | None -> decls := (ctx, ref [ name ]) :: !decls

let check label f =
  decls := [];
  (try f ()
   with e ->
     incr bad;
     printf "FAIL %-8s raised %s\n" label (String.prefix (Exn.to_string e) 100));
  let total = List.sum (module Int) !decls ~f:(fun (_, n) -> List.length !n) in
  let dups =
    List.concat_map !decls ~f:(fun (_, names) ->
        List.filter_map
          (List.sort_and_group !names ~compare:String.compare)
          ~f:(function
            | n :: _ :: _ as g -> Some (sprintf "%s x%d" n (List.length g))
            | _ -> None))
  in
  if total = 0 then (
    incr bad;
    printf "FAIL %-8s no recursive function declared: the check is vacuous\n"
      label)
  else if List.is_empty dups then (
    incr ok;
    printf "ok   %-8s %d declaration(s) in %d context(s), none repeated\n" label
      total (List.length !decls))
  else (
    incr bad;
    printf "FAIL %-8s repeated in one context: %s\n" label
      (String.concat ~sep:", " dups))

(* the backend is built from the second element of a [name, config] file, as
   main.ml does; the nested configs it names are loaded too, so this must run
   from the repository root *)
let spacer_config () =
  match Yojson.Safe.from_file "./config/solver/spacer_pp.json" with
  | `List [ `String _; obj ] -> (
      match SPACER.Config.of_yojson obj with
      | Ok cfg -> Or_error.ok_exn (SPACER.Config.instantiate_ext_files cfg)
      | Error msg -> failwith msg)
  | _ -> failwith "spacer_pp.json: not a [name, config] pair"

(* The printer does not declare a recursive function in a Z3 context: a
   function environment it can carry is printed as one [define-funs-rec]
   command, with every function an ordinary declaration in the context, and any
   other nonempty one is refused.  So its once-per-file property is read off
   the printed text: per function name, the commands that declare or define it
   ([declare-fun], [define-fun], [define-fun-rec], an entry of
   [define-funs-rec]), each required exactly once, and at least one assertion
   applying [g] so the definition is not one nothing uses. *)
(* SMT-LIB's quoted symbols [|...|] clash with the s-expression reader's
   block comments ([#| ... |#]), so a quoted symbol is read as a string atom *)
let sexps_of text =
  Sexp.scan_sexps
    (Lexing.from_string (String.map text ~f:(function '|' -> '"' | c -> c)))

let declarations text =
  let names = function
    | Sexp.List (Sexp.Atom ("declare-fun" | "define-fun" | "define-fun-rec")
                 :: Sexp.Atom n :: _) ->
        [ n ]
    | Sexp.List [ Sexp.Atom "define-funs-rec"; Sexp.List sigs; _ ] ->
        List.filter_map sigs ~f:(function
          | Sexp.List (Sexp.Atom n :: _) -> Some n
          | _ -> None)
    | _ -> []
  in
  List.concat_map (sexps_of text) ~f:names

let rec mentions name = function
  | Sexp.Atom a -> String.equal a name
  | Sexp.List l -> List.exists l ~f:(mentions name)

(* [None] when every name is declared once and [g] is applied, else what is
   wrong *)
let printed_once text =
  let decls = declarations text in
  let count n = List.count decls ~f:(String.equal n) in
  let applied =
    List.exists (sexps_of text) ~f:(function
      | Sexp.List (Sexp.Atom "assert" :: body) -> List.exists body ~f:(mentions "g")
      | _ -> false)
  in
  let dups =
    List.filter_map
      (List.sort_and_group decls ~compare:String.compare)
      ~f:(function
        | n :: _ :: _ as g -> Some (sprintf "%s x%d" n (List.length g))
        | _ -> None)
  in
  if count "g" <> 1 || not applied then
    Some (sprintf "g declared %d time(s), applied in an assertion: %b" (count "g") applied)
  else if not (List.is_empty dups) then
    Some ("repeated in the printed file: " ^ String.concat ~sep:", " dups)
  else None

let () =
  Z3Smt.Z3interface.rec_func_decl_hook := record;
  let pcsp = fixture () in
  let module S = SPACER.Solver.Make (struct
    let config = spacer_config ()
  end) in
  check "spacer" (fun () ->
      match S.solve ~timeout:(Some 20) pcsp with
      | Ok sol -> ignore (PCSP.Problem.str_of_solution sol : string)
      | Error e -> failwith (Error.to_string_hum e));
  (match Printer.Smtlib2.of_pcsp ~id:None pcsp with
  | text ->
      (match printed_once text with
      | None ->
          incr ok;
          printf "ok   printer  %d declaration(s) in the printed file, none repeated\n"
            (List.length (declarations text))
      | Some why ->
          incr bad;
          printf "FAIL printer  %s\n" why);
      (* the reading must catch a repeat: the same text with its definition
         command printed twice fails it *)
      let doubled =
        String.concat ~sep:"\n"
          (List.concat_map (String.split_lines text) ~f:(fun l ->
               if String.is_prefix l ~prefix:"(define-funs-rec" then [ l; l ]
               else [ l ]))
      in
      (match printed_once doubled with
      | Some why ->
          incr ok;
          printf "ok   mutant   the doubled definition is reported (%s)\n" why
      | None ->
          incr bad;
          printf "FAIL mutant   the doubled definition went unreported\n")
  | exception e ->
      incr bad;
      printf "FAIL printer  raised %s\n" (String.prefix (Exn.to_string e) 100));
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
