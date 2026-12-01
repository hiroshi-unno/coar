(* Does [-p qfl] read back the QFL problem the printer writes?

   The printer ([QFL.Qhes]) writes a QFL problem in the concrete syntax of the
   [.qhes] reader; it is what the printer backend shows for [-p qfl],
   [-p pgcl] and [-p sgcl].  For every input, the problem is built as the tool
   builds it (read from a [.qhes], or reduced from a [.pgcl] or a [.sgcl]),
   printed, read back, and the two problems compared: the same equations
   (name, fixpoint, parameters and their sorts, body, annotations, supplied
   certificate, domain) and
   the same query.  Compared through [Term.str_of], after two identifications
   the printed syntax forces: a nullary function, which the reader takes as a
   variable, is read as the application it is, and the variable of a binder
   ([unif r. F], [sup z. F], [inf z in [a, b]. F], [rnd z in [a, b] ~ p. F],
   [draw z ~ D. F]), which the reader
   renames apart, is numbered by first occurrence.  An absent antecedent of a quantified query equals [true].
   The comparison is up to a renaming of the declared names (the functions,
   their parameters and the query's quantified variables), which the printer
   renames where the reader could not read them as they are; a set of
   controls, run first, checks that it identifies a renaming and still tells
   two different problems apart.  The problem read back must also print as
   the same text: [str_of (read (str_of p)) = str_of p], although the reader
   renames every binder's variable apart at each read.

   An input with several problems (several queries, or a problem with
   vectors) is also printed as the one text the printer backend writes for it
   ([QFL.Qhes.str_of_list]), which must read back as as many problems, each
   the same as the one given up to the equations its query does not reach
   (one text holds one system of equations for all its queries), and print
   again as the same text; two controls (vector components that name their
   function alike, and two queries of one system) run first, and three of the
   text's form: problems that differ only in bodies and the bound, whether
   their functions are named alike or apart, are printed as one query with
   vectors, and problems that differ elsewhere as several queries.  Its
   outcomes are counted on a line of their own.

   Outcomes, kept apart: [ok] (read back as the same problem), [declined] (the
   reduction or the printer refuses the input, with its message), [MISMATCH]
   (read back as a different problem, or not read at all).  Exit status 1 iff
   there is a mismatch.

   Run with:
     dune build test/qfl_print_round_trip.exe
     ./_build/default/test/qfl_print_round_trip.exe [--dump DIR] [FILE|DIR ...]
   With no argument it reads benchmarks/QFL, benchmarks/pGCL and
   benchmarks/SGCL; [--dump DIR] also writes each printed problem to DIR (and
   an input's problems as one text to [<input>_all.qhes]). *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld
module Silent = Common.Debug.Make ((val Common.Debug.Config.disable))

let print = Silent.print
let ok = ref 0
let declined = ref 0
let mismatches = ref 0

(* the problem as text, with the identifications above, and up to a renaming
   of the names the problem declares: the [i]-th equation's function is
   [fun<i>], the [j]-th parameter of an equation [arg<j>] in that equation,
   and the [j]-th quantified variable of the query [param<j>] in the query.
   The printer renames an identifier the reader cannot read as it is (a
   keyword such as [dist], a name with a character the lexer refuses) to
   [qhes_<n>], consistently, so only the positions of the declared names are
   the problem's; a variable no equation or query declares keeps its name, so
   a free variable read back as another one is still a difference.  Assumes
   the equations keep their order through the printer and the reader. *)
let canon (qfl : QFL.Problem.t) =
  let fun_names =
    Map.Poly.of_alist_reduce ~f:(fun a _ -> a)
      (List.mapi qfl.preds ~f:(fun i (p : QFL.Pred.t) ->
           (p.name, Ident.Tvar (sprintf "fun<%d>" i))))
  in
  let fun_name x = Option.value (Map.Poly.find fun_names x) ~default:x in
  let local ~prefix senv =
    Map.Poly.of_alist_reduce ~f:(fun a _ -> a)
      (List.mapi senv ~f:(fun j (x, _) ->
           (x, Ident.Tvar (sprintf "%s<%d>" prefix j))))
  in
  let term ~env t =
    Term.map_term true t ~f:(function
      | Term.Var (x, _, _) when Map.Poly.mem fun_names x ->
          Term.mk_fvar_app (fun_name x) [] T_real.SReal []
      | Term.Var (x, s, info) when Map.Poly.mem env x ->
          Term.mk_var ~info (Map.Poly.find_exn env x) s
      | FunApp (FVar (x, sargs, sret), args, info) ->
          Term.mk_fsym_app ~info (FVar (fun_name x, sargs, sret)) args
      | FunApp (T_int.Neg, [ FunApp (T_int.Int n, [], _) ], _) ->
          T_int.mk_int (Z.neg n)
      | FunApp (T_real.RNeg, [ FunApp (T_real.Real q, [], _) ], _) ->
          T_real.mk_real (Q.neg q)
      | FunApp
          ( T_real.RDiv,
            [ FunApp (T_real.Real p, [], _); FunApp (T_real.Real q, [], _) ],
            _ )
        when not (Q.equal q Q.zero) ->
          T_real.mk_real (Q.div p q)
      | t -> t)
    |> Term.str_of
  in
  let formula ~env phi = term ~env (T_bool.of_formula phi) in
  let formulas ~env l =
    String.concat ~sep:", " (List.map l ~f:(formula ~env))
  in
  let senv ~env l =
    str_of_sort_env_list Term.str_of_sort
      (List.map l ~f:(fun (x, s) ->
           (Option.value (Map.Poly.find env x) ~default:x, s)))
  in
  let query =
    match qfl.query with
    | Check c ->
        let env = local ~prefix:"param" c.params in
        sprintf "check %s %s strict=%b %s(%s) bound %s"
          (senv ~env c.params)
          (match c.left with
          | None -> formula ~env (Formula.mk_true ())
          | Some l -> formula ~env l)
          c.strict
          (match c.kind with UB -> "UB " | LB -> "LB ")
          (String.concat ~sep:", "
             (List.map ~f:(term ~env)
                (Term.mk_fvar_app c.name [] T_real.SReal [] :: c.args)))
          (term ~env c.bound)
    | q -> QFL.Problem.str_of_query q
  in
  let text =
    query ^ "\n"
    ^ String.concat_map_list ~sep:"\n" qfl.preds ~f:(fun (p : QFL.Pred.t) ->
        let env = local ~prefix:"arg" p.args in
        sprintf "%s %s %s | %s certificate %s requires %s = %s"
          (Ident.name_of_tvar (fun_name p.name))
          (Predicate.str_of_fop p.kind)
          (senv ~env p.args) (formulas ~env p.annots)
          (Option.value_map p.cert ~default:"-" ~f:(term ~env))
          (formulas ~env p.arg_constrs)
          (term ~env p.body))
  in
  (* variables of the binders [unif], [sup], [inf], [rnd] and [draw], which the
     reader renames apart, numbered by first occurrence; the function symbols
     a draw is built from ([draw_geometric], ...) are names, not variables; a
     new binder's prefix must be added here (script/check_qfl_binder_prefixes.sh
     compares this list with the prefixes the reader under lib/QFL renames with) *)
  let tbl = Hashtbl.create (module String) in
  let re = Str.regexp "\\(unif\\|sup\\|inf\\|rnd\\|draw\\)_[A-Za-z0-9_'#]*" in
  Str.global_substitute re
    (fun s ->
      let v = Str.matched_string s in
      if List.exists QFL.Moments.names ~f:(fun d -> String.equal ("draw_" ^ d) v)
      then v
      else
      match Hashtbl.find tbl v with
      | Some n -> n
      | None ->
          let n = sprintf "bound<%d>" (Hashtbl.length tbl) in
          Hashtbl.set tbl ~key:v ~data:n;
          n)
    text

let dump_dir = ref None

let dump file i text =
  Option.iter !dump_dir ~f:(fun dir ->
      let slug =
        String.map file ~f:(fun c -> if Char.is_alphanum c || Char.equal c '-' then c else '_')
      in
      Out_channel.write_all
        (Filename.concat dir
           (sprintf "%s%s.qhes" slug
              (if i = 0 then "" else if i < 0 then "_all" else sprintf "_%d" i)))
        ~data:text)

let check_problem file i (qfl : QFL.Problem.t) =
  match QFL.Qhes.str_of qfl with
  | exception Common.Refusal.Refused msg ->
      incr declined;
      printf "declined %s: the printer refuses: %s\n" file msg
  | text -> (
      dump file i text;
      match QFL.Util.from_string ~print text with
      | Ok [ qfl' ] -> (
          let a = canon qfl and b = canon qfl' in
          if not (String.equal a b) then (
            incr mismatches;
            printf "MISMATCH %s: read back as a different problem\n--- built\n%s\n--- read back\n%s\n" file a b)
          else
            match QFL.Qhes.str_of qfl' with
            | again when String.equal text again -> incr ok
            | again ->
                incr mismatches;
                printf "MISMATCH %s: printed again as another text\n--- printed\n%s\n--- printed again\n%s\n" file text again
            | exception exn ->
                incr mismatches;
                printf "MISMATCH %s: not printed again: %s\n" file (Exn.to_string exn))
      | Ok l ->
          incr mismatches;
          printf "MISMATCH %s: read back as %d problems\n" file (List.length l)
      | Error e ->
          incr mismatches;
          printf "MISMATCH %s: not read back: %s\n%s\n" file (Error.to_string_hum e) text
      | exception exn ->
          incr mismatches;
          printf "MISMATCH %s: not read back: %s\n%s\n" file (Exn.to_string exn) text)

(* the problem with only the equations its query reaches (through the
   query's function, the functions its bound applies, and the functions the
   reached equations' bodies and certificates apply), in their order *)
let restrict (qfl : QFL.Problem.t) =
  let funs_of_term t =
    Set.union (Term.fvs_of t)
      (Set.Poly.filter_map (Term.fvar_apps_of t) ~f:(function
        | Term.FunApp (FVar (f, _, _), _, _) -> Some f
        | _ -> None))
  in
  let roots =
    match qfl.query with
    | Check c -> Set.add (funs_of_term c.bound) c.name
    | Finite f -> Set.Poly.singleton f.name
    | DistCheck d -> Set.Poly.singleton d.name
  in
  let rec close reached =
    let reached' =
      List.fold qfl.preds ~init:reached ~f:(fun acc (p : QFL.Pred.t) ->
          if Set.mem reached p.name then
            Set.union acc
              (Set.union (funs_of_term p.body)
                 (Option.value_map p.cert ~default:Set.Poly.empty ~f:funs_of_term))
          else acc)
    in
    if Set.length reached' = Set.length reached then reached else close reached'
  in
  let reached = close roots in
  { qfl with preds = List.filter qfl.preds ~f:(fun p -> Set.mem reached p.name) }

(* Several problems of one input (its queries, or the components of a problem
   with vectors) printed as one text ([QFL.Qhes.str_of_list], what the printer
   backend writes): read back, it must give as many problems, the [i]-th the
   [i]-th given up to the equations its query does not reach (the text holds
   one system for all its queries), and printing them again must give the
   same text. *)
let lists_ok = ref 0
let lists_declined = ref 0
let lists_mismatches = ref 0

let check_list file (problems : QFL.Problem.t list) =
  match QFL.Qhes.str_of_list problems with
  | exception Common.Refusal.Refused msg ->
      incr lists_declined;
      printf "declined %s as one text: the printer refuses: %s\n" file msg
  | text -> (
      dump file (-1) text;
      let mismatch what =
        incr lists_mismatches;
        printf "MISMATCH %s as one text: %s\n%s\n" file what text
      in
      match QFL.Util.from_string ~print text with
      | Ok back when List.length back = List.length problems -> (
          let differ =
            List.filter_mapi (List.zip_exn problems back) ~f:(fun i (a, b) ->
                let a = canon (restrict a) and b = canon (restrict b) in
                if String.equal a b then None
                else Some (sprintf "problem %d read back as a different problem\n--- built\n%s\n--- read back\n%s" (i + 1) a b))
          in
          match (differ, QFL.Qhes.str_of_list back) with
          | [], again when String.equal text again -> incr lists_ok
          | [], again -> mismatch (sprintf "printed again as another text:\n%s" again)
          | d :: _, _ -> mismatch d
          | exception exn -> mismatch ("not printed again: " ^ Exn.to_string exn))
      | Ok back -> mismatch (sprintf "read back as %d problems, not %d" (List.length back) (List.length problems))
      | Error e -> mismatch ("not read back: " ^ Error.to_string_hum e)
      | exception exn -> mismatch ("not read back: " ^ Exn.to_string exn))

let problems_of file =
  match snd (Filename.split_extension file) with
  | Some "qhes" -> Some (fun () -> QFL.Util.from_file ~print file |> Or_error.ok_exn)
  | Some "pgcl" ->
      Some
        (fun () ->
          PGCL.Util.groups_from_file ~print file
          |> Or_error.ok_exn
          |> PGCL.Util.printable_problems_of ~print
          |> List.map ~f:fst)
  | Some "sgcl" ->
      Some
        (fun () ->
          let sgcl = SGCL.Util.from_file ~print file |> Or_error.ok_exn in
          [ SGCL.Util.problem_of ~filename:file ~print sgcl ])
  | _ -> None

let check_file file =
  match problems_of file with
  | None -> ()
  | Some build -> (
      match build () with
      | problems ->
          List.iteri problems ~f:(check_problem file);
          if List.length problems > 1 then check_list file problems
      | exception Common.Refusal.Refused msg ->
          incr declined;
          printf "declined %s: the reduction refuses: %s\n" file msg
      | exception exn when not (Common.Timer.is_async exn) ->
          incr declined;
          printf "declined %s: not read or not reduced: %s\n" file
            (String.prefix (Exn.to_string exn) 300))

(* Controls, run before the inputs, of the comparison itself: it must
   identify a problem with its renaming, including the renaming the printer
   makes of a keyword-named variable, and must still tell apart two problems
   that differ in a constant or in which parameter a guard reads.  A failed
   control makes every verdict of the run meaningless, so it fails the run. *)
let controls () =
  let read text =
    match QFL.Util.from_string ~print text with
    | Ok [ q ] -> q
    | _ -> failwith ("a control problem was not read: " ^ text)
  in
  let problem ?(f = "Q") ?(x = "x") ?(y = "y") ?(a = "a") ?(guard = "x")
      ?(step = "1.0") () =
    let guard = if String.equal guard "x" then x else y in
    sprintf
      "forall (%s : real). %s >= 0.0 => %s %s 0.0 <= 1.0\nwhere\n\
       %s (%s : real) (%s : real) : real =mu if %s >= 1.0 then 0.0 else %s (%s + %s) %s;\n"
      a a f a f x y guard f x step y
  in
  let base = read (problem ()) in
  (* the base problem with its first parameter named [dist], a keyword of
     the reader, which the printer must rename *)
  let keyword_named =
    let dist = Ident.Tvar "dist" in
    {
      base with
      preds =
        List.map base.preds ~f:(fun (p : QFL.Pred.t) ->
            match p.args with
            | (x, s) :: rest ->
                {
                  p with
                  args = (dist, s) :: rest;
                  body =
                    Term.subst
                      (Map.Poly.singleton x (Term.mk_var dist s))
                      p.body;
                }
            | [] -> p);
    }
  in
  let printed_and_read q = read (QFL.Qhes.str_of q) in
  let checks =
    [
      ( "renamed function, parameters and quantified variable",
        true,
        canon base,
        canon (read (problem ~f:"R" ~x:"u" ~y:"v" ~a:"b" ())) );
      ( "keyword-named parameter through the printer",
        true,
        canon keyword_named,
        canon (printed_and_read keyword_named) );
      ( "another constant",
        false,
        canon base,
        canon (read (problem ~step:"2.0" ())) );
      ( "the guard on the other parameter",
        false,
        canon base,
        canon (read (problem ~guard:"y" ())) );
    ]
  in
  let failed =
    List.filter checks ~f:(fun (_, same, a, b) ->
        Bool.( <> ) same (String.equal a b))
  in
  List.iter failed ~f:(fun (what, same, a, b) ->
      printf "CONTROL FAILED (%s): expected %s\n--- first\n%s\n--- second\n%s\n"
        what (if same then "equal" else "different") a b);
  printf "controls: %d of %d hold\n" (List.length checks - List.length failed)
    (List.length checks);
  if not (List.is_empty failed) then exit 1;
  (* the components of a problem with vectors name their function alike with
     different bodies, so as one text they must be renamed apart; and two
     queries of one system must share it *)
  List.iter
    [
      ( "vector components",
        "forall (x : real). F x <= [2.0; 3.0]\nwhere\n\
         F (x : real) : real =mu if x >= 1.0 then [1.0; 2.0] else F (x + 1.0);\n",
        2 );
      ( "two queries of one system",
        "F 0.0 <= 2.0; F 1.0 <= 3.0\nwhere\n\
         F (x : real) : real =mu if x >= 1.0 then 1.0 else F (x + 1.0);\n",
        2 );
    ]
    ~f:(fun (what, text, n) ->
      let before = !lists_ok in
      (match QFL.Util.from_string ~print text with
      | Ok l when List.length l = n -> check_list ("control: " ^ what) l
      | _ -> ());
      if !lists_ok = before then (
        printf "CONTROL FAILED (%s as one text)\n" what;
        exit 1));
  lists_ok := 0;
  printf "controls as one text: 2 of 2 hold\n";
  (* the form of the one text: problems that share their system of equations
     except in bodies and the bound (vector components, or problems that name
     their functions apart, as the pGCL frontend's components do) are printed
     as one query with vectors, [<= [b1; b2]] and a body [[e1; e2]] (the
     whole body of each component an element, so a guard that differs is a
     body that differs); problems that differ elsewhere (here the fixpoint of
     the equation) as several queries *)
  let one text =
    match QFL.Util.from_string ~print text with
    | Ok [ q ] -> q
    | _ -> failwith ("a control problem was not read: " ^ text)
  in
  let fun_problem ?(f = "F") ?(fix = "mu") ~value ~bound () =
    one
      (sprintf
         "forall (x : real). %s x <= %s\nwhere\n\
          %s (x : real) : real =%s if x >= 1.0 then %s else %s (x + 1.0);\n"
         f bound f fix value f)
  in
  let vector_text text =
    String.is_substring text ~substring:"<= [2.0; 3.0]"
    && String.is_substring text ~substring:"=mu\n  [(if x >= 1.0 then 1.0 else"
    && not (String.is_substring text ~substring:"// component")
  in
  let forms =
    [
      ( "vector components as a vector",
        (match
           QFL.Util.from_string ~print
             "forall (x : real). F x <= [2.0; 3.0]\nwhere\n\
              F (x : real) : real =mu if x >= 1.0 then [1.0; 2.0] else F (x + 1.0);\n"
         with
        | Ok l -> l
        | Error e -> failwith (Error.to_string_hum e)),
        vector_text );
      ( "components with functions named apart as a vector",
        [
          fun_problem ~value:"1.0" ~bound:"2.0" ();
          fun_problem ~f:"G" ~value:"2.0" ~bound:"3.0" ();
        ],
        vector_text );
      ( "problems that differ in a fixpoint as several queries",
        [
          fun_problem ~value:"1.0" ~bound:"2.0" ();
          fun_problem ~f:"G" ~fix:"nu" ~value:"2.0" ~bound:"3.0" ();
        ],
        fun text -> String.is_substring text ~substring:"// component 2 of 2" );
    ]
  in
  List.iter forms ~f:(fun (what, problems, form) ->
      let before = !lists_ok in
      check_list ("control: " ^ what) problems;
      let text =
        try QFL.Qhes.str_of_list problems
        with exn when not (Common.Timer.is_async exn) -> ""
      in
      if !lists_ok = before || not (form text) then (
        printf "CONTROL FAILED (%s)\n%s\n" what text;
        exit 1));
  lists_ok := 0;
  printf "controls of the one text's form: %d of %d hold\n" (List.length forms)
    (List.length forms);
  (* binders whose variables the reader renames apart at each read, nested
     under one name and named like the equation's parameter, so the printer
     must name them apart without capture, and must print the problem read
     back as the same text *)
  let ok_before = !ok and mismatches_before = !mismatches in
  check_problem "control: binders" 0
    (read
       "F 0.0 <= 5.0\nwhere\n\
        F (r : real) : real =mu (unif r. (unif r. (r + (sup z. (inf z in [0.0, 1.0]. \
        (rnd z in [0.0, 1.0] ~ (1.0). (draw z ~ geometric(0.5). (z + r))))))));\n");
  if !ok = ok_before || !mismatches <> mismatches_before then (
    printf "CONTROL FAILED (binders printed again as the same text)\n";
    exit 1);
  ok := ok_before;
  printf "controls with binders: 1 of 1 hold\n"

let rec walk path =
  if Sys_unix.is_directory_exn path then
    Sys_unix.ls_dir path |> List.sort ~compare:String.compare
    |> List.iter ~f:(fun f -> walk (Filename.concat path f))
  else check_file path

let () =
  let args = List.tl_exn (Array.to_list (Sys.get_argv ())) in
  let rec parse = function
    | "--dump" :: dir :: rest ->
        dump_dir := Some dir;
        parse rest
    | l -> l
  in
  let paths =
    match parse args with
    | [] -> [ "benchmarks/QFL"; "benchmarks/pGCL"; "benchmarks/SGCL" ]
    | l -> l
  in
  controls ();
  List.iter paths ~f:walk;
  printf "qfl print round trip: %d ok, %d declined, %d mismatches\n" !ok
    !declined !mismatches;
  printf "as one text (inputs with several problems): %d ok, %d declined, %d mismatches\nDONE\n"
    !lists_ok !lists_declined !lists_mismatches;
  if !mismatches > 0 || !lists_mismatches > 0 then exit 1
