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
   ([unif r. F], [sup z. F], [rnd z in [a, b] ~ p. F], [draw z ~ D. F]), which the reader
   renames apart, is numbered by first occurrence.  An absent antecedent of a quantified query equals [true].
   The comparison is up to a renaming of the declared names (the functions,
   their parameters and the query's quantified variables), which the printer
   renames where the reader could not read them as they are; a set of
   controls, run first, checks that it identifies a renaming and still tells
   two different problems apart.

   Outcomes, kept apart: [ok] (read back as the same problem), [declined] (the
   reduction or the printer refuses the input, with its message), [MISMATCH]
   (read back as a different problem, or not read at all).  Exit status 1 iff
   there is a mismatch.

   Run with:
     dune build test/qfl_print_round_trip.exe
     ./_build/default/test/qfl_print_round_trip.exe [--dump DIR] [FILE|DIR ...]
   With no argument it reads benchmarks/QFL, benchmarks/pGCL and
   benchmarks/SGCL; [--dump DIR] also writes each printed problem to DIR. *)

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
  (* variables of the binders [unif], [sup], [rnd] and [draw], which the
     reader renames apart, numbered by first occurrence; the function symbols
     a draw is built from ([draw_geometric], ...) are names, not variables *)
  let tbl = Hashtbl.create (module String) in
  let re = Str.regexp "\\(unif\\|sup\\|rnd\\|draw\\)_[A-Za-z0-9_'#]*" in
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
        (Filename.concat dir (sprintf "%s%s.qhes" slug (if i = 0 then "" else sprintf "_%d" i)))
        ~data:text)

let check_problem file i (qfl : QFL.Problem.t) =
  match QFL.Qhes.str_of qfl with
  | exception Common.Refusal.Refused msg ->
      incr declined;
      printf "declined %s: the printer refuses: %s\n" file msg
  | text -> (
      dump file i text;
      match QFL.Util.from_string ~print text with
      | Ok [ qfl' ] ->
          let a = canon qfl and b = canon qfl' in
          if String.equal a b then incr ok
          else (
            incr mismatches;
            printf "MISMATCH %s: read back as a different problem\n--- built\n%s\n--- read back\n%s\n" file a b)
      | Ok l ->
          incr mismatches;
          printf "MISMATCH %s: read back as %d problems\n" file (List.length l)
      | Error e ->
          incr mismatches;
          printf "MISMATCH %s: not read back: %s\n%s\n" file (Error.to_string_hum e) text
      | exception exn ->
          incr mismatches;
          printf "MISMATCH %s: not read back: %s\n%s\n" file (Exn.to_string exn) text)

let problems_of file =
  match snd (Filename.split_extension file) with
  | Some "qhes" -> Some (fun () -> QFL.Util.from_file ~print file |> Or_error.ok_exn)
  | Some "pgcl" ->
      Some
        (fun () ->
          PGCL.Util.from_file ~print file
          |> Or_error.ok_exn
          |> List.map ~f:(fun pgcl -> fst (PGCL.Util.printable_problem_of ~print pgcl)))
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
      | problems -> List.iteri problems ~f:(check_problem file)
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
  if not (List.is_empty failed) then exit 1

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
  printf "qfl print round trip: %d ok, %d declined, %d mismatches\nDONE\n" !ok
    !declined !mismatches;
  if !mismatches > 0 then exit 1
