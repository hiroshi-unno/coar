(* Is the dual of a [0,1]-valued QFL system the system of [1 - X]?

   [QFL.UnitInterval] recognises the bodies whose values stay in [0, 1] and
   computes the dual system (each function read as one minus itself, every
   fixpoint flipped), which is how an upper bound is to be proved by a
   lower-bound procedure.  Three properties, each pinned in both directions:

   1. Recognition: bodies in the fragment are accepted and bodies outside it
      (a constant above 1, weights summing above 1, a subtraction of an
      application, a product of two applications, a state-dependent weight)
      are refused.
   2. Involution: the dual of the dual prints as the input read through the
      fragment, on inline cases and on every equation system under
      [benchmarks/QFL/omega_regular*] that is in the fragment.
   3. Meaning: on systems of nullary equations without alternation, the value
      computed by Kleene iteration for the dual is one minus the value for the
      input, including the cases where a least and a greatest fixpoint differ
      ([X =mu X] is 0 and its dual [X =nu X] is 1).

   Run with:  dune build test/qfl_unit_dual.exe && ./_build/default/test/qfl_unit_dual.exe
   (from the repository root: property 2 reads the benchmark files). *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld
module Silent = Common.Debug.Make ((val Common.Debug.Config.disable))

let checks = ref 0
let failures = ref 0

let check name ok =
  incr checks;
  if not ok then (
    incr failures;
    printf "FAIL %s\n" name)

let parse src =
  match QFL.Util.from_string ~print:Silent.print src with
  | Ok [ p ] -> p
  | Ok _ -> failwithf "expected one problem in %s" src ()
  | Error e -> failwithf "parse error in %s: %s" src (Error.to_string_hum e) ()

(* the input read through the fragment, so that it prints as the dual of the
   dual does: constants folded, sums flattened *)
let normalised (qfl : QFL.Problem.t) =
  let pvars = QFL.UnitInterval.pvars_of qfl in
  List.map qfl.preds ~f:(fun (p : QFL.Pred.t) ->
      { p with body = QFL.UnitInterval.(to_term (of_term pvars p.body)) })

let str_of_preds preds =
  String.concat_map_list ~sep:"\n" preds ~f:(fun (p : QFL.Pred.t) ->
      sprintf "%s %s %s"
        (Ident.name_of_tvar p.name)
        (Predicate.str_of_fop p.kind)
        (Term.str_of p.body))

let involution name (qfl : QFL.Problem.t) =
  match QFL.UnitInterval.dual_preds qfl with
  | Error e -> check (sprintf "%s: dual refused (%s)" name e) false
  | Ok d1 -> (
      match QFL.UnitInterval.dual_preds { qfl with preds = d1 } with
      | Error e -> check (sprintf "%s: dual of dual refused (%s)" name e) false
      | Ok d2 ->
          check
            (sprintf "%s: dual of dual differs" name)
            (String.equal (str_of_preds d2) (str_of_preds (normalised qfl)));
          check
            (sprintf "%s: kinds not flipped" name)
            (List.for_all2_exn qfl.preds d1 ~f:(fun a b ->
                 Stdlib.(QFL.UnitInterval.flip_kind a.kind = b.kind))))

let accepted =
  [
    ( "convex",
      "X 0.0 >= 0.5 s.t. X (x : real) : real =mu 0.5 * X (x + 1.0) + 0.25 * X \
       (x - 1.0) + 0.25;" );
    ( "quotient weights",
      "X 0.0 >= 0.5 s.t. X (x : real) : real =nu (1.0 / 2.0) * Y (x - 1.0) + \
       (1.0 / 2.0) * X 1.0; Y (x : real) : real =mu Y (x + 1.0);" );
    ( "conditional",
      "X 0.0 <= 0.5 s.t. X (x : real) : real =mu if x >= 0.0 then 0.5 * X (x - \
       1.0) else 1.0;" );
    ( "integral",
      "X 0.0 >= 0.1 s.t. X (x : real) : real =mu if x >= 0.0 then unif r. X (x \
       - r) else 1.0;" );
    ( "constant product",
      "X 0.0 >= 0.5 s.t. X (x : real) : real =mu 0.5 * 0.0 + 0.5 * X (x + 1.0);"
    );
    ( "zero weight",
      "X 0.0 >= 0.5 s.t. X (x : real) : real =mu 0.0 * X (x + 1.0) + 0.5 * X \
       (x - 1.0);" );
    ( "max",
      "X 0.0 >= 0.1 s.t. X (x : real) : real =mu max (0.5 * X (x + 1.0)) (X (x \
       - 1.0));" );
  ]

let refused =
  [
    ("constant above 1", "X 0.0 >= 0.5 s.t. X (x : real) : real =mu 1.5;");
    ( "mass above 1",
      "X 0.0 >= 0.5 s.t. X (x : real) : real =mu 0.75 * X (x + 1.0) + 0.5;" );
    ( "subtraction",
      "F 1.0 <= 0.5 s.t. F (x : real) : real =mu 1.0 - G x; G (x : real) : \
       real =mu 0.5 * G x;" );
    ( "product",
      "X 0.0 >= 0.5 s.t. X (x : real) : real =mu X (x + 1.0) * X (x - 1.0);" );
    ( "state weight",
      "X 0.0 >= 0.5 s.t. X (x : real) : real =mu x * X (x + 1.0);" );
  ]

(* the value of a system of nullary equations; one equation each, so no
   nesting: Kleene iteration from 0 for mu and from 1 for nu *)
let value_of_single src =
  let qfl = parse src in
  let pvars = QFL.UnitInterval.pvars_of qfl in
  match qfl.preds with
  | [ p ] ->
      let u = QFL.UnitInterval.of_term pvars p.body in
      let rec ev v : QFL.UnitInterval.u -> float = function
        | Const q -> Q.to_float q
        | App _ -> v
        | Comb (ws, q) ->
            List.fold ws ~init:(Q.to_float q) ~f:(fun acc (w, u) ->
                acc +. (Q.to_float w *. ev v u))
        | Opt (Ident.Tvar "max", _, us) ->
            List.fold us ~init:0. ~f:(fun acc u -> Float.max acc (ev v u))
        | Opt (_, _, us) ->
            List.fold us ~init:1. ~f:(fun acc u -> Float.min acc (ev v u))
        | Ite (c, a, b) ->
            if Formula.is_true (Evaluator.simplify (Formula.of_bool_term c))
            then ev v a
            else ev v b
        | Integ _ | Draw _ -> failwith "not a nullary case"
      in
      let start = match p.kind with Predicate.Mu -> 0. | _ -> 1. in
      let v = ref start in
      for _ = 1 to 10_000 do
        v := ev !v u
      done;
      let dual =
        match QFL.UnitInterval.dual_preds qfl with
        | Ok [ d ] -> d
        | _ -> failwith "dual"
      in
      let du = QFL.UnitInterval.of_term pvars dual.body in
      let dv = ref (match dual.kind with Predicate.Mu -> 0. | _ -> 1.) in
      for _ = 1 to 10_000 do
        dv := ev !dv du
      done;
      (!v, !dv)
  | _ -> failwith "one equation expected"

let meaning =
  [
    ("mu X = X", "X <= 0.5 s.t. X : real =mu X;", 0.);
    ("constant", "X <= 0.5 s.t. X : real =mu 0.25;", 0.25);
    ( "conditional constant",
      "X <= 0.5 s.t. X : real =mu if 1.0 >= 0.0 then 0.25 else X;",
      0.25 );
    ("nu X = X", "X <= 0.5 s.t. X : real =nu X;", 1.);
    ("mu affine", "X <= 0.5 s.t. X : real =mu 0.5 * X + 0.25;", 0.5);
    ("nu leaky", "X <= 0.5 s.t. X : real =nu 0.5 * X;", 0.);
    ("mu max", "X <= 0.5 s.t. X : real =mu max (0.5 * X + 0.5) 0.25;", 1.);
  ]

let () =
  List.iter accepted ~f:(fun (name, src) ->
      let qfl = parse src in
      check
        (sprintf "accepted: %s" name)
        (Result.is_ok (QFL.UnitInterval.check qfl));
      involution name qfl;
      match QFL.UnitInterval.dual_problem qfl with
      | Ok d -> (
          match (qfl.query, d.query) with
          | Check q, Check q' ->
              check
                (sprintf "%s: query not reflected" name)
                (Stdlib.(q.kind <> q'.kind)
                && Q.equal
                     (Option.value_exn (QFL.UnitInterval.const_of q'.bound))
                     (Q.sub Q.one
                        (Option.value_exn (QFL.UnitInterval.const_of q.bound)))
                )
          | _ -> check (sprintf "%s: query kind" name) false)
      | Error e -> check (sprintf "%s: dual_problem refused (%s)" name e) false);
  List.iter refused ~f:(fun (name, src) ->
      check
        (sprintf "refused: %s" name)
        (Result.is_error (QFL.UnitInterval.check (parse src))));
  List.iter meaning ~f:(fun (name, src, expected) ->
      let v, dv = value_of_single src in
      check
        (sprintf "meaning: %s value %g, expected %g" name v expected)
        (Float.( < ) (Float.abs (v -. expected)) 1e-9);
      check
        (sprintf "meaning: %s dual value %g, expected %g" name dv (1. -. v))
        (Float.( < ) (Float.abs (dv -. (1. -. v))) 1e-9));
  let in_fragment = ref 0 and outside = ref 0 in
  (* every .qhes below the directory, at any depth: its files sit in one
     subdirectory per source, and a listing of the top level alone saw none of
     them.  [ltlverp_prob] is a generated corpus that is not in the tree. *)
  let rec qhes_under dir =
    Sys_unix.ls_dir dir
    |> List.sort ~compare:String.compare
    |> List.concat_map ~f:(fun f ->
        let path = Filename.concat dir f in
        if Sys_unix.is_directory_exn path then
          if String.equal f "ltlverp_prob" then [] else qhes_under path
        else if String.is_suffix f ~suffix:".qhes" then [ path ]
        else [])
  in
  List.iter (qhes_under "benchmarks/QFL/omega_regular") ~f:(fun path ->
      match QFL.Util.from_file ~print:Silent.print path with
      | Error _ -> check (sprintf "%s: does not parse" path) false
      | Ok problems ->
          List.iter problems ~f:(fun qfl ->
              match QFL.UnitInterval.check qfl with
              | Ok () ->
                  incr in_fragment;
                  involution path qfl
              | Error e ->
                  incr outside;
                  printf "outside the [0,1] fragment: %s (%s)\n" path e));
  printf "benchmarks: %d systems in the fragment, %d outside\n" !in_fragment
    !outside;
  (* QFL_UNIT_CENSUS=1: every .qhes under benchmarks/QFL, the [0,1] ones listed
     (the inputs the [0,1] procedures can take) and each checked for the
     involution; files that do not parse or are refused are counted, not
     failed, since the census is about the corpus, not the reader *)
  if Option.is_some (Sys.getenv "QFL_UNIT_CENSUS") then (
    let rec walk dir =
      Sys_unix.ls_dir dir
      |> List.sort ~compare:String.compare
      |> List.concat_map ~f:(fun f ->
          let path = Filename.concat dir f in
          if Sys_unix.is_directory_exn path then walk path
          else if String.is_suffix f ~suffix:".qhes" then [ path ]
          else [])
    in
    let unit = ref 0 and other = ref 0 and unread = ref 0 in
    List.iter (walk "benchmarks/QFL") ~f:(fun path ->
        match QFL.Util.from_file ~print:Silent.print path with
        | exception _ -> incr unread
        | Error _ -> incr unread
        | Ok problems ->
            List.iter problems ~f:(fun qfl ->
                match QFL.UnitInterval.check qfl with
                | Ok () ->
                    incr unit;
                    printf "UNIT %s (%s)\n" path
                      (if QFL.Problem.has_only_mu qfl then "mu only"
                       else if QFL.Problem.has_only_nu qfl then "nu only"
                       else "mu and nu");
                    involution path qfl
                | Error _ -> incr other));
    printf "census: %d [0,1] systems, %d others, %d files unread\n" !unit !other
      !unread);
  printf "%d checks, %d failures\n" !checks !failures;
  if !failures > 0 then exit 1
