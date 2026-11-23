(* Does the guarded combination of a key's copies keep its contract?

   The strategy-synthesis solver refines one player's strategy by solving a
   small problem whose unknowns are all functional: nullary Skolem constants
   [C_i], one per universal [s_i], and copies [K$1 .. K$m] of an opponent
   strategy key [K], one per visit of the counter-play to [K]'s decision
   point, each applied once and positively as [K$j(a_j, r_j)].  The problem is
   solved from one model: each copy gets its own function, selected at its own
   argument point.  When the copies' terms differ, the guard step combines
   them into one definition [ite(g_1, t_1, .. t_k)] whose guards separate the
   copies' argument points, so that ONE function serves every copy.

   What is checked, per case:
   - the solution returned makes every formula valid, by the same Z3 query
     the solver makes, because a solution that is not valid refines a
     strategy with a step nothing supports;
   - where guards are expected, every copy has the same function and that
     function contains an if-then-else; and no copy's own ungrouped function,
     used for every copy, is valid -- so the guard is what makes one function
     possible, not decoration;
   - where the combination must be refused (two copies selected at one
     argument point with different values, or copies with no argument to
     separate on), the solution is the ungrouped one, still valid, and the
     trace line names the reason.

   The last cases are the bound-preferring selection ([prefer_bound]): a key
   whose result the formula confines to an interval gets, without the flag,
   the published selection's choice (the bound nearer the model, or that
   bound moved inside by the simplest unit fraction below the interval's
   width when it is strict) and, with it, an end of the interval
   -- the bound itself when the interval is closed there, a point just inside
   it when it is open, since a strict bound is not an admissible value -- and
   both solutions must be valid.  A bound pass whose solution fails the check
   must leave the solution without the flag; within this shape a candidate
   keeping the selection's contract fails the validity query only by a Z3
   non-answer, so that failure is injected through [check].  And two copies
   whose ends differ must still be combined by the guards.

   The problems are built directly because the shape is produced several
   stages inside a strategy-synthesis run and no input states it. *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let fail what =
  incr bad;
  print_endline ("VIOLATION  " ^ what)

let pass what =
  incr ok;
  print_endline ("ok    " ^ what)

let tv s = Ident.Tvar s
let pv s = Ident.Pvar s

(* A problem of one formula

     not C_1(s_1) \/ ... \/ not C_n(s_n) \/ (phi /\ K$1(args_1, r_1) /\ ...)

   over universals of sort [sort], with every unknown of kind FN; [copies] are
   the argument lists and results of the copies of one key [K] of arity
   [arity] (arguments only). *)
let problem ~sort ~vars ~phi ~arity ~copies =
  let old_sort = Logic.ExtTerm.to_old_sort sort in
  let consts = List.map vars ~f:(fun s -> ("C_" ^ s, s)) in
  let skolem_lits =
    List.map consts ~f:(fun (c, s) ->
        Formula.mk_neg @@ Formula.mk_atom
        @@ Atom.mk_pvar_app (pv c) [ old_sort ] [ Term.mk_var (tv s) old_sort ])
  in
  let names = List.mapi copies ~f:(fun j _ -> sprintf "K$%d" (j + 1)) in
  let key_atoms =
    List.map2_exn names copies ~f:(fun name (args, res) ->
        Formula.mk_atom
        @@ Atom.mk_pvar_app (pv name)
             (List.map (args @ [ res ]) ~f:(fun _ -> old_sort))
             (args @ [ res ]))
  in
  let body = Formula.or_of (skolem_lits @ [ Formula.and_of (phi :: key_atoms) ]) in
  let uni_senv =
    Map.Poly.of_alist_exn (List.map vars ~f:(fun s -> (tv s, sort)))
  in
  let senv =
    Map.Poly.of_alist_exn
      (List.map names ~f:(fun n -> (n, arity + 1))
      @ List.map consts ~f:(fun (c, _) -> (c, 1))
      |> List.map ~f:(fun (u, n) ->
          ( tv u,
            Logic.Sort.mk_fun
              (List.init n ~f:(fun _ -> sort) @ [ Logic.BoolTerm.SBool ]) )))
  in
  let kind_map = Map.Poly.map senv ~f:(fun _ -> Kind.FN) in
  let params = PCSP.Params.make ~kind_map senv in
  ( List.map names ~f:tv,
    PCSP.Problem.normalize
    @@ PCSP.Problem.of_formulas ~params
         (Set.Poly.singleton (uni_senv, Logic.ExtTerm.of_old_formula body)) )

(* the copies of [K] come from [K], by the solver's naming rule *)
let origin_of x =
  if String.is_prefix (Ident.name_of_tvar x) ~prefix:"K$" then Some (tv "K")
  else None

(* the check the solver makes before it uses a solution *)
let valid pfwcsp sol =
  Set.for_all (PCSP.Problem.formulas_of pfwcsp) ~f:(fun (uni_senv, phi) ->
      let phi =
        Logic.ExtTerm.to_old_fml Map.Poly.empty uni_senv
        @@ Logic.ExtTerm.subst sol phi
      in
      match
        Z3Smt.Z3interface.check_valid ~timeout:(Some 5000) ~id:None
          (LogicOld.get_fenv ()) phi
      with
      | `Valid -> true
      | _ -> false)

let rec has_ite = function
  | Logic.Con (Logic.BoolTerm.IfThenElse, _) -> true
  | Logic.Var _ | Logic.Con _ -> false
  | Logic.App (t1, t2, _) -> has_ite t1 || has_ite t2
  | Logic.Bin (_, _, _, t, _) | Logic.TyApp (t, _, _) | Logic.TyLam (_, t, _)
    ->
      has_ite t
  | Logic.Let (_, _, t1, t2, _) -> has_ite t1 || has_ite t2

let notes_str notes =
  String.concat ~sep:" | " @@ List.map notes ~f:(fun (k, what) ->
      Ident.name_of_tvar k ^ ": " ^ what)

let case_guarded name (copies, pfwcsp) =
  match MuStrat.Solver.SkolemTerms.solve ~origin_of pfwcsp with
  | exception MuStrat.Solver.SkolemTerms.Shape_mismatch reason ->
      fail (sprintf "%s: no solution (%s)" name reason)
  | sol, _, notes -> (
      if valid pfwcsp sol then pass (name ^ ": the solution is valid")
      else fail (name ^ ": the solution is not valid");
      let fns = List.map copies ~f:(Map.Poly.find_exn sol) in
      let fn = List.hd_exn fns in
      if List.for_all fns ~f:(fun f -> Stdlib.(f = fn)) && has_ite fn then
        pass
          (sprintf "%s: one guarded function for every copy  (%s)  [%s]" name
             (Logic.ExtTerm.str_of fn) (notes_str notes))
      else
        fail
          (sprintf "%s: the copies are not one guarded function  [%s]" name
             (notes_str notes));
      (* without the guard: each copy's own ungrouped function, for all *)
      match MuStrat.Solver.SkolemTerms.solve pfwcsp with
      | exception MuStrat.Solver.SkolemTerms.Shape_mismatch reason ->
          fail (sprintf "%s: no ungrouped solution (%s)" name reason)
      | ungrouped, _, _ ->
          if
            List.exists copies ~f:(fun c ->
                let f = Map.Poly.find_exn ungrouped c in
                valid pfwcsp
                  (List.fold copies ~init:ungrouped ~f:(fun s c' ->
                       Map.Poly.set s ~key:c' ~data:f)))
          then fail (name ^ ": one copy's own term already serves every copy")
          else pass (name ^ ": no single selected term serves every copy"))

let case_refused name ~reason (copies, pfwcsp) =
  match MuStrat.Solver.SkolemTerms.solve ~origin_of pfwcsp with
  | exception MuStrat.Solver.SkolemTerms.Shape_mismatch r ->
      fail (sprintf "%s: no solution (%s)" name r)
  | sol, _, notes ->
      if valid pfwcsp sol then pass (name ^ ": the solution is valid")
      else fail (name ^ ": the solution is not valid");
      let fns = List.map copies ~f:(Map.Poly.find_exn sol) in
      if List.exists fns ~f:has_ite then
        fail (name ^ ": a guarded function was built where none can be")
      else pass (name ^ ": the copies keep their own functions");
      if
        List.exists notes ~f:(fun (_, what) ->
            String.is_substring what ~substring:reason)
      then pass (sprintf "%s: refused, [%s]" name (notes_str notes))
      else
        fail
          (sprintf "%s: expected the reason \"%s\", got [%s]" name reason
             (notes_str notes))

(* the value the function [fn] of one real key takes at [point], when a
   Z3 validity query shows [fn(point, y) <=> y = v] for one of [candidates] *)
let value_at fn point candidates =
  let y = tv "y_probe" in
  let app =
    Logic.Term.beta_reduction
    @@ Logic.Term.mk_apps fn
         (List.map point ~f:(fun q ->
              Logic.ExtTerm.of_old_term (T_real.mk_real (Q.of_string q)))
         @ [ Logic.Term.mk_var y ])
  in
  let phi =
    Logic.ExtTerm.to_old_fml Map.Poly.empty
      (Map.Poly.singleton y Logic.RealTerm.SReal)
      app
  in
  List.find candidates ~f:(fun v ->
      match
        Z3Smt.Z3interface.check_valid ~timeout:(Some 5000) ~id:None
          (LogicOld.get_fenv ())
          (Formula.mk_iff phi
             (Formula.eq
                (Term.mk_var y T_real.SReal)
                (T_real.mk_real (Q.of_string v))))
      with
      | `Valid -> true
      | _ -> false)

(* The bound-preferring selection ([prefer_bound]) on one copy of one key whose
   result the formula confines to an interval: without the flag the published
   selection's value, with it an end of the interval, and both solutions
   valid.  [default] and [ends] are the values allowed for each. *)
let case_bound name ~default ~ends pfwcsp =
  let k = tv "K$1" in
  let report_lines = ref [] in
  match
    ( MuStrat.Solver.SkolemTerms.solve pfwcsp,
      MuStrat.Solver.SkolemTerms.solve ~prefer_bound:true
        ~report:(fun l -> report_lines := l :: !report_lines)
        pfwcsp )
  with
  | exception MuStrat.Solver.SkolemTerms.Shape_mismatch reason ->
      fail (sprintf "%s: no solution (%s)" name reason)
  | (plain, _, _), (bounded, _, _) ->
      let lines = String.concat ~sep:"; " (List.rev !report_lines) in
      if valid pfwcsp plain && valid pfwcsp bounded then
        pass (name ^ ": both solutions valid")
      else fail (name ^ ": a solution is not valid");
      (match value_at (Map.Poly.find_exn plain k) [ "2" ] default with
      | Some v -> pass (sprintf "%s: without the flag, %s" name v)
      | None ->
          fail
            (sprintf "%s: without the flag, not one of %s (%s)" name
               (String.concat ~sep:", " default)
               (Logic.ExtTerm.str_of (Map.Poly.find_exn plain k))));
      match value_at (Map.Poly.find_exn bounded k) [ "2" ] ends with
      | Some v -> pass (sprintf "%s: with the flag, the end %s  [%s]" name v lines)
      | None ->
          fail
            (sprintf "%s: with the flag, not an end (%s)  [%s]" name
               (Logic.ExtTerm.str_of (Map.Poly.find_exn bounded k))
               lines)

(* A bound pass whose solution fails the check must leave the published
   selection's solution unchanged.  Within this shape a contract-keeping
   candidate cannot fail the validity query except by a Z3 non-answer, so the
   failure is injected: a check that refuses any solution differing from the
   one without the flag. *)
let case_bound_fallback name pfwcsp =
  let k = tv "K$1" in
  let report_lines = ref [] in
  match MuStrat.Solver.SkolemTerms.solve pfwcsp with
  | exception MuStrat.Solver.SkolemTerms.Shape_mismatch reason ->
      fail (sprintf "%s: no solution (%s)" name reason)
  | plain, _, _ -> (
      (* the functions carry fresh parameter names, so they are compared by
         their value at the copy's point, which the case fixes at 2 *)
      let same_as_plain sol =
        match value_at (Map.Poly.find_exn plain k) [ "2" ] [ "1/5"; "-1/5" ] with
        | Some v -> Option.is_some (value_at (Map.Poly.find_exn sol k) [ "2" ] [ v ])
        | None -> false
      in
      match
        MuStrat.Solver.SkolemTerms.solve ~prefer_bound:true
          ~report:(fun l -> report_lines := l :: !report_lines)
          ~check:same_as_plain pfwcsp
      with
      | exception MuStrat.Solver.SkolemTerms.Shape_mismatch reason ->
          fail (sprintf "%s: no solution with the flag (%s)" name reason)
      | sol, _, _ ->
          let lines = List.rev !report_lines in
          if same_as_plain sol && valid pfwcsp sol
          then
            pass
              (sprintf "%s: the published selection's solution  [%s]" name
                 (String.concat ~sep:"; " lines))
          else fail (name ^ ": the fallback is not the flag-off solution");
          if
            List.exists lines ~f:(String.is_substring ~substring:"near-bound pass not")
            && List.exists lines ~f:(String.is_substring ~substring:"far-bound pass not")
            && List.exists lines ~f:(String.is_substring ~substring:"neither")
          then pass (name ^ ": both bound passes tried and refused")
          else fail (name ^ ": the bound passes were not both tried"))

(* Two copies of one key with the flag and the guards: each copy's value at
   its own point must be an end of its interval, and the solution valid; where
   the two copies got different ends, one guarded function serves both. *)
let case_bound_guarded name ~ends1 ~ends2 ~must_guard pfwcsp =
  match
    MuStrat.Solver.SkolemTerms.solve ~origin_of ~prefer_bound:true pfwcsp
  with
  | exception MuStrat.Solver.SkolemTerms.Shape_mismatch reason ->
      fail (sprintf "%s: no solution (%s)" name reason)
  | sol, _, notes -> (
      if valid pfwcsp sol then pass (name ^ ": the solution is valid")
      else fail (name ^ ": the solution is not valid");
      let f1 = Map.Poly.find_exn sol (tv "K$1")
      and f2 = Map.Poly.find_exn sol (tv "K$2") in
      match (value_at f1 [ "2" ] ends1, value_at f2 [ "-2" ] ends2) with
      | Some v1, Some v2 ->
          let one = Stdlib.( = ) f1 f2 in
          if must_guard && not (one && has_ite f1) then
            fail (sprintf "%s: no guarded function [%s]" name (notes_str notes))
          else if String.equal v1 v2 || (one && has_ite f1) then
            pass
              (sprintf "%s: ends %s at 2 and %s at -2%s  [%s]" name v1 v2
                 (if String.equal v1 v2 then "" else ", one guarded function")
                 (notes_str notes))
          else
            fail
              (sprintf "%s: different ends and no guarded function [%s]" name
                 (notes_str notes))
      | _ -> fail (name ^ ": a copy's value is not an end of its interval"))

let rvar s = Term.mk_var (tv s) T_real.SReal
let ivar s = Term.mk_var (tv s) T_int.SInt
let real q = T_real.mk_real (Q.of_string q)
let int n = T_int.mk_int (Z.of_int n)
let req x q = Formula.eq (rvar x) (real q)
let ieq x n = Formula.eq (ivar x) (int n)

let () =
  let sreal = Logic.RealTerm.SReal and sint = Logic.IntTerm.SInt in
  (* the move is 13/10 at 2 and 3, -13/10 at -2: no constant, and no affine
     term through the three points, serves all three copies; [x >= 0] does *)
  case_guarded "LRA, three copies, a threshold guard"
    (problem ~sort:sreal
       ~vars:[ "x1"; "r1"; "x2"; "r2"; "x3"; "r3" ]
       ~phi:
         (Formula.and_of
            [
              req "x1" "2"; req "r1" "13/10"; req "x2" "3"; req "r2" "13/10";
              req "x3" "-2"; req "r3" "-13/10";
            ])
       ~arity:1
       ~copies:
         [
           ([ rvar "x1" ], rvar "r1");
           ([ rvar "x2" ], rvar "r2");
           ([ rvar "x3" ], rvar "r3");
         ]);
  (* 5 at (0,1) and (1,2), -5 at (1,0) and (2,1): no threshold on one
     coordinate separates them, [y - x > 0] does; four points with two values
     on two lines admit no affine term either *)
  case_guarded "LIA, four copies over two parameters, a linear guard"
    (problem ~sort:sint
       ~vars:
         [ "a1"; "b1"; "r1"; "a2"; "b2"; "r2"; "a3"; "b3"; "r3"; "a4"; "b4"; "r4" ]
       ~phi:
         (Formula.and_of
            [
              ieq "a1" 0; ieq "b1" 1; ieq "r1" 5;
              ieq "a2" 1; ieq "b2" 2; ieq "r2" 5;
              ieq "a3" 1; ieq "b3" 0; ieq "r3" (-5);
              ieq "a4" 2; ieq "b4" 1; ieq "r4" (-5);
            ])
       ~arity:2
       ~copies:
         [
           ([ ivar "a1"; ivar "b1" ], ivar "r1");
           ([ ivar "a2"; ivar "b2" ], ivar "r2");
           ([ ivar "a3"; ivar "b3" ], ivar "r3");
           ([ ivar "a4"; ivar "b4" ], ivar "r4");
         ]);
  (* two copies at one point with different values: no guard over the key's
     parameter can tell them apart *)
  case_refused "LRA, two copies at one point" ~reason:"one argument point"
    (problem ~sort:sreal ~vars:[ "x1"; "r1"; "x2"; "r2" ]
       ~phi:
         (Formula.and_of
            [ req "x1" "0"; req "r1" "5"; req "x2" "0"; req "r2" "-5" ])
       ~arity:1
       ~copies:[ ([ rvar "x1" ], rvar "r1"); ([ rvar "x2" ], rvar "r2") ]);
  (* nullary copies with different values: nothing to separate on *)
  case_refused "LIA, nullary copies" ~reason:"one argument point"
    (problem ~sort:sint ~vars:[ "r1"; "r2" ]
       ~phi:(Formula.and_of [ ieq "r1" 1; ieq "r2" 2 ])
       ~arity:0
       ~copies:[ ([], ivar "r1"); ([], ivar "r2") ]);
  (* The bound-preferring selection.  A closed interval: the published
     selection takes the bound nearer Z3's model (admissible, the interval
     being closed), the midpoint 0 only where no two bounds are read, and the
     flag takes a bound. *)
  let in_closed r =
    Formula.and_of
      [ Formula.leq (real "-3/10") (rvar r); Formula.leq (rvar r) (real "3/10") ]
  in
  let in_open r =
    Formula.and_of
      [ Formula.lt (real "-3/10") (rvar r); Formula.lt (rvar r) (real "3/10") ]
  in
  let one_copy phi =
    problem ~sort:sreal ~vars:[ "x1"; "r1" ]
      ~phi:(Formula.and_of [ req "x1" "2"; phi ])
      ~arity:1
      ~copies:[ ([ rvar "x1" ], rvar "r1") ]
    |> snd
  in
  case_bound "LRA, a closed interval" ~default:[ "0"; "3/10"; "-3/10" ]
    ~ends:[ "3/10"; "-3/10" ]
    (one_copy (in_closed "r1"));
  (* An open interval: the bound is not admissible, so the flag's end is the
     point 7/8 of the way to it; the published selection moves the nearer
     bound inside by 1/2, the simplest unit fraction below the width 3/5. *)
  case_bound "LRA, an open interval" ~default:[ "1/5"; "-1/5" ]
    ~ends:[ "9/40"; "-9/40" ]
    (one_copy (in_open "r1"));
  case_bound_fallback "LRA, both bound passes refused"
    (one_copy (in_open "r1"));
  case_bound_guarded "LRA, two copies with the flag and guards"
    ~ends1:[ "3/10"; "-3/10" ] ~ends2:[ "3/10"; "-3/10" ] ~must_guard:false
    (snd
    @@ problem ~sort:sreal ~vars:[ "x1"; "r1"; "x2"; "r2" ]
         ~phi:
           (Formula.and_of
              [ req "x1" "2"; in_closed "r1"; req "x2" "-2"; in_closed "r2" ])
         ~arity:1
         ~copies:[ ([ rvar "x1" ], rvar "r1"); ([ rvar "x2" ], rvar "r2") ]);
  (* intervals on opposite sides of 0: whichever end each copy takes, the two
     values differ, so the guards must combine two bound ends *)
  let between r lo hi =
    Formula.and_of
      [ Formula.leq (real lo) (rvar r); Formula.leq (rvar r) (real hi) ]
  in
  case_bound_guarded "LRA, two copies at ends on opposite sides, guarded"
    ~ends1:[ "1/10"; "3/10" ] ~ends2:[ "-3/10"; "-1/10" ] ~must_guard:true
    (snd
    @@ problem ~sort:sreal ~vars:[ "x1"; "r1"; "x2"; "r2" ]
         ~phi:
           (Formula.and_of
              [
                req "x1" "2"; between "r1" "1/10" "3/10"; req "x2" "-2";
                between "r2" "-3/10" "-1/10";
              ])
         ~arity:1
         ~copies:[ ([ rvar "x1" ], rvar "r1"); ([ rvar "x2" ], rvar "r2") ]);
  printf "%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
