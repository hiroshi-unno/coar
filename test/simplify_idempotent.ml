(* Two properties of [Evaluator.simplify] on random formulas over integers,
   Booleans, sequences, arrays (with array literals), a record and an option
   datatype, a tuple, conditionals, [Case], lets and quantifiers.

   1. Exactness of [simplify_skip_simplified].  A conditional lifted out of an
      application ([f (ite c a b)] to [ite c (f a) (f b)]) is simplified again as
      a whole, its already simplified parts included; the switch simplifies
      only the nodes the lift built.  Every formula is simplified with the
      switch off and on, every fresh-name counter restored before each, and the
      two results and the counters after them must be equal.

   2. Idempotence, which is the premise of the switch, measured rather than
      assumed.  For [s = simplify phi], is [simplify s = s]?  Each failure is
      classified: equal once printed (a difference only in term annotations),
      equal once fresh names are numbered by first occurrence, equivalent by Z3,
      different by Z3, or undecided.  And with [skip_simplified_probe] on, every
      part a lift hands over is re-simplified and compared with itself: those
      are exactly the terms the switch takes as they are.

   Build and run with
     dune build test/simplify_idempotent.exe && ./_build/default/test/simplify_idempotent.exe [N] [SEED]
   Both properties are a census, not a pass/fail: [simplify] is not
   idempotent, so property 1 fails exactly where a lift hands over a part that
   a second pass rewrites.  On the default seed and 3000 formulas: 56 formulas
   whose second simplification differs (all Z3-equivalent) and 2 undecided,
   7 of 4750 lift parts not mapped to themselves, and 6 differences between
   the switch off and on, every one at such a part.  The causes seen: an [iff]
   or [xor] of Boolean constants left unfolded, a negated literal product, a
   constant array over a conditional from the finite array-literal expansion,
   and, at the formula level, rule outputs not simplified again
   ([is_none t] to [t = none] with [t] a conditional, comparisons reoriented,
   an equation with [true] turned around on each pass).

   With SIMPLIFY_NORMAL_FORMS=1 everything runs with
   [Evaluator.simplify_normal_forms] on, which makes each of those rule
   outputs its normal form; then every count of a difference is expected to
   be 0 (on the default seed: 3000 same, 0 of 4856 parts changed, 3000 ok). *)
open Core
open Ast
open Ast.LogicOld

let n_formulas =
  if Array.length (Sys.get_argv ()) > 1 then Int.of_string (Sys.get_argv ()).(1)
  else 3000

let seed =
  if Array.length (Sys.get_argv ()) > 2 then Int.of_string (Sys.get_argv ()).(2)
  else 20261007

(* SIMPLIFY_NORMAL_FORMS=1 runs everything with [Evaluator.simplify_normal_forms]
   on; NONIDEM_MAX bounds the second-pass differences printed (default 12) *)
let normal_forms =
  match Sys.getenv "SIMPLIFY_NORMAL_FORMS" with
  | Some ("1" | "true") -> true
  | _ -> false

let nonidem_max =
  Option.value_map (Sys.getenv "NONIDEM_MAX") ~default:12 ~f:Int.of_string

let rng = Random.State.make [| seed |]
let pick l = List.nth_exn l (Random.State.int rng (List.length l))
let chance p = Float.(Random.State.float rng 1.0 < p)

(* the sorts *)
let sint = T_int.SInt
let sbool = T_bool.SBool
let sseq = T_seq.mk_seq_sort sint
let sarr = T_array.SArray (sint, sint)

let pair_dt =
  let dt = Datatype.make "P2" [ Datatype.mk_dt "P2" [] ] Datatype.FDt in
  Datatype.add_cons dt
    (Datatype.mk_cons "p2"
       ~sels:[ Datatype.mk_sel "p2_0" sint; Datatype.mk_sel "p2_1" sint ])

let opt_dt =
  let dt = Datatype.make "Opt" [ Datatype.mk_dt "Opt" [] ] Datatype.FDt in
  let dt = Datatype.add_cons dt (Datatype.mk_cons "none" ~sels:[]) in
  Datatype.add_cons dt
    (Datatype.mk_cons "some" ~sels:[ Datatype.mk_sel "some_0" sint ])

let spair = T_dt.SDT pair_dt
let sopt = T_dt.SDT opt_dt
let stup = T_tuple.STuple [ sint; sint ]

type srt = I | B | S | A | P | O | U

let sort_of = function
  | I -> sint
  | B -> sbool
  | S -> sseq
  | A -> sarr
  | P -> spair
  | O -> sopt
  | U -> stup

let var name s = Term.mk_var (Ident.Tvar name) (sort_of s)
let free = function
  | I -> [ "x0"; "x1"; "x2" ]
  | B -> [ "b0"; "b1" ]
  | S -> [ "s0"; "s1" ]
  | A -> [ "a0"; "a1" ]
  | P -> [ "p0" ]
  | O -> [ "o0" ]
  | U -> [ "t0" ]

let int n = T_int.mk_int (Z.of_int n)
let bound_count = ref 0

let fresh_bound () =
  incr bound_count;
  sprintf "q%d" !bound_count

(* [scope]: the integer variables bound around the current position *)
let rec term ~scope d s =
  let leaf () =
    match s with
    | I ->
        if (not (List.is_empty scope)) && chance 0.4 then
          Term.mk_var (Ident.Tvar (pick scope)) sint
        else if chance 0.5 then var (pick (free I)) I
        else int (Random.State.int rng 6 - 2)
    | B -> if chance 0.5 then var (pick (free B)) B else T_bool.make (chance 0.5)
    | S ->
        if chance 0.6 then var (pick (free S)) S
        else if chance 0.5 then T_seq.mk_empty sint
        else T_seq.mk_unit sint (int (Random.State.int rng 4))
    | A ->
        if chance 0.7 then var (pick (free A)) A
        else T_array.mk_const_array sint sint (int (Random.State.int rng 3))
    | P -> var (pick (free P)) P
    | O -> if chance 0.5 then var (pick (free O)) O else T_dt.mk_cons opt_dt "none" []
    | U -> var (pick (free U)) U
  in
  if d <= 0 then leaf ()
  else
    let sub = term ~scope (d - 1) in
    let ite () =
      T_bool.mk_if_then_else (T_bool.of_formula (formula ~scope (d - 1))) (sub s) (sub s)
    in
    if chance 0.2 then leaf ()
    else if chance 0.3 then ite ()
    else
      match s with
      | I ->
          pick
            [
              (fun () -> T_int.mk_add (sub I) (sub I));
              (fun () -> T_int.mk_sub (sub I) (sub I));
              (fun () -> T_int.mk_mul (int (Random.State.int rng 3 + 1)) (sub I));
              (fun () -> T_int.mk_neg (sub I));
              (fun () -> T_int.mk_div Value.Euclidean (sub I) (sub I));
              (fun () -> T_int.mk_rem Value.Euclidean (sub I) (sub I));
              (fun () -> T_int.mk_abs (sub I));
              (fun () -> T_seq.mk_len sint (sub S));
              (fun () -> T_seq.mk_nth sint (sub S) (sub I));
              (fun () -> T_array.mk_select sint sint (sub A) (sub I));
              (fun () -> T_dt.mk_sel pair_dt "p2_0" (sub P));
              (fun () -> T_dt.mk_sel opt_dt "some_0" (sub O));
              (fun () -> T_tuple.mk_tuple_sel [ sint; sint ] (sub U) 1);
              (fun () ->
                T_int.mk_case 2 (sub I) [ sub I; sub I ]);
              (fun () ->
                let x = fresh_bound () in
                Term.mk_let_term (Ident.Tvar x) sint (sub I)
                  (term ~scope:(x :: scope) (d - 1) I));
            ]
            ()
      | B -> T_bool.of_formula (formula ~scope (d - 1))
      | S ->
          pick
            [
              (fun () -> T_seq.mk_concat sint (sub S) (sub S));
              (fun () -> T_seq.mk_unit sint (sub I));
              (fun () -> T_seq.mk_extract sint (sub S) (sub I) (sub I));
              (fun () -> T_seq.mk_store sint (sub S) (sub I) (sub I));
            ]
            ()
      | A ->
          pick
            [
              (fun () -> T_array.mk_store sint sint (sub A) (sub I) (sub I));
              (fun () ->
                (* an array literal, sometimes guarded by a concrete range so
                   that the finite expansion applies *)
                let x = fresh_bound () in
                let xv = Term.mk_var (Ident.Tvar x) sint in
                let scope' = x :: scope in
                let body =
                  if chance 0.5 then
                    T_bool.mk_if_then_else
                      (T_bool.of_formula
                         (Formula.and_of
                            [ Formula.leq (int 0) xv; Formula.lt xv (int (Random.State.int rng 4)) ]))
                      (term ~scope:scope' (d - 1) I)
                      (term ~scope (d - 1) I)
                  else term ~scope:scope' (d - 1) I
                in
                T_array.mk_lambda (Ident.Tvar x, sint) sint body);
            ]
            ()
      | P -> T_dt.mk_cons pair_dt "p2" [ sub I; sub I ]
      | O -> T_dt.mk_cons opt_dt "some" [ sub I ]
      | U -> T_tuple.mk_tuple_cons [ sint; sint ] [ sub I; sub I ]

and formula ~scope d =
  let tm = term ~scope (max 0 (d - 1)) in
  let atom () =
    pick
      [
        (fun () -> Formula.leq (tm I) (tm I));
        (fun () -> Formula.lt (tm I) (tm I));
        (fun () -> Formula.eq (tm I) (tm I));
        (fun () -> Formula.neq (tm I) (tm I));
        (fun () ->
          let s = pick [ S; A; P; O; U; B ] in
          if chance 0.5 then Formula.eq (tm s) (tm s) else Formula.neq (tm s) (tm s));
        (fun () ->
          Formula.mk_atom (T_dt.mk_is_cons opt_dt (if chance 0.5 then "some" else "none") (tm O)));
        (fun () -> Formula.of_bool_term (tm B));
      ]
      ()
  in
  if d <= 0 then atom ()
  else
    let sub () = formula ~scope (d - 1) in
    pick
      [
        atom; atom; atom;
        (fun () -> Formula.mk_and (sub ()) (sub ()));
        (fun () -> Formula.mk_or (sub ()) (sub ()));
        (fun () -> Formula.mk_neg (sub ()));
        (fun () -> Formula.mk_imply (sub ()) (sub ()));
        (fun () -> Formula.mk_iff (sub ()) (sub ()));
        (fun () ->
          let x = fresh_bound () in
          let body = formula ~scope:(x :: scope) (d - 1) in
          if chance 0.5 then Formula.mk_forall [ (Ident.Tvar x, sint) ] body
          else Formula.mk_exists [ (Ident.Tvar x, sint) ] body);
      ]
      ()

let counters =
  Ident.
    [ tvar_count; dontcare_count; dummy_tvar_count; svar_count; evar_count;
      rvar_count; pvar_count; parameter_cout; head_arg_count ]

let snapshot () = List.map counters ~f:Atomic.get
let restore saved = List.iter2_exn counters saved ~f:Atomic.set

(* fresh names (#tvar12, #dummy3, ...) renumbered by first occurrence *)
let canon_fresh s =
  let tbl = Hashtbl.create (module String) in
  Str.global_substitute (Str.regexp "#[a-z_]+[0-9]+")
    (fun s ->
      let m = Str.matched_string s in
      let k =
        Hashtbl.find_or_add tbl m ~default:(fun () -> Hashtbl.length tbl)
      in
      sprintf "#F%d" k)
    s

let run f = try Ok (f ()) with exn_ -> Error (Exn.to_string exn_)

let () =
  Atomic.set Evaluator.simplify_normal_forms normal_forms;
  printf "simplify_normal_forms: %b\n" normal_forms;
  update_dtenv @@ DTEnv.update_dt (get_dtenv ()) pair_dt;
  update_dtenv @@ DTEnv.update_dt (get_dtenv ()) opt_dt;
  let ok = ref 0 and bad = ref 0 and both_raise = ref 0 in
  let idem_same = ref 0 and idem_printed = ref 0 and idem_fresh = ref 0 in
  let idem_z3eq = ref 0 and idem_z3diff = ref 0 and idem_undec = ref 0 in
  let examples = ref [] in
  let changed_by_simplify = ref 0 in
  for k = 1 to n_formulas do
    let d = 2 + (k mod 3) in
    let phi = formula ~scope:[] d in
    let saved = snapshot () in
    (* property 1 *)
    Atomic.set Evaluator.simplify_skip_simplified false;
    let r_off = run (fun () -> Evaluator.simplify phi) in
    let c_off = snapshot () in
    restore saved;
    Atomic.set Evaluator.simplify_skip_simplified true;
    let r_on = run (fun () -> Evaluator.simplify phi) in
    let c_on = snapshot () in
    Atomic.set Evaluator.simplify_skip_simplified false;
    restore saved;
    (match (r_off, r_on) with
    | Ok a, Ok b when Stdlib.( = ) a b && Stdlib.( = ) c_off c_on -> incr ok
    | Error a, Error b when String.equal a b -> incr both_raise
    | _ ->
        incr bad;
        printf "VIOLATION %d: %s\n  off: %s\n  on:  %s\n%!" k (Formula.str_of phi)
          (match r_off with Ok f -> Formula.str_of f | Error e -> "raised " ^ e)
          (match r_on with Ok f -> Formula.str_of f | Error e -> "raised " ^ e));
    (* property 2, on the switch-off result *)
    (match r_off with
    | Error _ -> ()
    | Ok s1 -> (
        if not (Stdlib.( = ) s1 phi) then incr changed_by_simplify;
        match run (fun () -> Evaluator.simplify s1) with
        | Error _ -> ()
        | Ok s2 ->
            if Stdlib.( = ) s1 s2 then incr idem_same
            else
              let p1 = Formula.str_of s1 and p2 = Formula.str_of s2 in
              if String.equal p1 p2 then incr idem_printed
              else if String.equal (canon_fresh p1) (canon_fresh p2) then
                incr idem_fresh
              else (
                (match
                   Z3Smt.Z3interface.check_sat ~timeout:(Some 5000) ~id:None
                     Map.Poly.empty
                     [ Formula.mk_neg (Formula.mk_iff s1 s2) ]
                 with
                | `Unsat -> incr idem_z3eq
                | `Sat _ -> incr idem_z3diff
                | _ -> incr idem_undec
                | exception _ -> incr idem_undec);
                if List.length !examples < nonidem_max then
                  examples := (k, p1, p2) :: !examples)));
    restore saved;
    (* the probe: every part a lift hands over, re-simplified *)
    Atomic.set Evaluator.skip_simplified_probe true;
    ignore (run (fun () -> Evaluator.simplify phi));
    Atomic.set Evaluator.skip_simplified_probe false;
    restore saved
  done;
  printf "formulas: %d (changed by simplify: %d)\n" n_formulas !changed_by_simplify;
  printf
    "idempotence of simplify: same %d, equal once printed %d, equal up to fresh \
     names %d, other: Z3-equivalent %d, Z3-different %d, undecided %d\n"
    !idem_same !idem_printed !idem_fresh !idem_z3eq !idem_z3diff !idem_undec;
  List.iter (List.rev !examples) ~f:(fun (k, p1, p2) ->
      printf "NONIDEM %d\n  once:  %s\n  twice: %s\n" k p1 p2);
  printf "lift parts probed: %d, not mapped to themselves: %d\n"
    (Atomic.get Evaluator.probe_parts_checked)
    (Atomic.get Evaluator.probe_parts_changed);
  let printed_eq = ref 0 and fresh_eq = ref 0 in
  List.iter !Evaluator.probe_examples ~f:(fun (p, p') ->
      let a = Term.str_of p and b = Term.str_of p' in
      if String.equal a b then incr printed_eq
      else if String.equal (canon_fresh a) (canon_fresh b) then incr fresh_eq);
  printf "  of the first %d recorded: equal once printed %d, up to fresh names %d\n"
    (List.length !Evaluator.probe_examples) !printed_eq !fresh_eq;
  List.iteri (List.rev !Evaluator.probe_examples) ~f:(fun i (p, p') ->
      if i < 12 then
        printf "PART\n  part:          %s\n  re-simplified: %s\n" (Term.str_of p)
          (Term.str_of p'));
  printf "exactness of simplify_skip_simplified: %d ok, %d violations (%d raised alike)\n"
    !ok !bad !both_raise
