(* Does the array-plus-length translation of a sequence formula keep its
 * contract?
 *
 * [Ast.SeqAsArray.translate] claims that a formula whose sequence terms are
 * variables, reads, lengths, writes, [seq.empty], [seq.unit], [ite] and
 * [seq.++], and
 * whose every read is range-guarded, is equisatisfiable with its translation
 * over an array and a length per sequence, and that a model of the
 * translation reads back to one of the input.  What is checked:
 *   - on small formulas in the fragment, the translation is made, and wherever
 *     Z3 decides the untranslated validity question the translated one gives
 *     the same answer; the translated one must be decided on every formula here;
 *   - the frame fact of a write and the read-over-write lemma, which Z3
 *     4.15.2 leaves undecided as sequences (the write expands into extraction
 *     and concatenation), are proved valid as arrays; their invalid variants
 *     are refuted, and the countermodel read back is checked against the
 *     untranslated formula with every sequence fixed to the value read back;
 *   - a satisfiable query's model reads back to the expected words;
 *   - a concatenation is translated through a read function: its length,
 *     reads on either side, a store into it and an equality of two
 *     concatenations are proved, a read of the wrong operand is refuted, and
 *     a countermodel that needs a sequence of length 2^64 - 2 is found;
 *   - formulas outside the fragment -- an unguarded read (the
 *     one whose image would be satisfiable although the formula is not), a
 *     quantifier over sequences, a formula with no sequence -- are refused and
 *     asked untranslated by [check_valid_seq_as_array].
 *
 * No benchmark states these as single queries: they are what a zero-unknown
 * verdict or the witness checker asks, so they are built here.
 *
 * Build and run with
 *   dune build test/seq_as_array.exe && ./_build/default/test/seq_as_array.exe *)

open Core
open Ast
open Ast.LogicOld
module Zi = Z3Smt.Z3interface

let ok = ref 0
let bad = ref 0
let info = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let note fmt =
  ksprintf
    (fun s ->
      incr info;
      printf "info %s\n" s)
    fmt

let si = T_seq.SSeq T_int.SInt
let var n srt = Term.mk_var (Ident.Tvar n) srt
let int n = T_int.mk_int (Z.of_int n)
let nth = T_seq.mk_nth T_int.SInt
let len = T_seq.mk_len T_int.SInt
let store = T_seq.mk_store T_int.SInt
let s = var "s" si
let t = var "t" si
let i = var "i" T_int.SInt
let j = var "j" T_int.SInt
let k = var "k" T_int.SInt
let e = var "e" T_int.SInt
let fenv () = get_fenv ()

let in_range x q =
  Formula.and_of [ Formula.leq (int 0) x; Formula.lt x (len q) ]

(* The read-back of a two-cell candidate over W(s, i, t), as the witness
   checker receives it (the same shape the validator's own test builds). *)
let cand s i t =
  let j1 = var "j1" T_int.SInt and j2 = var "j2" T_int.SInt in
  let out j q =
    Formula.mk_and
      (Formula.neq j (int (-1)))
      (Formula.mk_or (Formula.geq j (len q)) (Formula.lt j (int 0)))
  in
  let cell j dflt f =
    Formula.eq (T_bool.mk_true ())
      (T_bool.ifte
         (Formula.eq j (int (-1)))
         (T_bool.of_formula dflt) (T_bool.of_formula f))
  in
  Formula.mk_forall [ (Ident.Tvar "j1", T_int.SInt) ]
  @@ Formula.mk_or
       (Formula.mk_forall [ (Ident.Tvar "j2", T_int.SInt) ]
       @@ Formula.or_of
            [
              Formula.eq t (store s i (int 0));
              out j2 t;
              Formula.mk_and
                (cell j2 (Formula.mk_false ()) (Formula.gt (nth t j2) (int 0)))
                (cell j1 (Formula.geq i (int 0)) (Formula.geq i (nth s j1)));
            ])
       (out j1 s)

let verdict_of = function
  | `Valid -> `Valid
  | `Invalid _ -> `Invalid
  | _ -> `Undecided

let str_of_verdict = function
  | `Valid -> "valid"
  | `Invalid -> "invalid"
  | `Undecided -> "undecided"

(* The untranslated question, as the checker asks it. *)
let original phi =
  verdict_of
  @@ Zi.check_valid ~timeout:(Some 10000) ~fresh_solver:true ~id:None (fenv ())
       phi

(* The translated question, asked directly (no fallback to the original). *)
let entails hyps goal =
  match
    Zi.check_sat ~timeout:(Some 2000) ~id:None (fenv ())
      [ Formula.and_of (Formula.mk_neg goal :: List.map hyps ~f:snd) ]
  with
  | `Unsat -> true
  | _ -> false

let translated phi =
  match SeqAsArray.translate ~entails (Formula.negate phi) with
  | Error reason -> `Refused reason
  | Ok tr -> (
      match
        Zi.check_sat ~timeout:(Some 10000) ~fresh_solver:true ~id:None (fenv ())
          [ Formula.nnf_of tr.formula ]
      with
      | `Unsat -> `Verdict (`Valid, None)
      | `Sat m -> `Verdict (`Invalid, Some (tr, m))
      | _ -> `Verdict (`Undecided, None))

(* A countermodel read back onto the sequences, checked against the
   untranslated formula: with every variable fixed to its value the negation
   must not be unsatisfiable. *)
let countermodel_holds name phi (tr, m) =
  match SeqAsArray.read_back tr m with
  | None -> check (name ^ ": the countermodel reads back") false
  | Some m ->
      let sub =
        Map.Poly.of_alist_reduce ~f:(fun a _ -> a)
        @@ List.filter_map m ~f:(fun ((x, _), v) ->
            Option.map v ~f:(fun v -> (x, v)))
      in
      let fixed = Formula.subst sub (Formula.negate phi) in
      let r =
        Zi.check_sat ~timeout:(Some 10000) ~fresh_solver:true ~id:None (fenv ())
          [ Formula.nnf_of fixed ]
      in
      check
        (sprintf "%s: the read-back countermodel falsifies the formula (%s)"
           name
           (match r with
           | `Sat _ -> "sat"
           | `Unsat -> "UNSAT"
           | _ -> "undecided"))
        (match r with `Unsat -> false | _ -> true)

(* [expect]: the verdict the translated question must give.  [z3_undecided]:
   the untranslated question is known to be left undecided by Z3 (recorded, not
   required). *)
let agree ?(z3_undecided = false) name expect phi =
  let o = original phi in
  (match translated phi with
  | `Refused reason ->
      check (sprintf "%s: translated (refused: %s)" name reason) false
  | `Verdict (v, cm) -> (
      check
        (sprintf "%s: translated answer %s, expected %s" name (str_of_verdict v)
           (str_of_verdict expect))
        Stdlib.(v = expect);
      (match o with
      | `Undecided ->
          note "%s: Z3 leaves the untranslated question undecided%s" name
            (if z3_undecided then " (as recorded)" else "")
      | o ->
          check
            (sprintf "%s: agrees with the untranslated answer (%s)" name
               (str_of_verdict o))
            Stdlib.(o = v));
      match cm with Some cm -> countermodel_holds name phi cm | None -> ()));
  (* the entry point: the same answer through the boundary *)
  let v =
    verdict_of
    @@ Zi.check_valid_seq_as_array ~timeout:(Some 10000) ~fresh_solver:true
         ~id:None (fenv ()) phi
  in
  check
    (sprintf "%s: check_valid_seq_as_array says %s" name (str_of_verdict v))
    Stdlib.(v = expect)

let refused name phi =
  match SeqAsArray.translate ~entails (Formula.negate phi) with
  | Error reason -> check (sprintf "%s: refused (%s)" name reason) true
  | Ok _ -> check (sprintf "%s: refused" name) false

let name_scope_checks () =
  let answer phi =
    match
      Zi.check_sat_base ~timeout:(Some 5000) ~fresh_solver:true ~id:None
        (FunEnv.mk_empty ()) [ phi ]
    with
    | `Sat _ -> `Sat
    | `Unsat -> `Unsat
    | _ -> `Undecided
  in
  let get label phi =
    match SeqAsArray.translate ~entails phi with
    | Ok tr -> Some tr
    | Error why ->
        check (label ^ ": translated (" ^ why ^ ")") false;
        None
  in
  let ss = Ident.Tvar "scope_seq" in
  let sv = Term.mk_var ss si in
  let occupied_length = Ident.Tvar "sql#scope_seq" in
  let value = Term.mk_var occupied_length T_int.SInt in
  let phi =
    Formula.and_of
      [
        Formula.eq (len sv) (T_int.mk_add value (int 1));
        Formula.eq value (int 0);
        in_range (int 0) sv;
        Formula.eq (nth sv (int 0)) (int 3);
      ]
  in
  check "sequence names: original length collision has a model"
    (Poly.equal (answer phi) `Sat);
  check "sequence names: old aliased length equations are inconsistent"
    (Poly.equal (answer (Formula.eq value (T_int.mk_add value (int 1)))) `Unsat);
  (match get "length collision" phi with
  | None -> ()
  | Some tr -> (
      check "sequence names: translated length collision stays satisfiable"
        (Poly.equal (answer tr.formula) `Sat);
      check "sequence names: fresh length avoids the original scalar"
        (List.for_all tr.bindings ~f:(fun b ->
             not (Ident.tvar_equal b.SeqAsArray.len_var occupied_length)));
      match
        Zi.check_sat_base ~timeout:(Some 5000) ~fresh_solver:true ~id:None
          (FunEnv.mk_empty ()) [ tr.formula ]
      with
      | `Sat model -> (
          match SeqAsArray.read_back tr model with
          | None -> check "sequence names: collision model reads back" false
          | Some model ->
              check "sequence names: readback retains original scalar"
                (List.exists model ~f:(fun ((x, _), term) ->
                     Ident.tvar_equal x occupied_length
                     && Option.exists term ~f:(fun t -> Poly.equal t (int 0))));
              let sub =
                Map.Poly.of_alist_reduce
                  ~f:(fun first _ -> first)
                  (List.filter_map model ~f:(fun ((x, _), term) ->
                       Option.map term ~f:(fun t -> (x, t))))
              in
              check "sequence names: readback satisfies the original"
                (Poly.equal
                   (answer (Formula.mk_neg (Formula.subst sub phi)))
                   `Unsat))
      | _ -> check "sequence names: model is available" false));
  let array_name = Ident.Tvar "sqa#scope_array_seq" in
  let array =
    Term.mk_var array_name (T_array.SArray (T_int.SInt, T_int.SInt))
  in
  let sq = var "scope_array_seq" si in
  let array_phi =
    Formula.and_of
      [
        Formula.eq (len sq) (int 1);
        in_range (int 0) sq;
        Formula.eq (nth sq (int 0)) (int 3);
        Formula.eq
          (T_array.mk_select T_int.SInt T_int.SInt array (int 0))
          (int 4);
      ]
  in
  check "sequence names: original array collision has a model"
    (Poly.equal (answer array_phi) `Sat);
  (match get "array collision" array_phi with
  | None -> ()
  | Some tr ->
      check "sequence names: translated array collision stays satisfiable"
        (Poly.equal (answer tr.formula) `Sat);
      check "sequence names: fresh array avoids original array"
        (List.for_all tr.bindings ~f:(fun b ->
             not (Ident.tvar_equal b.SeqAsArray.arr_var array_name))));
  let empty_name = Ident.Tvar "sqe#0" in
  let empty_array =
    Term.mk_var empty_name (T_array.SArray (T_int.SInt, T_int.SInt))
  in
  let empty_phi =
    Formula.and_of
      [
        Formula.eq (T_seq.mk_empty T_int.SInt) (T_seq.mk_empty T_int.SInt);
        Formula.eq
          (T_array.mk_select T_int.SInt T_int.SInt empty_array (int 0))
          (int 7);
      ]
  in
  (match get "empty collision" empty_phi with
  | None -> ()
  | Some tr -> (
      check "sequence names: empty backing array does not own original name"
        (not (Set.mem tr.own_vars empty_name));
      match
        Zi.check_sat_base ~timeout:(Some 5000) ~fresh_solver:true ~id:None
          (FunEnv.mk_empty ()) [ tr.formula ]
      with
      | `Sat model ->
          check "sequence names: empty readback retains original array"
            (Option.exists (SeqAsArray.read_back tr model) ~f:(fun model ->
                 List.exists model ~f:(fun ((x, _), _) ->
                     Ident.tvar_equal x empty_name)))
      | _ -> check "sequence names: empty case has a model" false));
  let scope = "#seq_equality_index_" in
  let free = Ident.Tvar (scope ^ "0") in
  let free_value = Term.mk_var free T_int.SInt in
  let eq =
    Formula.and_of
      [
        Formula.eq
          (T_seq.mk_unit T_int.SInt free_value)
          (T_seq.mk_unit T_int.SInt (int 0));
        Formula.eq free_value (int 1);
      ]
  in
  check "sequence names: unit equality with value one is unsatisfiable"
    (Poly.equal (answer eq) `Unsat);
  (match
     Ident.with_replayed_fresh_names ~scope (fun () -> get "index collision" eq)
   with
  | None -> ()
  | Some tr ->
      check "sequence names: equality-index collision stays unsatisfiable"
        (Poly.equal (answer tr.formula) `Unsat);
      check "sequence names: equality index avoids free value"
        (not
           (Set.exists (Formula.quantified_sort_env_of tr.formula)
              ~f:(fun (x, _) -> Ident.tvar_equal x free))));
  let old =
    Formula.and_of
      [
        Formula.eq free_value (int 1);
        Formula.mk_forall
          [ (free, T_int.SInt) ]
          (Formula.mk_imply
             (Formula.and_of
                [
                  Formula.geq free_value (int 0); Formula.lt free_value (int 1);
                ])
             (Formula.eq free_value (int 0)));
      ]
  in
  check "sequence names: old captured equality mutant is satisfiable"
    (Poly.equal (answer old) `Sat);
  let clean_seq = var "scope_clean_seq" si in
  (match get "ordinary names" (Formula.eq (len clean_seq) (int 0)) with
  | Some { bindings = [ b ]; _ } ->
      check "sequence names: ordinary preferred names retained"
        (Ident.tvar_equal b.arr_var (Ident.Tvar "sqa#scope_clean_seq")
        && Ident.tvar_equal b.len_var (Ident.Tvar "sql#scope_clean_seq"))
  | _ -> check "sequence names: ordinary single binding" false);
  let clean_eq =
    Formula.eq
      (T_seq.mk_unit T_int.SInt (var "scope_clean_value" T_int.SInt))
      (T_seq.mk_unit T_int.SInt (int 0))
  in
  (match
     Ident.with_replayed_fresh_names ~scope (fun () ->
         get "ordinary index" clean_eq)
   with
  | None -> ()
  | Some tr ->
      check "sequence names: ordinary first index draw retained"
        (Set.exists (Formula.quantified_sort_env_of tr.formula)
           ~f:(fun (x, _) -> Ident.tvar_equal x free)));
  check "sequence names: no-sequence refusal consumes no draw"
    (Ident.with_replayed_fresh_names ~scope (fun () ->
         let result = SeqAsArray.translate (Formula.eq (int 0) (int 0)) in
         Result.is_error result
         && Poly.equal (Ident.replay_position ()) (Some (scope, 0))))

let context_name_checks () =
  let seq = var "context_seq" si in
  let hidden = Ident.Tvar "sql#context_seq" in
  let fenv =
    Map.Poly.singleton hidden ([], T_int.SInt, int 0, false, Formula.mk_true ())
  in
  let phi =
    Formula.and_of
      [ Formula.eq (len seq) (int 1); Formula.eq (nth seq (int 0)) (int 7) ]
  in
  let sat = function `Sat _ -> true | _ -> false in
  let ask phi =
    Zi.check_sat ~timeout:(Some 5000) ~fresh_solver:true ~id:None fenv [ phi ]
  in
  check "context names: scalar definitions use ordinary equations"
    (Zi.supports_defining_equations fenv);
  check "context names: original query and unused definition are satisfiable"
    (sat (ask phi));
  (* The hazard needs a context whose hidden definition the query still
     reaches: [check_sat] leaves out a definition the query does not reach
     (acyclic, with a true property), and the query cannot spell the hidden
     name itself, since the translation avoids every name the query spells.
     So the hidden entry is reached through [alias], which the query
     applies. *)
  let alias = Ident.Tvar "context_alias" in
  let fenv_reached =
    Map.Poly.set fenv ~key:alias
      ~data:
        ( [],
          T_int.SInt,
          Term.mk_fvar_app hidden [] T_int.SInt [],
          false,
          Formula.mk_true () )
  in
  let phi_reached =
    Formula.and_of
      [ phi; Formula.geq (Term.mk_fvar_app alias [] T_int.SInt []) (int 0) ]
  in
  let ask_reached phi =
    Zi.check_sat ~timeout:(Some 5000) ~fresh_solver:true ~id:None fenv_reached
      [ phi ]
  in
  check "context names: reached hidden definition keeps the query satisfiable"
    (sat (ask_reached phi_reached));
  (match SeqAsArray.translate ~entails phi_reached with
  | Error _ -> check "context names: old boundary translated" false
  | Ok tr ->
      check "context names: missing context reservation produces false unsat"
        (match ask_reached tr.formula with `Unsat -> true | _ -> false));
  check "context names: public entry preserves a reached hidden definition"
    (sat
       (Zi.check_sat_seq_as_array ~timeout:(Some 5000) ~fresh_solver:true
          ~id:None fenv_reached [ phi_reached ]));
  check "context names: public sequence entry preserves satisfiability"
    (sat
       (Zi.check_sat_seq_as_array ~timeout:(Some 5000) ~fresh_solver:true
          ~id:None fenv [ phi ]));
  check "context names: public sequence entry also preserves unsat"
    (match
       Zi.check_sat_seq_as_array ~timeout:(Some 5000) ~fresh_solver:true
         ~id:None fenv
         [ Formula.and_of [ phi; Formula.eq (len seq) (int 0) ] ]
     with
    | `Unsat -> true
    | _ -> false);
  let reserved =
    Set.Poly.of_list
      [ hidden; Ident.Tvar "sql#context_seq#1"; Ident.Tvar "sqa#context_seq" ]
  in
  (match SeqAsArray.translate ~entails ~reserved phi with
  | Error _ -> check "context names: reserved translation exists" false
  | Ok tr ->
      check "context names: all externally reserved spellings are avoided"
        (Set.are_disjoint tr.own_vars reserved);
      check "context names: explicitly reserved translation is satisfiable"
        (sat (ask tr.formula)));
  let scope = "#context_no_seq_" in
  check "context names: reserved sequence-free refusal draws nothing"
    (Ident.with_replayed_fresh_names ~scope (fun () ->
         Result.is_error
           (SeqAsArray.translate ~reserved (Formula.eq (int 0) (int 0)))
         && Poly.equal (Ident.replay_position ()) (Some (scope, 0))))

let context_dependency_checks () =
  let source = Ident.Tvar "context_dep_seq" in
  let seq = Term.mk_var source si in
  let g = Ident.Tvar "context_dep_length" in
  let call = Term.mk_fvar_app g [] T_int.SInt [] in
  let environment value =
    Map.Poly.singleton g ([], T_int.SInt, len value, false, Formula.mk_true ())
  in
  let phi =
    Formula.and_of
      [
        Formula.eq call (int 0);
        Formula.eq (len seq) (int 1);
        Formula.eq (nth seq (int 0)) (int 7);
      ]
  in
  let ask fenv phi =
    Zi.check_sat ~timeout:(Some 5000) ~fresh_solver:true ~id:None fenv [ phi ]
  in
  let entry fenv phi =
    Zi.check_sat_seq_as_array ~timeout:(Some 5000) ~fresh_solver:true ~id:None
      fenv [ phi ]
  in
  let fenv = environment seq in
  check "context dependency: original cannot have length zero and one"
    (match ask fenv phi with `Unsat -> true | _ -> false);
  (match SeqAsArray.translate ~entails phi with
  | Error _ -> check "context dependency: image exists" false
  | Ok tr -> (
      match ask fenv tr.formula with
      | `Sat model ->
          check "context dependency: fresh image has a model" true;
          check "context dependency: old readback accepts that model"
            (Option.is_some (SeqAsArray.read_back tr model))
      | _ -> check "context dependency: fresh image has a model" false));
  check "context dependency: public entry preserves original unsat"
    (match entry fenv phi with `Unsat -> true | _ -> false);
  let unrelated = environment (var "context_dep_unrelated" si) in
  check "context dependency: unrelated sequence context remains satisfiable"
    (match entry unrelated phi with `Sat _ -> true | _ -> false);
  let impossible = Formula.and_of [ phi; Formula.eq (len seq) (int 0) ] in
  check "context dependency: directly inconsistent image stays unsat"
    (match entry fenv impossible with `Unsat -> true | _ -> false)

let readback_ownership_checks () =
  let source = var "readback_owned_s" si in
  let other = var "readback_unrelated_t" si in
  let phi =
    Formula.and_of
      [
        Formula.eq (len source) (int 1); Formula.eq (nth source (int 0)) (int 7);
      ]
  in
  match SeqAsArray.translate ~entails phi with
  | Error _ -> check "readback ownership: fragment translates" false
  | Ok tr -> (
      match
        Zi.check_sat_base ~timeout:(Some 5000) ~fresh_solver:true ~id:None
          (FunEnv.mk_empty ())
          [
            tr.formula;
            Formula.eq source (T_seq.mk_empty T_int.SInt);
            Formula.eq other (T_seq.mk_unit T_int.SInt (int 8));
          ]
      with
      | `Sat model ->
          let entries model =
            List.filter model ~f:(fun ((x, sort), _) ->
                Ident.tvar_equal x (Ident.Tvar "readback_owned_s")
                && Poly.equal sort si)
          in
          (match SeqAsArray.read_back tr model with
          | None ->
              check "readback ownership: extended native model reconstructs"
                false
          | Some restored ->
              check "readback ownership: exactly one source assignment"
                (List.length (entries restored) = 1);
              check
                "readback ownership: reconstructed source replaces obsolete \
                 value"
                (List.for_all (entries restored) ~f:(fun (_, value) ->
                     Option.exists value ~f:(fun value ->
                         Poly.equal value (T_seq.mk_unit T_int.SInt (int 7)))));
              check "readback ownership: unrelated source is retained"
                (List.exists restored ~f:(fun ((x, _), value) ->
                     Ident.tvar_equal x (Ident.Tvar "readback_unrelated_t")
                     && Option.exists value ~f:(fun value ->
                         Poly.equal value (T_seq.mk_unit T_int.SInt (int 8))))));
          let incomplete =
            List.filter model ~f:(fun ((x, _), _) ->
                not
                  (List.exists tr.bindings ~f:(fun b ->
                       Ident.tvar_equal x b.SeqAsArray.len_var)))
          in
          check "readback ownership: missing length omits obsolete source"
            (Option.exists (SeqAsArray.read_back tr incomplete)
               ~f:(fun restored -> List.is_empty (entries restored)))
      | _ ->
          check "readback ownership: translated extension is satisfiable" false)

let readback_typing_checks () =
  let same_sort left right =
    phys_equal left right
    || Sexp.equal
         (Datatype.structural_sort_key left)
         (Datatype.structural_sort_key right)
  in
  let same_key (x, sort) (y, other) =
    Ident.tvar_equal x y && same_sort sort other
  in
  let source_name = Ident.Tvar "readback_typing_source" in
  let source = Term.mk_var source_name si in
  let phi =
    Formula.and_of
      [
        Formula.eq (len source) (int 1);
        in_range (int 0) source;
        Formula.eq (nth source (int 0)) (int 7);
      ]
  in
  match SeqAsArray.translate ~entails phi with
  | Error why ->
      check ("readback typing: translated fragment (" ^ why ^ ")") false
  | Ok tr -> (
      match tr.bindings with
      | [ b ] -> (
          let int_array = T_array.SArray (T_int.SInt, T_int.SInt) in
          let bool_array = T_array.SArray (T_int.SInt, T_bool.SBool) in
          let arr_key = (b.arr_var, int_array) in
          let len_key = (b.len_var, T_int.SInt) in
          let bool_arr_key = (b.arr_var, bool_array) in
          let bool_scalar_key = (b.arr_var, T_bool.SBool) in
          let bool_length_key = (b.len_var, T_bool.SBool) in
          let keep_key =
            (Ident.Tvar "readback_typing_unrelated", T_bool.SBool)
          in
          let typed_var (x, sort) = Term.mk_var x sort in
          let extensions =
            [
              Formula.eq (typed_var bool_arr_key)
                (T_array.mk_const_array T_int.SInt T_bool.SBool
                   (T_bool.mk_false ()));
              Formula.eq (typed_var bool_scalar_key) (T_bool.mk_true ());
              Formula.eq (typed_var bool_length_key) (T_bool.mk_true ());
              Formula.eq (typed_var keep_key) (T_bool.mk_true ());
            ]
          in
          (* Decode the full native model before the public checker's
             query-model projection, which currently retains at most one
             sort per repeated name. *)
          let ctx = Z3.mk_context [ ("model", "true") ] in
          let encoded =
            Zi.of_formula ~id:None ctx [] [] (FunEnv.mk_empty ()) Set.Poly.empty
              (Formula.and_of (tr.formula :: extensions))
          in
          let solver = Z3.Solver.mk_solver ctx None in
          Z3.Solver.add solver [ encoded ];
          let answer =
            match Z3.Solver.check solver [] with
            | Z3.Solver.SATISFIABLE -> (
                match Z3.Solver.get_model solver with
                | Some native ->
                    check
                      "readback typing: native model satisfies the full \
                       extension"
                      (Option.exists
                         (Z3.Model.eval native encoded false)
                         ~f:Z3.Boolean.is_true);
                    `Sat (Zi.decode_model ctx Set.Poly.empty native)
                | None -> `Undecided)
            | Z3.Solver.UNSATISFIABLE -> `Unsat
            | _ -> `Undecided
          in
          match answer with
          | `Sat model ->
              check "readback typing: native overloaded-helper extension is sat"
                true;
              List.iter model ~f:(fun ((name, sort), value) ->
                  printf "typing-model %s : %s := %s\n"
                    (Ident.name_of_tvar name) (Term.str_of_sort sort)
                    (Option.value_map value ~default:"<none>" ~f:Term.str_of));
              let lookup key model =
                List.find_map model ~f:(fun (other, value) ->
                    if same_key key other then value else None)
              in
              check
                "readback typing: native model carries all typed helper keys"
                (List.for_all
                   [
                     arr_key;
                     len_key;
                     bool_arr_key;
                     bool_scalar_key;
                     bool_length_key;
                   ] ~f:(fun key -> Option.is_some (lookup key model)));
              check
                "readback typing: supplied native values match their key sorts"
                (List.for_all model ~f:(fun ((_, sort), value) ->
                     Option.for_all value ~f:(fun value ->
                         same_sort sort (Term.sort_of value))));
              let order priorities =
                List.stable_sort model ~compare:(fun (key0, _) (key1, _) ->
                    let rank key =
                      Option.value
                        (List.find_mapi priorities ~f:(fun n expected ->
                             if same_key key expected then Some n else None))
                        ~default:(List.length priorities)
                    in
                    Int.compare (rank key0) (rank key1))
              in
              let source_value restored = lookup (source_name, si) restored in
              let correct_word restored =
                Option.exists (source_value restored) ~f:(fun value ->
                    Poly.equal value (T_seq.mk_unit T_int.SInt (int 7)))
              in
              let wrong_array_first = order [ bool_arr_key; len_key ] in
              (match SeqAsArray.read_back tr wrong_array_first with
              | None ->
                  check "readback typing: array overload still reconstructs"
                    false;
                  check "readback typing: reconstructed word has Int elements"
                    false
              | Some restored ->
                  check
                    "readback typing: array overload selects the declared \
                     helper"
                    (correct_word restored);
                  check "readback typing: reconstructed word has Int elements"
                    (Option.exists (source_value restored) ~f:(function
                      | Term.FunApp (T_seq.SqUnit se, [ value ], _) ->
                          same_sort se T_int.SInt
                          && Term.is_int_sort (Term.sort_of value)
                      | _ -> false)));
              let correct_helpers_first = order [ arr_key; len_key ] in
              (match SeqAsArray.read_back tr correct_helpers_first with
              | None ->
                  check "readback typing: normal helper order reconstructs"
                    false
              | Some restored ->
                  check "readback typing: normal helper order reconstructs"
                    (correct_word restored);
                  check
                    "readback typing: independent Bool array alias is retained"
                    (Option.is_some (lookup bool_arr_key restored));
                  check
                    "readback typing: independent Bool scalar alias is retained"
                    (Option.exists
                       (lookup bool_scalar_key restored)
                       ~f:T_bool.is_true);
                  check
                    "readback typing: independent Bool length alias is retained"
                    (Option.exists
                       (lookup bool_length_key restored)
                       ~f:T_bool.is_true);
                  check "readback typing: unrelated native value is retained"
                    (Option.exists (lookup keep_key restored) ~f:T_bool.is_true));
              check "readback typing: length lookup ignores wrong-sort alias"
                (Option.exists
                   (SeqAsArray.read_back tr
                      (order [ bool_length_key; arr_key ]))
                   ~f:correct_word)
          | `Unsat ->
              check "readback typing: native extension unexpectedly unsat" false
          | _ -> check "readback typing: native extension is decided" false)
      | _ -> check "readback typing: single translated sequence" false)

let () =
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--readback-typing-only")
  then (
    readback_typing_checks ();
    printf "%d ok, %d violations, %d notes\n" !ok !bad !info;
    exit (if !bad = 0 then 0 else 1));
  readback_typing_checks ();
  readback_ownership_checks ();
  if
    Array.exists (Sys.get_argv ()) ~f:(String.equal "--readback-ownership-only")
  then (
    printf "%d ok, %d violations, %d notes\n" !ok !bad !info;
    exit (if !bad = 0 then 0 else 1));
  if
    Array.exists (Sys.get_argv ()) ~f:(String.equal "--context-dependency-only")
  then (
    context_dependency_checks ();
    printf "%d ok, %d violations, %d notes\n" !ok !bad !info;
    exit (if !bad = 0 then 0 else 1));
  context_name_checks ();
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--context-names-only")
  then (
    printf "%d ok, %d violations, %d notes\n" !ok !bad !info;
    exit (if !bad = 0 then 0 else 1));
  name_scope_checks ();
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--name-scope-only") then (
    printf "%d ok, %d violations, %d notes\n" !ok !bad !info;
    exit (if !bad = 0 then 0 else 1));
  context_dependency_checks ();
  (* ---- in the fragment ---- *)
  agree "length is non-negative" `Valid (Formula.geq (len s) (int 0));
  agree "a length can be anything non-negative" `Invalid
    (Formula.geq (len s) (int 1));
  agree ~z3_undecided:true "read over write" `Valid
    (Formula.mk_imply (in_range j s)
       (Formula.eq
          (nth (store s i e) j)
          (T_bool.ifte
             (Formula.and_of [ Formula.eq i j; in_range i s ])
             e (nth s j))));
  agree "read over write, the written index forgotten" `Invalid
    (Formula.mk_imply (in_range j s)
       (Formula.eq (nth (store s i e) j) (nth s j)));
  agree ~z3_undecided:true "frame fact" `Valid
    (Formula.mk_imply
       (Formula.and_of
          [ Formula.eq t (store s i (int 0)); in_range j s; Formula.neq j i ])
       (Formula.eq (nth t j) (nth s j)));
  agree "frame fact without j != i" `Invalid
    (Formula.mk_imply
       (Formula.and_of [ Formula.eq t (store s i (int 0)); in_range j s ])
       (Formula.eq (nth t j) (nth s j)));
  agree "a write keeps the length" `Valid
    (Formula.eq (len (store s i e)) (len s));
  agree "a write out of range is the identity" `Valid
    (Formula.mk_imply
       (Formula.or_of [ Formula.lt i (int 0); Formula.geq i (len s) ])
       (Formula.eq (store s i e) s));
  agree "a write in range changes the sequence" `Invalid
    (Formula.eq (store s i e) s);
  agree "extensionality" `Valid
    (Formula.mk_imply
       (Formula.and_of
          [
            Formula.eq (len s) (len t);
            Formula.mk_forall
              [ (Ident.Tvar "k", T_int.SInt) ]
              (Formula.mk_imply (in_range k s) (Formula.eq (nth s k) (nth t k)));
          ])
       (Formula.eq s t));
  (* Every countermodel is a sequence of length about 2^62: "ten times the
     length plus one fits in a 64-bit word, unless the length plus one or an
     element is already out of range".  No sequence solver builds such a model,
     and the read-back leaves the sequence out rather than voiding the
     translated refutation. *)
  (let zi = T_int.mk_int and big = Z.pow (Z.of_int 2) 63 in
   let x = T_int.mk_add (len s) (int 1) in
   agree ~z3_undecided:true "a length near 2^62 refutes an overflow check"
     `Invalid
     (Formula.or_of
        [
          Formula.leq (T_int.mk_mul (int 10) x) (zi Z.(big - one));
          Formula.geq x (zi big);
          Formula.mk_exists
            [ (Ident.Tvar "k", T_int.SInt) ]
            (Formula.and_of
               [
                 in_range k s;
                 Formula.or_of
                   [ Formula.lt (nth s k) (zi (Z.neg big)); Formula.geq (nth s k) (zi big) ];
               ]);
        ]));
  agree "equal lengths are not equal sequences" `Invalid
    (Formula.mk_imply (Formula.eq (len s) (len t)) (Formula.eq s t));
  agree "equal sequences have equal lengths" `Valid
    (Formula.mk_imply (Formula.eq s t) (Formula.eq (len s) (len t)));
  agree "unit and empty" `Valid
    (Formula.and_of
       [
         Formula.eq (len (T_seq.mk_unit T_int.SInt e)) (int 1);
         Formula.eq (nth (T_seq.mk_unit T_int.SInt e) (int 0)) e;
         Formula.eq (len (T_seq.mk_empty T_int.SInt)) (int 0);
       ]);
  (* ---- a satisfiable query and its read-back model ---- *)
  (let q =
     Formula.and_of
       [
         Formula.eq (len s) (int 2);
         Formula.eq (nth s (int 0)) (int 5);
         Formula.eq (nth s (int 1)) (int 7);
       ]
   in
   match
     Zi.check_sat_seq_as_array ~timeout:(Some 10000) ~id:None (fenv ()) [ q ]
   with
   | `Sat m ->
       let v =
         List.find_map m ~f:(fun ((x, _), v) ->
             if Stdlib.(x = Ident.Tvar "s") then v else None)
       in
       let expected =
         T_seq.mk_concat T_int.SInt
           (T_seq.mk_unit T_int.SInt (int 5))
           (T_seq.mk_unit T_int.SInt (int 7))
       in
       check
         (sprintf "the model reads back s = %s"
            (match v with Some v -> Term.str_of v | None -> "(none)"))
         (match v with
         | Some v -> String.(Term.str_of v = Term.str_of expected)
         | None -> false);
       check "the model carries none of the translation's names"
         (not
            (List.exists m ~f:(fun ((x, _), _) ->
                 let n = Ident.name_of_tvar x in
                 String.is_prefix n ~prefix:"sqa#"
                 || String.is_prefix n ~prefix:"sql#")))
   | _ -> check "a satisfiable query is answered sat" false);
  (* ---- the frame constraint of a write under a sentinel candidate ----
     The witness checker's question for [W s i t /\ 0 <= j < len s /\ j != i
     => nth t j = nth s j], with W the read-back of a two-cell candidate: one
     universal per sequence, with a sentinel position -1.  As a whole the
     clause is outside the fragment (the conclusion reads t at j, and only the
     candidate's universal says that t is as long as s); the checker's
     instantiated forms state [t != store s i 0] as a disjunct, which does. *)
  (let frame =
     Evaluator.simplify
     @@ Formula.mk_imply
          (Formula.and_of
             [
               cand s i t;
               Formula.leq (int 0) j;
               Formula.lt j (len s);
               Formula.neq j i;
             ])
          (Formula.eq (nth t j) (nth s j))
   in
   (match SeqAsArray.translate ~entails (Formula.negate frame) with
   | Ok _ -> note "frame clause under the candidate: translated whole"
   | Error reason ->
       note "frame clause under the candidate: not translated whole (%s)" reason);
   let forms =
     List.concat_map
       (PCSatCommon.SeqInstantiation.pieces
          (Evaluator.simplify (Formula.nnf_of frame)))
       ~f:(fun piece ->
         List.map
           (PCSatCommon.SeqInstantiation.deep_forms ~equated:true piece)
           ~f:Lazy.force)
   in
   let proved =
     List.filter_mapi forms ~f:(fun n form ->
         match translated form with
         | `Refused reason ->
             note "frame form %d: refused (%s)" n reason;
             None
         | `Verdict (v, _) ->
             note "frame form %d: translated, %s" n (str_of_verdict v);
             if Stdlib.(v = `Valid) then Some n else None)
   in
   check
     (sprintf "frame clause: %d of %d instantiated forms proved as arrays"
        (List.length proved) (List.length forms))
     (not (List.is_empty proved)));
  (* ---- outside the fragment ---- *)
  let unguarded =
    (* unsatisfiable over sequences (s and t are one word, so their reads
       out of range agree); its unguarded image would be satisfiable *)
    Formula.and_of
      [
        Formula.eq (len s) (int 1);
        Formula.eq (len t) (int 1);
        Formula.eq (nth s (int 0)) (nth t (int 0));
        Formula.neq (nth s (int 5)) (nth t (int 5));
      ]
  in
  refused "an unguarded read" (Formula.negate unguarded);
  (match
     Zi.check_sat_seq_as_array ~timeout:(Some 10000) ~fresh_solver:true ~id:None
       (fenv ()) [ unguarded ]
   with
  | `Sat _ -> check "an unguarded read is not answered sat" false
  | `Unsat -> check "an unguarded read: asked untranslated, unsat" true
  | _ -> note "an unguarded read: the untranslated query is undecided");
  (* ---- concatenation ----
     translated as a read function: the length is the sum, and a read in
     range is the left operand's below its length and the right operand's,
     shifted, above it *)
  let cat = T_seq.mk_concat T_int.SInt in
  let unit_e = T_seq.mk_unit T_int.SInt e in
  agree "a concatenation's length" `Valid
    (Formula.eq (len (cat s t)) (T_int.mk_add (len s) (len t)));
  agree "a read of a concatenation on its left" `Valid
    (Formula.mk_imply (in_range i s) (Formula.eq (nth (cat s t) i) (nth s i)));
  agree "a read of a concatenation on its right" `Valid
    (Formula.mk_imply (in_range j t)
       (Formula.eq (nth (cat s t) (T_int.mk_add (len s) j)) (nth t j)));
  agree "a read of a concatenation on the wrong operand" `Invalid
    (Formula.mk_imply
       (Formula.and_of [ in_range i s; in_range i t ])
       (Formula.eq (nth (cat s t) i) (nth t i)));
  agree "a unit appended and read back" `Valid
    (Formula.eq (nth (cat s unit_e) (len s)) e);
  agree "a concatenation equal to its operands' concatenation" `Valid
    (Formula.eq (cat (cat s t) unit_e) (cat s (cat t unit_e)));
  agree "a store into a concatenation" `Valid
    (Formula.mk_imply
       (Formula.and_of [ in_range i s; in_range j s; Formula.neq i j ])
       (Formula.eq (nth (store (cat s t) i e) j) (nth s j)));
  (* the counter a loop keeps equal to the length of what it produced, bounded
     by 2^64 - 1 before the step and asked to stay below it after: every
     countermodel has a produced sequence of length 2^64 - 2, which Z3's
     sequence solver does not build; the countermodel's sequence is too long
     to read back and is left out, and the answer stands *)
  (let max = T_int.mk_int (Z.of_string "18446744073709551614") in
   agree ~z3_undecided:true "a long appended counter" `Invalid
     (Formula.mk_imply (Formula.leq (len s) max)
        (Formula.leq (len (cat s unit_e)) max)));
  (* the same counter with the produced sequence defined elementwise, as an
     iterator over a range states it ([nth s t = t + b] over its whole
     range): as arrays the solver does not find the sequence, so the entry
     point asks a translation holding a concatenation with its arrays as
     functions, split at the concatenation's boundary *)
  (let max = T_int.mk_int (Z.of_string "18446744073709551614") in
   let b = var "b" T_int.SInt and q = Ident.Tvar "q" in
   let vq = Term.mk_var q T_int.SInt in
   let whole = cat s unit_e in
   let phi =
     Formula.mk_imply
       (Formula.and_of
          [
            Formula.leq (len s) max;
            Formula.mk_forall [ (q, T_int.SInt) ]
              (Formula.mk_imply (in_range vq whole)
                 (Formula.eq (nth whole vq) (T_int.mk_add vq b)));
          ])
       (Formula.leq (len whole) max)
   in
   let v =
     verdict_of
     @@ Zi.check_valid_seq_as_array ~timeout:(Some 10000) ~fresh_solver:true
          ~id:None (fenv ()) phi
   in
   check
     (sprintf "an elementwise-defined appended counter: %s, expected invalid"
        (str_of_verdict v))
     Stdlib.(v = `Invalid));
  refused "an unguarded read of a concatenation"
    (Formula.negate (Formula.eq (nth (cat s t) i) (int 0)));
  refused "a quantifier over sequences"
    (Formula.mk_forall [ (Ident.Tvar "s", si) ] (Formula.geq (len s) (int 0)));
  refused "no sequence" (Formula.geq i (int 0));
  printf "\n%d ok, %d violations, %d notes\n" !ok !bad !info;
  if !bad > 0 then exit 1
