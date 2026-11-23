(* Does the clausal form keep a quantified subformula with a function unknown
 * under it as one disjunct of the pure part, exactly?
 *
 * [Formula.cnf_of] reads a formula into clauses (predicate applications, their
 * negations, a pure part).  A quantified subformula in which an unknown occurs
 * free used to be refused outright.  When every such unknown is a function --
 * a Skolem witness applied as a term -- the subformula is now one disjunct of
 * the pure part (and, in [Formula.dnf_of], one conjunct of a cube); one with a
 * predicate unknown under its binder is still refused.
 *
 * Part 1: 400 random formulas over a predicate unknown [P], a function unknown
 * [f] and quantified subformulas that apply [f] (the binder's variable as its
 * argument or not, nested quantifiers, iffs with a quantified side).  For each,
 * the conjunction of the clauses [cnf_of] returns, and the disjunction of the
 * cubes [dnf_of] returns, must be equivalent to the formula: Z3 is asked
 * whether [phi <=> rebuilt] is valid, [P] and [f] uninterpreted (so the
 * equivalence holds in every interpretation of the unknowns).  No answer may
 * be "invalid"; undecided answers are counted and must be fewer than one in
 * twenty.  A mutant that drops the quantified disjuncts from each clause's pure
 * part must be told apart (some formula found inequivalent), and every formula
 * with [P] under a binder must be refused by both forms.
 *
 * Part 2: the reproducer input read as a reading that Skolemises head
 * existentials into functions does it, then preprocessed with the default
 * preprocessor configuration: the preprocessing must finish (it stopped with
 * an uncaught refusal of the clausal form before).
 *
 *   dune build test/cnf_opaque_binders.exe && ./_build/default/test/cnf_opaque_binders.exe *)

open Core
open Ast
open Ast.LogicOld
open Common.Combinator

let int_s = T_int.SInt
let v n = Term.mk_var (Ident.Tvar n) int_s
let num i = T_int.mk_int (Z.of_int i)
let vars = [| "x"; "y"; "z" |]
let pick a = a.(Random.int (Array.length a))

(* only the keys are read by the clausal forms *)
let exi_old =
  Map.Poly.of_alist_exn
    [ (Ident.Tvar "P", T_bool.SBool); (Ident.Tvar "f", int_s) ]

let fapp t = Term.mk_fvar_app (Ident.Tvar "f") [ int_s ] int_s [ t ]
let papp t = Formula.mk_atom (Atom.mk_pvar_app (Ident.Pvar "P") [ int_s ] [ t ])
let term () = if Random.bool () then v (pick vars) else num (Random.int 3)

let pure_atom () =
  match Random.int 4 with
  | 0 -> Formula.geq (v (pick vars)) (num (Random.int 3))
  | 1 -> Formula.leq (v (pick vars)) (v (pick vars))
  | 2 -> Formula.geq (fapp (term ())) (term ())
  | _ -> Formula.mk_neg (Formula.eq (fapp (term ())) (num (Random.int 2)))

(* a quantified subformula applying [f]; with [~with_p] it also applies [P]
   under the binder *)
let rec binder ?(with_p = false) depth =
  let b = sprintf "b%d" depth in
  let core =
    match Random.int 3 with
    | 0 -> Formula.geq (fapp (v b)) (v (pick vars))
    | 1 -> Formula.leq (v b) (fapp (v (pick vars)))
    | _ -> Formula.eq (fapp (T_int.mk_add (v b) (num 1))) (fapp (v b))
  in
  let body =
    if depth < 1 && Random.int 3 = 0 then
      Formula.mk_or core (binder ~with_p (depth + 1))
    else if with_p then Formula.mk_and core (papp (v b))
    else if Random.bool () then Formula.mk_and core (pure_atom ())
    else Formula.mk_or core (pure_atom ())
  in
  (if Random.bool () then Formula.exists else Formula.forall)
    [ (Ident.Tvar b, int_s) ]
    body

let leaf () =
  match Random.int 6 with
  | 0 -> papp (term ())
  | 1 -> Formula.mk_neg (papp (term ()))
  | 2 | 3 -> binder 0
  | 4 -> Formula.mk_iff (binder 0) (pure_atom ())
  | _ -> pure_atom ()

let rec formula depth =
  if depth >= 3 || Random.int 3 = 0 then leaf ()
  else
    (if Random.bool () then Formula.mk_and else Formula.mk_or)
      (formula (depth + 1))
      (formula (depth + 1))

let with_binder phi =
  (* only formulas exercising the new case count *)
  let rec has = function
    | Formula.Bind _ -> true
    | Formula.BinaryOp (_, a, b, _) -> has a || has b
    | Formula.UnaryOp (_, a, _) -> has a
    | _ -> false
  in
  has phi

let lits ps ns =
  List.map (Set.to_list ps) ~f:Formula.mk_atom
  @ List.map (Set.to_list ns) ~f:(Formula.mk_atom >> Formula.mk_neg)

let rebuilt_cnf ?(drop_binders = false) cls =
  Formula.and_of
  @@ List.map (Set.to_list cls) ~f:(fun (ps, ns, pure) ->
      let pure =
        if drop_binders then
          Formula.or_of
            (List.filter (Formula.disjuncts_list_of pure) ~f:(function
              | Formula.Bind _ -> false
              | _ -> true))
        else pure
      in
      Formula.or_of (pure :: lits ps ns))

let rebuilt_dnf cubes =
  Formula.or_of
  @@ List.map (Set.to_list cubes) ~f:(fun (ps, ns, pure) ->
      Formula.and_of (pure :: lits ps ns))

let ask phi =
  match
    Z3Smt.Z3interface.check_valid ~timeout:(Some 5000) ~id:None Map.Poly.empty
      phi
  with
  | `Valid -> `Valid
  | `Invalid _ -> `Invalid
  | _ -> `Undecided
  | exception e when not (Common.Timer.is_async e) -> `Undecided

let part1 () =
  let total = 400 in
  let tried = ref 0 and valid = ref 0 and undecided = ref 0 in
  let invalid = ref 0 and raised = ref 0 and mutant_caught = ref false in
  let n = ref 0 in
  while !n < total do
    let phi = formula 0 in
    if with_binder phi then (
      incr n;
      let nnf = Formula.nnf_of phi in
      match (Formula.cnf_of exi_old nnf, Formula.dnf_of exi_old nnf) with
      | exception e ->
          incr raised;
          printf "raised %s on %s\n%!" (Exn.to_string e) (Formula.str_of phi)
      | cls, cubes -> (
          List.iter
            [ rebuilt_cnf cls; rebuilt_dnf cubes ]
            ~f:(fun r ->
              incr tried;
              match ask (Formula.mk_iff phi r) with
              | `Valid -> incr valid
              | `Undecided -> incr undecided
              | `Invalid ->
                  incr invalid;
                  printf "INEQUIVALENT: %s\n  rebuilt %s\n%!"
                    (Formula.str_of phi) (Formula.str_of r));
          if not !mutant_caught then
            let m = rebuilt_cnf ~drop_binders:true cls in
            match ask (Formula.mk_iff phi m) with
            | `Invalid -> mutant_caught := true
            | _ -> ()))
  done;
  (* a predicate unknown under a binder is refused by both forms *)
  let refused = ref 0 in
  for _ = 1 to 20 do
    let phi = Formula.mk_or (papp (v "x")) (binder ~with_p:true 1) in
    let r f = match f exi_old phi with _ -> false | exception _ -> true in
    if r Formula.cnf_of && r Formula.dnf_of then incr refused
  done;
  printf
    "part 1: %d formulas, %d questions: valid %d, undecided %d, invalid %d, \
     raised %d; mutant caught %b; predicate under binder refused %d of 20\n\
     %!"
    total !tried !valid !undecided !invalid !raised !mutant_caught !refused;
  !invalid = 0 && !raised = 0
  && !undecided * 20 < !tried
  && !mutant_caught && !refused = 20

let part2 file =
  let pcsp =
    PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file
  in
  let config =
    match
      Preprocessing.Preprocessor.Config.load_ext_file
        (Common.Util.ExtFile.Filename "./config/pcsat/preprocessor/enable.json")
    with
    | Ok (Common.Util.ExtFile.Instance c) -> c
    | Ok _ -> failwith "config not loaded"
    | Error e -> failwith (Error.to_string_hum e)
  in
  let (module P) = Preprocessing.Preprocessor.make config in
  match P.preprocess ~normalize_params:true pcsp with
  | _, pcsp' ->
      printf "part 2: %s preprocessed: %s\n%!" file
        (String.concat ~sep:" | "
           (String.split_lines (PCSP.Problem.str_of pcsp')));
      true
  | exception e when not (Common.Timer.is_async e) ->
      printf "part 2: %s raised %s\n%!" file (Exn.to_string e);
      false

let () =
  Random.init 20261022;
  let ok1 = part1 () in
  let ok2 =
    part2
      "benchmarks/ECHC/handcrafted/head_witness_function_in_quantified_head_sat.smt2"
  in
  if ok1 && ok2 then printf "OK\n"
  else (
    printf "FAILED\n";
    exit 1)
