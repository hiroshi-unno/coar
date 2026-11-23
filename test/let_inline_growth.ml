(* Does the simplifier's [let] inlining with [Evaluator.inline_by_expanded_size]
   keep its contract?

   - The size a [let] chain has once every binding is inlined is computed
     without inlining: [Evaluator.expanded_size_of_term] (and [_of_formula]) of
     the chain equals the node count of [elim_let] of it, and [Evaluator.let_inlined_size x ~def ~body] equals
     the node count of [body] with [def] substituted for [x] (both counted by a
     plain walk written here, independent of [ast_size]).
   - Simplifying, with the switch off and on, is equivalent to the input: Z3 is
     asked whether the let-free forms of the two differ, on random chains and on
     every [let] formula of the input files (by default four tracked CHC files
     that use [let], two of them with a binder whose sort only its uses decide; any [.smt2] file may be named on the command line).
   - On the exponential chain [let x1 = f x0 x0 in let x2 = f x1 x1 in ...],
     the switch keeps the result small as written: at 40 links its node count,
     each kept definition counted once, stays linear in the length, while with
     the switch off 10 links already give a tree of more than 2^10 nodes.

   Build and run with
     dune build test/let_inline_growth.exe && ./_build/default/test/let_inline_growth.exe [FILE.smt2 ...]
   Expected output: "let_inline_growth: N ok, 0 failed" (undecided Z3 answers
   are counted apart and are not failures). *)
open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let failed = ref 0
let undecided = ref 0
let ast_size_short = ref 0

let check name b =
  if b then incr ok
  else (
    incr failed;
    printf "FAILED: %s\n%!" name)

(* node counts written here, so the test does not trust [Term.ast_size]:
   [tree_*] counts a let-free value as a tree; [written_*] counts a value as
   written, each [let] definition once and the [let] node itself as one *)
let rec tree_term = function
  | Term.Var _ -> 1
  | Term.FunApp (T_bool.Formula phi, [], _) -> tree_fml phi
  | Term.FunApp (_, ts, _) -> 1 + List.sum (module Int) ts ~f:tree_term
  | Term.LetTerm _ -> failwith "tree_term: a let"

and tree_atom = function
  | Atom.True _ | Atom.False _ -> 1
  | Atom.App (_, ts, _) -> 1 + List.sum (module Int) ts ~f:tree_term

and tree_fml = function
  | Formula.Atom (a, _) -> tree_atom a
  | Formula.UnaryOp (_, p, _) -> 1 + tree_fml p
  | Formula.BinaryOp (_, p, q, _) -> 1 + tree_fml p + tree_fml q
  | Formula.Bind (_, _, p, _) -> 1 + tree_fml p
  | _ -> failwith "tree_fml: unexpected node"

let rec written_term = function
  | Term.Var _ -> 1
  | Term.FunApp (T_bool.Formula phi, [], _) -> written_fml phi
  | Term.FunApp (_, ts, _) -> 1 + List.sum (module Int) ts ~f:written_term
  | Term.LetTerm (_, _, d, b, _) -> 1 + written_term d + written_term b

and written_atom = function
  | Atom.True _ | Atom.False _ -> 1
  | Atom.App (_, ts, _) -> 1 + List.sum (module Int) ts ~f:written_term

and written_fml = function
  | Formula.Atom (a, _) -> written_atom a
  | Formula.UnaryOp (_, p, _) -> 1 + written_fml p
  | Formula.BinaryOp (_, p, q, _) -> 1 + written_fml p + written_fml q
  | Formula.Bind (_, _, p, _) -> 1 + written_fml p
  | Formula.LetFormula (_, _, d, b, _) -> 1 + written_term d + written_fml b
  | _ -> failwith "written_fml: unexpected node"

let fsym = Ident.Tvar "f"
let f a b = Term.mk_fvar_app fsym [ T_int.SInt; T_int.SInt ] T_int.SInt [ a; b ]
let v name = Term.mk_var (Ident.Tvar name) T_int.SInt
let i n = T_int.mk_int (Z.of_int n)

(* the uninterpreted [f] has to be declared to Z3: it is passed as a function
   variable of the formula, which the encoder turns into a declaration *)
let differs phi psi =
  let phi = Formula.elim_let phi and psi = Formula.elim_let psi in
  match
    Z3Smt.Z3interface.check_sat ~id:None ~timeout:(Some 10000) Map.Poly.empty
      [ Formula.mk_neg (Formula.mk_iff phi psi) ]
  with
  | `Unsat -> Some false
  | `Sat _ -> Some true
  | _ -> None

let equiv name phi psi =
  match differs phi psi with
  | Some d -> check name (not d)
  | None ->
      incr undecided;
      printf "undecided: %s\n%!" name

let simplify_with on phi =
  let before = Atomic.get Evaluator.inline_by_expanded_size in
  Atomic.set Evaluator.inline_by_expanded_size on;
  let r =
    Exn.protect
      ~f:(fun () -> Evaluator.simplify phi)
      ~finally:(fun () ->
        Atomic.set Evaluator.inline_by_expanded_size before)
  in
  r

(* a random chain of [n] integer lets over [x0] and [y]: each definition
   applies [f], [+] or an [ite] to two operands, mostly the previous binder;
   the body is an atom over the last two binders *)
let random_chain rng n =
  let operand k =
    let r = Random.State.int rng 10 in
    if k = 0 || r = 0 then v "x0"
    else if r = 1 then v "y"
    else if r = 2 then i (Random.State.int rng 5)
    else if r <= 7 then v (sprintf "l%d" k)
    else v (sprintf "l%d" (1 + Random.State.int rng k))
  in
  let def k =
    let a = operand k and b = operand k in
    match Random.State.int rng 3 with
    | 0 -> f a b
    | 1 -> T_int.mk_add a b
    | _ -> T_bool.mk_if_then_else (T_bool.of_atom (T_int.mk_geq a b)) a b
  in
  let last = if n = 0 then v "x0" else v (sprintf "l%d" n) in
  let prev = if n <= 1 then v "y" else v (sprintf "l%d" (n - 1)) in
  let body_t = f last prev in
  let body_f = Formula.geq (T_int.mk_add last prev) (i 0) in
  let rec build k t_acc f_acc =
    if k = 0 then (t_acc, f_acc)
    else
      let x = Ident.Tvar (sprintf "l%d" k) in
      let d = def (k - 1) in
      build (k - 1)
        (Term.mk_let_term x T_int.SInt d t_acc)
        (Formula.mk_let_formula x T_int.SInt d f_acc)
  in
  build n body_t body_f

let () =
  let rng = Random.State.make [| 20261007 |] in
  (* 1. the expanded size, computed without expanding *)
  for _ = 1 to 400 do
    let n = 1 + Random.State.int rng 9 in
    let t, phi = random_chain rng n in
    let tt = tree_term (Term.elim_let t) and tf = tree_fml (Formula.elim_let phi) in
    check "expanded size of a term let chain is its expansion's size"
      (Evaluator.expanded_size_of_term t = tt);
    check "expanded size of a formula let chain is its expansion's size"
      (Evaluator.expanded_size_of_formula phi = tf);
    (* the plain counts, for the record: they lose a binding's size inside an
       embedded formula and in a let formula's body *)
    if Term.ast_size t <> tt then incr ast_size_short;
    if Formula.ast_size phi <> tf then incr ast_size_short;
    match t with
    | Term.LetTerm (x, _, def, body, _) ->
        check "let_inlined_size is the substituted tree's size"
          (Evaluator.let_inlined_size x ~def ~body
          = tree_term
              (Term.elim_let (Term.subst (Map.Poly.singleton x def) body)))
    | _ -> ()
  done;
  printf "plain ast_size differs from the expansion on %d of 800 chains\n"
    !ast_size_short;
  (* 2. equivalence of the simplified chains, switch off and on *)
  for k = 1 to 120 do
    let n = 1 + Random.State.int rng 7 in
    let t, phi = random_chain rng n in
    let atom = Formula.geq t (i 1) in
    List.iter [ false; true ] ~f:(fun on ->
        equiv (sprintf "random formula chain %d (switch %b)" k on) phi
          (simplify_with on phi);
        equiv (sprintf "random term chain %d (switch %b)" k on) atom
          (simplify_with on atom))
  done;
  (* 3. the exponential chain *)
  let exp_chain n =
    let rec build k acc =
      if k = 0 then acc
      else
        let x = Ident.Tvar (sprintf "e%d" k) in
        let prev = if k = 1 then v "x0" else v (sprintf "e%d" (k - 1)) in
        build (k - 1) (Formula.mk_let_formula x T_int.SInt (f prev prev) acc)
    in
    build n (Formula.geq (v (sprintf "e%d" n)) (i 0))
  in
  let on40 = simplify_with true (exp_chain 40) in
  let w = written_fml on40 in
  printf "exponential chain, 40 links, switch on: %d nodes as written\n" w;
  check "exponential chain stays linear with the switch on" (w <= 10 * 40);
  equiv "exponential chain, 8 links, switch on"
    (exp_chain 8) (simplify_with true (exp_chain 8));
  let off10 = simplify_with false (exp_chain 10) in
  (* the size as a tree is the expansion's: the simplified chain may keep its
     [let]s, and the legacy [Formula.ast_size] loses a binding's size in a let
     formula's body (it reported 5 nodes here once the simplifier kept them) *)
  let t10 = Formula.expanded_size off10 in
  printf "exponential chain, 10 links, switch off: %d nodes as a tree\n" t10;
  check "exponential chain grows with the switch off" (t10 > 1 lsl 10);
  (* 4. the let formulas of real inputs *)
  let files =
    match List.tl_exn (Array.to_list (Sys.get_argv ())) with
    | [] ->
        [
          (* a Z3-printed chain of nested parallel [let]s whose bindings are
             reused, mixing Bool and Int bindings, one of them holding a
             predicate application: the shape of the CHC that solvers print *)
          "benchmarks/CHC/simple/let_chain_shared_bool_and_int_bindings_sat.smt2";
          "benchmarks/CHC/simple/fuse_forall_sort_size1_sat.smt2";
          "benchmarks/CHC/simple/two_nested_lets_under_ite_unsat.smt2";
          "benchmarks/CHC/simple/let_of_generic_numerals_read_by_inner_let_sat.smt2";
        ]
    | l -> l
  in
  List.iter files ~f:(fun file ->
      let phi =
        (* the reader returns the system before sort inference, so a numeral
           under a [let] binder whose sort the binder's uses decide still has a
           sort variable, which Z3 cannot be given; infer sorts first, with the
           solving path's default for what nothing decides (Int) *)
        try
          Some
            (Typeinf.typeinf_formula ~print:(fun _ -> ()) ~to_sus:true
               ~default:(Some T_int.SInt)
               (SMT.Smtlib2.from_smt2_file ~print:(fun _ -> ()) ~inline:true file))
        with exn ->
          (* an input the test cannot read is a failure: a default input that
             moved away would otherwise leave the check silently weaker *)
          check (sprintf "cannot read %s: %s" file (Exn.to_string exn)) false;
          None
      in
      Option.iter phi ~f:(fun phi ->
          (* every outermost [let] formula, under whatever binders hold it; its
             free variables stay free in the question *)
          let rec lets acc = function
            | Formula.LetFormula _ as p -> p :: acc
            | Formula.UnaryOp (_, p, _) | Formula.Bind (_, _, p, _) -> lets acc p
            | Formula.BinaryOp (_, p, q, _) -> lets (lets acc p) q
            | _ -> acc
          in
          let found = lets [] phi in
          printf "%s: %d let formulas\n%!" file (List.length found);
          List.iteri found ~f:(fun k p ->
              List.iter [ false; true ] ~f:(fun on ->
                  equiv
                    (sprintf "%s let %d (switch %b)" file k on)
                    p (simplify_with on p)))));
  printf "let_inline_growth: %d ok, %d failed, %d undecided\n" !ok !failed
    !undecided;
  if !failed > 0 then exit 1
