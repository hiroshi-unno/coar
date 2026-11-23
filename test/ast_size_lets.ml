(* Do the two node counts of [LogicOld] keep their contracts on values with
   [let]s inside embedded formulas?

   - [Term.expanded_size], [Formula.expanded_size] (and [Atom]'s, through
     them) equal the node count of the value after [elim_let], counted by a
     plain walk written here ([tree_*]), on random terms and formulas mixing
     [let] terms, [let] formulas, Boolean [let]s read as nullary predicate
     atoms, formulas embedded in terms ([ite] conditions, Boolean
     definitions), quantifiers and array [lambda]s, some of whose binders
     reuse a [let]-bound name.
   - [Term.ast_size], [Formula.ast_size] and [Atom.ast_size], the legacy
     counts every existing size bound reads, return exactly what a verbatim
     copy of the code before [expanded_size] existed returns ([old_*]), and on
     a value without shadowing never exceed the expanded count, and on a
     let-free value equal it.
   - Two mutants of the expanded count are told apart by the reference: one
     that forgets the bindings at an embedded formula (the legacy defect), one
     that ignores shadowing by a binder.

   Build and run with
     dune build test/ast_size_lets.exe && ./_build/default/test/ast_size_lets.exe
   Expected output ends with "ast_size_lets: N ok, 0 failed". *)
open Core
open Ast
open Ast.LogicOld
module Integer = Common.Ext.Integer

let ok = ref 0
let failed = ref 0

let check name b =
  if b then incr ok
  else (
    incr failed;
    printf "FAILED: %s\n%!" name)

(* the node count of a let-free value as a tree, written here so the test
   trusts no count of the library: an embedded formula counts as the formula,
   every other application 1 plus its arguments *)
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

(* a verbatim copy of [Term.ast_size], [Atom.ast_size] and [Formula.ast_size]
   as they were before [expanded_size] was added beside them *)
let rec old_term t =
  let rec ast_size ~ex = function
    | Term.Var (var, _, _) -> (
        match Map.Poly.find ex var with Some size -> size | None -> 1)
    | Term.FunApp (sym, args, _) -> (
        Integer.sum_list (1 :: List.map ~f:(ast_size ~ex) args)
        + match sym with T_bool.Formula phi -> old_fml phi - 1 | _ -> 0)
    | Term.LetTerm (var, _, def, body, _) ->
        ast_size ~ex:(Map.Poly.set ex ~key:var ~data:(ast_size ~ex def)) body
  in
  ast_size ~ex:Map.Poly.empty t

and old_atom = function
  | Atom.True _ | Atom.False _ -> 1
  | Atom.App (Predicate.(Var _ | Psym _), terms, _) ->
      1 + (Integer.sum_list @@ List.map ~f:old_term terms)
  | Atom.App (Predicate.Fixpoint def, terms, _) ->
      1 + old_fml def.body + (Integer.sum_list @@ List.map ~f:old_term terms)

and old_fml = function
  | Formula.Atom (atom, _) -> old_atom atom
  | Formula.UnaryOp (_, phi, _) -> 1 + old_fml phi
  | Formula.BinaryOp (_, phi1, phi2, _) -> 1 + old_fml phi1 + old_fml phi2
  | Formula.Bind (_, _, phi, _) -> 1 + old_fml phi
  | Formula.LetRec (funcs, phi, _) ->
      1
      + Integer.sum_list
          (old_fml phi :: List.map funcs ~f:(fun def -> old_fml def.body))
  | Formula.LetFormula (var, sort, def, body, info) ->
      old_term @@ Term.mk_let_term ~info var sort def (T_bool.of_formula body)

(* two mutants of the expanded count, each one change away from it: [forget]
   drops the bindings at an embedded formula; [noshadow] keeps them under a
   binder that reuses their name *)
let rec mut_term ~forget ~noshadow env = function
  | Term.Var (x, _, _) ->
      Option.value_map ~default:1 ~f:fst (Map.Poly.find env x)
  | Term.FunApp (T_bool.Formula phi, args, _) ->
      mut_fml ~forget ~noshadow (if forget then Map.Poly.empty else env) phi
      + List.sum (module Int) args ~f:(mut_term ~forget ~noshadow env)
  | Term.FunApp (T_array.ALambda ((x, _), _), args, _) ->
      let env = if noshadow then env else Map.Poly.remove env x in
      1 + List.sum (module Int) args ~f:(mut_term ~forget ~noshadow env)
  | Term.FunApp (_, args, _) ->
      1 + List.sum (module Int) args ~f:(mut_term ~forget ~noshadow env)
  | Term.LetTerm (x, _, def, body, _) ->
      mut_term ~forget ~noshadow
        (Map.Poly.set env ~key:x ~data:(Term.expansion_sizes env def))
        body

and mut_fml ~forget ~noshadow env = function
  | Formula.Atom (Atom.App (Predicate.Var (Ident.Pvar v, []), [], _), _)
    when Map.Poly.mem env (Ident.Tvar v) ->
      snd (Map.Poly.find_exn env (Ident.Tvar v))
  | Formula.Atom (Atom.App (_, ts, _), _) ->
      1 + List.sum (module Int) ts ~f:(mut_term ~forget ~noshadow env)
  | Formula.Atom _ -> 1
  | Formula.UnaryOp (_, p, _) -> 1 + mut_fml ~forget ~noshadow env p
  | Formula.BinaryOp (_, p, q, _) ->
      1 + mut_fml ~forget ~noshadow env p + mut_fml ~forget ~noshadow env q
  | Formula.Bind (_, bounds, p, _) ->
      let env =
        if noshadow then env
        else
          List.fold bounds ~init:env ~f:(fun env (x, _) ->
              Map.Poly.remove env x)
      in
      1 + mut_fml ~forget ~noshadow env p
  | Formula.LetFormula (x, _, def, body, _) ->
      mut_fml ~forget ~noshadow
        (Map.Poly.set env ~key:x ~data:(Term.expansion_sizes env def))
        body
  | Formula.LetRec _ -> failwith "mut_fml: let rec"

(* random values.  Integer names in scope are [x0], [y] and the integer
   [let]s; Boolean ones are [p] (free) and the Boolean [let]s.  With
   [shadow], binders sometimes reuse a [let]-bound name. *)
let fsym = Ident.Tvar "f"
let f a b = Term.mk_fvar_app fsym [ T_int.SInt; T_int.SInt ] T_int.SInt [ a; b ]
let iv name = Term.mk_var (Ident.Tvar name) T_int.SInt
let bv name = Term.mk_var (Ident.Tvar name) T_bool.SBool
let i n = T_int.mk_int (Z.of_int n)
let counter = ref 0

let fresh prefix =
  incr counter;
  sprintf "%s%d" prefix !counter

let pick rng l = List.nth_exn l (Random.State.int rng (List.length l))

let rec gen_term rng ~shadow ~ints ~bools d =
  let r = Random.State.int rng (if d <= 0 then 3 else 9) in
  match r with
  | 0 | 1 -> iv (pick rng ints)
  | 2 -> i (Random.State.int rng 5)
  | 3 ->
      f
        (gen_term rng ~shadow ~ints ~bools (d - 1))
        (gen_term rng ~shadow ~ints ~bools (d - 1))
  | 4 ->
      T_int.mk_add
        (gen_term rng ~shadow ~ints ~bools (d - 1))
        (gen_term rng ~shadow ~ints ~bools (d - 1))
  | 5 ->
      (* an embedded formula as an [ite]'s condition *)
      T_bool.mk_if_then_else
        (T_bool.of_formula (gen_fml rng ~shadow ~ints ~bools (d - 1)))
        (gen_term rng ~shadow ~ints ~bools (d - 1))
        (gen_term rng ~shadow ~ints ~bools (d - 1))
  | 6 | 7 ->
      let x = fresh "l" in
      let def = gen_term rng ~shadow ~ints ~bools (d - 1) in
      Term.mk_let_term (Ident.Tvar x) T_int.SInt def
        (gen_term rng ~shadow ~ints:(x :: ints) ~bools (d - 1))
  | _ ->
      (* an array lambda read at an index; its binder may shadow *)
      let lets = List.filter ints ~f:(String.is_prefix ~prefix:"l") in
      let x =
        if shadow && (not (List.is_empty lets)) && Random.State.bool rng then
          pick rng lets
        else fresh "k"
      in
      let body = gen_term rng ~shadow ~ints:(x :: ints) ~bools (d - 1) in
      T_array.mk_select T_int.SInt T_int.SInt
        (T_array.mk_lambda (Ident.Tvar x, T_int.SInt) T_int.SInt body)
        (gen_term rng ~shadow ~ints ~bools (d - 1))

and gen_bool_def rng ~shadow ~ints ~bools d =
  match Random.State.int rng 3 with
  | 0 -> T_bool.of_formula (gen_fml rng ~shadow ~ints ~bools (d - 1))
  | 1 -> bv (pick rng bools)
  | _ ->
      T_bool.mk_if_then_else
        (T_bool.of_formula (gen_fml rng ~shadow ~ints ~bools (d - 1)))
        (bv (pick rng bools))
        (T_bool.of_formula (gen_fml rng ~shadow ~ints ~bools (d - 1)))

and gen_fml rng ~shadow ~ints ~bools d =
  let r = Random.State.int rng (if d <= 0 then 2 else 9) in
  match r with
  | 0 ->
      Formula.geq
        (gen_term rng ~shadow ~ints ~bools (d - 1))
        (gen_term rng ~shadow ~ints ~bools (d - 1))
  | 1 ->
      (* a Boolean name read as a nullary predicate atom, as the reader
         writes a Boolean variable in formula position *)
      let b = pick rng bools in
      Formula.mk_atom (Atom.mk_pvar_app (Ident.Pvar b) [] [])
  | 2 -> Formula.mk_neg (gen_fml rng ~shadow ~ints ~bools (d - 1))
  | 3 ->
      Formula.mk_and
        (gen_fml rng ~shadow ~ints ~bools (d - 1))
        (gen_fml rng ~shadow ~ints ~bools (d - 1))
  | 4 ->
      Formula.mk_or
        (gen_fml rng ~shadow ~ints ~bools (d - 1))
        (gen_fml rng ~shadow ~ints ~bools (d - 1))
  | 5 ->
      let lets = List.filter ints ~f:(String.is_prefix ~prefix:"l") in
      let x =
        if shadow && (not (List.is_empty lets)) && Random.State.bool rng then
          pick rng lets
        else fresh "q"
      in
      Formula.mk_forall
        [ (Ident.Tvar x, T_int.SInt) ]
        (gen_fml rng ~shadow ~ints:(x :: ints) ~bools (d - 1))
  | 6 | 7 ->
      let x = fresh "l" in
      let def = gen_term rng ~shadow ~ints ~bools (d - 1) in
      Formula.mk_let_formula (Ident.Tvar x) T_int.SInt def
        (gen_fml rng ~shadow ~ints:(x :: ints) ~bools (d - 1))
  | _ ->
      let b = fresh "b" in
      let def = gen_bool_def rng ~shadow ~ints ~bools (d - 1) in
      Formula.mk_let_formula (Ident.Tvar b) T_bool.SBool def
        (gen_fml rng ~shadow ~ints ~bools:(b :: bools) (d - 1))

let samples = 3000

let () =
  let rng = Random.State.make [| 20261017 |] in
  let legacy_short = ref 0 in
  let caught_forget = ref 0 and caught_noshadow = ref 0 in
  for k = 1 to samples do
    let shadow = k % 3 = 0 in
    let d = 2 + Random.State.int rng 5 in
    let phi = gen_fml rng ~shadow ~ints:[ "x0"; "y" ] ~bools:[ "p" ] d in
    let t = gen_term rng ~shadow ~ints:[ "x0"; "y" ] ~bools:[ "p" ] d in
    let rf = tree_fml (Formula.elim_let phi)
    and rt = tree_term (Term.elim_let t) in
    (* 1. the expanded count is the expansion's size *)
    check
      (sprintf "Formula.expanded_size is the expansion's size (sample %d)" k)
      (Formula.expanded_size phi = rf);
    check
      (sprintf "Term.expanded_size is the expansion's size (sample %d)" k)
      (Term.expanded_size t = rt);
    (match phi with
    | Formula.Atom (a, _) ->
        check
          (sprintf "Atom.expanded_size is the expansion's size (sample %d)" k)
          (Atom.expanded_size a = rf)
    | _ -> ());
    (* the two counts agree on a let-free value *)
    check
      (sprintf "the counts agree on the let-free expansion (sample %d)" k)
      (Formula.ast_size (Formula.elim_let phi) = rf
      && Term.ast_size (Term.elim_let t) = rt
      && Formula.expanded_size (Formula.elim_let phi) = rf);
    (* 2. the legacy count is exactly the old code's *)
    check
      (sprintf "Formula.ast_size is the legacy count (sample %d)" k)
      (Formula.ast_size phi = old_fml phi);
    check
      (sprintf "Term.ast_size is the legacy count (sample %d)" k)
      (Term.ast_size t = old_term t);
    (match phi with
    | Formula.Atom (a, _) ->
        check
          (sprintf "Atom.ast_size is the legacy count (sample %d)" k)
          (Atom.ast_size a = old_atom a)
    | _ -> ());
    if not shadow then (
      check
        (sprintf "legacy count never exceeds the expanded one (sample %d)" k)
        (Formula.ast_size phi <= rf && Term.ast_size t <= rt);
      if Formula.ast_size phi <> rf then incr legacy_short;
      if Term.ast_size t <> rt then incr legacy_short);
    (* 3. the mutants *)
    let m_f = mut_fml ~forget:true ~noshadow:false Map.Poly.empty phi
    and m_t = mut_term ~forget:true ~noshadow:false Map.Poly.empty t in
    if m_f <> rf || m_t <> rt then incr caught_forget;
    let n_f = mut_fml ~forget:false ~noshadow:true Map.Poly.empty phi
    and n_t = mut_term ~forget:false ~noshadow:true Map.Poly.empty t in
    if n_f <> rf || n_t <> rt then incr caught_noshadow
  done;
  printf
    "legacy count differs from the expansion on %d of %d unshadowed values\n"
    !legacy_short
    (2 * (samples - (samples / 3)));
  printf
    "mutant forgetting bindings at embedded formulas caught on %d samples\n"
    !caught_forget;
  printf "mutant ignoring shadowing caught on %d samples\n" !caught_noshadow;
  check "the forgetting mutant is caught" (!caught_forget > 0);
  check "the shadowing mutant is caught" (!caught_noshadow > 0);
  check "the legacy count differs somewhere (the defect is exercised)"
    (!legacy_short > 0);
  (* saturation: [let x1 = x0 + x0 in ... let xn = x(n-1) + x(n-1) in xn]
     expands to 2^(n+1) - 1 nodes; the expanded count is exact below
     [max_int] and stays [max_int] past it, never wrapping to a negative
     number (a chc-comp 2019 lra-ts input wrapped before it saturated) *)
  let chain n =
    let v i = Term.mk_var (Ident.Tvar (sprintf "c%d" i)) T_int.SInt in
    let rec go i =
      if i > n then v n
      else
        Term.mk_let_term
          (Ident.Tvar (sprintf "c%d" i))
          T_int.SInt
          (T_int.mk_add (v (i - 1)) (v (i - 1)))
          (go (i + 1))
    in
    go 1
  in
  let in_formula t = Formula.geq t (T_int.zero ()) in
  check "expanded count exact on a 20-link doubling chain"
    (Term.expanded_size (chain 20) = (1 lsl 21) - 1);
  check "expanded count exact through a formula on a 20-link chain"
    (Formula.expanded_size (in_formula (chain 20)) = (1 lsl 21) - 1 + 2);
  List.iter [ 61; 62; 70; 200 ] ~f:(fun n ->
      check
        (sprintf "expanded count saturates on a %d-link chain" n)
        (Term.expanded_size (chain n) = Int.max_value);
      check
        (sprintf "expanded count saturates through a formula, %d links" n)
        (Formula.expanded_size (in_formula (chain n)) = Int.max_value));
  printf "ast_size_lets: %d ok, %d failed\n" !ok !failed;
  if !failed > 0 then exit 1
