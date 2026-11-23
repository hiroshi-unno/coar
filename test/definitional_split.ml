(* Does the definitional clausal form of a set-aside formula
 * ([PvarEliminator.definitional_split], behind
 * [preprocessor.elimination.set_aside.definitional]) keep its contract?
 *
 * On random formulas in negation normal form over integer variables, pure
 * atoms and applications of two unknowns, with conjunctions under
 * disjunctions so that the clausal form multiplies:
 * - within the bound the formula comes back alone, with no fresh unknown;
 * - every returned formula's predicted clausal form is within the bound, and
 *   its actual clausal form within the prediction;
 * - the returned formulas imply the input for EVERY truth value of the fresh
 *   unknowns' atoms (and of every other atom): a solution of the new problem
 *   solves the old one;
 * - wherever the input holds, SOME truth values of the fresh atoms make every
 *   returned formula hold: a solution of the old problem extends to the new;
 * - two mutants are told apart: dropping the definitions breaks the first
 *   implication, dropping their guards the second.
 * The random checks read atoms independently at one valuation only. They do
 * not check whether a single interpretation of fresh predicates works across
 * all universally quantified valuations. The Boolean regression below checks
 * that quantifier order explicitly with complete finite truth tables.
 *
 * - the copy of both functions in [Ast.DefinitionalCnf], which a fixpoint-logic
 *   reduction calls, gives the same count and the same split, and its variant
 *   naming the fewest disjuncts keeps the same contract with no more fresh
 *   unknowns.
 *
 * - the gaining rule ([~gain:true]: a disjunct named only where naming
 *   shortens the clausal form, the largest distributed where none does)
 *   keeps the same contract, names no more than the fewest rule, makes no
 *   fresh unknown beside a single clause (the proving side's
 *   [U(x) => /\_i (g_i => P(x_i))]), agrees with [DefinitionalCnf.multiplies],
 *   is the same in the eliminator's copy, and where nothing gains the plain
 *   clausal form is within the bound times the number of leaves.
 *
 * Build and run with
 *   dune build test/definitional_split.exe && ./_build/default/test/definitional_split.exe *)

open Core
open Ast
open Ast.LogicOld
module PE = Preprocessing.PvarEliminator

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

let xs = List.init 3 ~f:(fun i -> Term.mk_var (Ident.Tvar (sprintf "x%d" i)) T_int.SInt)
let unknown_names = [ "P0"; "P1" ]
let unknowns = Set.Poly.of_list (List.map unknown_names ~f:(fun n -> Ident.Tvar n))

let rand_leaf st =
  let x = List.nth_exn xs (Random.State.int st 3) in
  match Random.State.int st 4 with
  | 0 | 1 ->
      let p = List.nth_exn unknown_names (Random.State.int st 2) in
      let a = Formula.mk_atom @@ Atom.mk_pvar_app (Ident.Pvar p) [ T_int.SInt ] [ x ] in
      if Random.State.bool st then a else Formula.mk_neg a
  | _ ->
      Formula.mk_atom
        (T_int.mk_gt x (T_int.mk_int (Z.of_int (Random.State.int st 2))))

let rec rand_fml st depth =
  if depth = 0 then rand_leaf st
  else
    let n = 2 + Random.State.int st 2 in
    let parts = List.init n ~f:(fun _ -> rand_fml st (depth - 1)) in
    (* an even depth is a disjunction, so the top is a clause of conjunctions *)
    if depth mod 2 = 1 then Formula.or_of parts else Formula.and_of parts

(* the distinct atoms of [phis], keyed by their printed form *)
let atoms_of phis =
  let rec go acc = function
    | Formula.Atom ((Atom.App _ as a), _) -> Set.add acc (Atom.str_of a)
    | Formula.Atom _ -> acc
    | Formula.UnaryOp (_, a, _) -> go acc a
    | Formula.BinaryOp (_, a, b, _) -> go (go acc a) b
    | _ -> failwith "atoms_of"
  in
  List.fold phis ~init:Set.Poly.empty ~f:go

let rec eval env = function
  | Formula.Atom (Atom.True _, _) -> true
  | Formula.Atom (Atom.False _, _) -> false
  | Formula.Atom (a, _) -> Map.Poly.find_exn env (Atom.str_of a)
  | Formula.UnaryOp (Formula.Not, a, _) -> not (eval env a)
  | Formula.BinaryOp (Formula.And, a, b, _) -> eval env a && eval env b
  | Formula.BinaryOp (Formula.Or, a, b, _) -> eval env a || eval env b
  | _ -> failwith "eval"

let assignments keys =
  let keys = Array.of_list keys in
  let n = Array.length keys in
  List.init (1 lsl n) ~f:(fun bits ->
      Map.Poly.of_alist_exn
        (Array.to_list (Array.mapi keys ~f:(fun i k -> (k, bits land (1 lsl i) <> 0)))))

let merge a b = Map.Poly.merge a b ~f:(fun ~key:_ -> function
  | `Left v | `Right v | `Both (v, _) -> Some v)

let is_def_atom s = String.is_prefix s ~prefix:"Dtest"

(* does [phis] imply [phi] for every value of every atom *)
let implies phis phi =
  let keys = Set.to_list (atoms_of (phi :: phis)) in
  List.for_all (assignments keys) ~f:(fun env ->
      (not (List.for_all phis ~f:(eval env))) || eval env phi)

(* wherever [phi] holds, do some values of the fresh atoms satisfy [phis] *)
let extends phi phis =
  let all = Set.to_list (atoms_of (phi :: phis)) in
  let defs, rest = List.partition_tf all ~f:is_def_atom in
  let dassign = assignments defs in
  List.for_all (assignments rest) ~f:(fun env ->
      (not (eval env phi))
      || List.exists dassign ~f:(fun denv ->
          List.for_all phis ~f:(eval (merge env denv))))

let mentions_def_neg phi =
  match phi with
  | Formula.BinaryOp (Formula.Or, Formula.UnaryOp (Formula.Not, Formula.Atom (a, _), _), _, _) ->
      is_def_atom (Atom.str_of a)
  | _ -> false

let rec drop_guard phi =
  match phi with
  | Formula.BinaryOp (Formula.Or, Formula.UnaryOp (Formula.Not, Formula.Atom (a, _), _), c, _)
    when is_def_atom (Atom.str_of a) ->
      drop_guard c
  | _ -> phi


(* Choose each fresh function ONCE, then quantify over both values of b. *)
let check_boolean_dependency () =
  let b = Ident.Tvar "universal_b" in
  let atom name = Formula.mk_atom @@ Atom.mk_pvar_app (Ident.Pvar name) [] [] in
  let bp = atom "universal_b" in
  let phi = Formula.mk_or (Formula.mk_and bp (atom "P0"))
      (Formula.mk_and (Formula.mk_neg bp) (atom "P1")) in
  let counter = ref 0 in
  let fresh () = incr counter; Ident.Pvar (sprintf "Dbool%d" !counter) in
  let phis, defs = PE.definitional_split ~bound:1 ~unknowns
      ~universals:(Set.Poly.singleton (b, T_bool.SBool)) ~fresh phi in
  check "Boolean dependency: both factors split" (List.length defs = 2);
  check "Boolean dependency: both fresh predicates take universal b"
    (List.for_all defs ~f:(fun (_, ss) -> Stdlib.(ss = [T_bool.SBool])));
  let rec value bval d1 d2 = function
    | Formula.Atom (Atom.App (Predicate.Var (p,_), args,_),_) ->
        let name = Ident.name_of_pvar p in
        if String.equal name "universal_b" then bval
        else if String.equal name "P0" || String.equal name "P1" then true
        else
          let mask = if String.equal name "Dbool1" then d1 else d2 in
          let index = match args with
            | [] -> 0
            | [Term.Var (x,_,_)] when Ident.tvar_equal x b -> if bval then 1 else 0
            | _ -> failwith "unexpected Boolean dependency argument" in
          mask land (1 lsl index) <> 0
    | Formula.Atom (Atom.True _,_) -> true
    | Formula.Atom (Atom.False _,_) -> false
    | Formula.UnaryOp (Formula.Not,a,_) -> not (value bval d1 d2 a)
    | Formula.BinaryOp (Formula.And,a,c,_) -> value bval d1 d2 a && value bval d1 d2 c
    | Formula.BinaryOp (Formula.Or,a,c,_) -> value bval d1 d2 a || value bval d1 d2 c
    | _ -> failwith "unexpected Boolean dependency formula" in
  check "Boolean dependency: original has one P/Q interpretation for all b"
    (List.for_all [false;true] ~f:(fun bval -> value bval 0 0 phi));
  let has_uniform_extension phis =
    List.exists (List.range 0 4) ~f:(fun d1 ->
      List.exists (List.range 0 4) ~f:(fun d2 ->
        List.for_all [false;true] ~f:(fun bval ->
          List.for_all phis ~f:(value bval d1 d2)))) in
  check "Boolean dependency: one fresh interpretation extends all b valuations"
    (has_uniform_extension phis);
  counter := 0;
  let missing_dependency, _ = PE.definitional_split ~bound:1 ~unknowns
      ~universals:Set.Poly.empty ~fresh phi in
  check "Boolean dependency: dropping the universal argument breaks extension"
    (not (has_uniform_extension missing_dependency))

let check_fresh_universal_collision () =
  let next = Atomic.get Ident.tvar_count in
  let universal = Ident.Tvar (sprintf "Dcnf%d" next) in
  let introduced = ref Set.Poly.empty in
  let fresh () =
    let p = PE.fresh_definitional_pvar
      ~unknown:(Set.mem unknowns)
      ~introduced:(Set.mem !introduced)
      ~universal:(Ident.tvar_equal universal) ~known:(fun _ -> false) () in
    introduced := Set.add !introduced (Ident.pvar_to_tvar p);
    p in
  let bp = Formula.mk_atom
    (Atom.mk_pvar_app (Ident.tvar_to_pvar universal) [] []) in
  let p name = Formula.mk_atom (Atom.mk_pvar_app (Ident.Pvar name) [] []) in
  let phi = Formula.mk_or (Formula.mk_and bp (p "P0"))
    (Formula.mk_and (Formula.mk_neg bp) (p "P1")) in
  let phis, defs = PE.definitional_split ~bound:1 ~unknowns
    ~universals:(Set.Poly.singleton (universal,T_bool.SBool)) ~fresh phi in
  check "fresh scope: neither auxiliary reuses universal name"
    (List.length defs = 2 && List.for_all defs ~f:(fun (p,_) ->
      not (Ident.tvar_equal (Ident.pvar_to_tvar p) universal)));
  check "fresh scope: the original nullary universal remains distinct"
    (List.exists phis ~f:(fun phi ->
      Set.mem (Formula.pred_sort_env_of phi)
        (Ident.tvar_to_pvar universal, [])));
  let current () = Ident.Tvar (sprintf "Dcnf%d" (Atomic.get Ident.tvar_count)) in
  let extra = current () in
  let inputs = Set.Poly.of_list
      [Map.Poly.empty, Formula.mk_true ();
       Map.Poly.singleton extra (T_int.SInt), Formula.mk_true ()] in
  let names = PE.definitional_universal_names inputs in
  check "fresh scope: other-clause universals included" (Set.mem names extra);
  let draw ~unknown ~introduced ~universal ~known =
    PE.fresh_definitional_pvar ~unknown ~introduced ~universal ~known ()
    |> Ident.pvar_to_tvar in
  let no _ = false in
  check "fresh scope: other-clause universal is skipped"
    (not (Ident.tvar_equal extra
      (draw ~unknown:no ~introduced:no ~universal:(Set.mem names) ~known:no)));
  let bound = current () in
  let quantified = Set.Poly.singleton
      (Map.Poly.empty, Formula.mk_forall [bound,T_bool.SBool] (Formula.mk_true ())) in
  check "fresh scope: quantified universals included"
    (Set.mem (PE.definitional_universal_names quantified) bound);
  let taken = current () in
  check "fresh scope: known function head skipped"
    (not (Ident.tvar_equal taken (draw ~unknown:no ~introduced:no
      ~universal:no ~known:(Ident.tvar_equal taken))));
  let taken = current () in
  check "fresh scope: existing unknown skipped"
    (not (Ident.tvar_equal taken (draw ~unknown:(Ident.tvar_equal taken)
      ~introduced:no ~universal:no ~known:no)));
  let taken = current () in
  check "fresh scope: introduced predicate skipped"
    (not (Ident.tvar_equal taken (draw ~unknown:no
      ~introduced:(Ident.tvar_equal taken) ~universal:no ~known:no)));
  let taken = current () in
  check "fresh scope: collision-free draw retains next spelling"
    (Ident.tvar_equal taken (draw ~unknown:no ~introduced:no ~universal:no ~known:no))


(* [~shared_args]: a fresh unknown takes only the variables its disjunct
   shares with the rest of the formula.  Checked exhaustively over Boolean
   universals [b0..b2] (nullary predicates in the formula, as the reader
   represents them) and nullary unknowns [P0], [P1]: for every reading of the
   unknowns, the input holds at every valuation iff ONE reading of the fresh
   unknowns (a table over their arguments, chosen before the valuation) makes
   every returned formula hold at every valuation.  This is the per-model
   equisatisfiability the split must keep, with the quantifier order explicit,
   which a single-valuation check cannot see. *)
let check_shared_args () =
  let bnames = [ "b0"; "b1"; "b2" ] in
  let universals =
    Set.Poly.of_list (List.map bnames ~f:(fun n -> (Ident.Tvar n, T_bool.SBool)))
  in
  let atom name = Formula.mk_atom @@ Atom.mk_pvar_app (Ident.Pvar name) [] [] in
  let lit st name = if Random.State.bool st then atom name else Formula.mk_neg (atom name) in
  let rand_leaf st =
    match Random.State.int st 5 with
    | 0 | 1 -> lit st (List.nth_exn unknown_names (Random.State.int st 2))
    | _ -> lit st (List.nth_exn bnames (Random.State.int st 3))
  in
  let rec rand st depth =
    if depth = 0 then rand_leaf st
    else
      let n = 2 + Random.State.int st 2 in
      let parts = List.init n ~f:(fun _ -> rand st (depth - 1)) in
      if depth % 2 = 0 then Formula.or_of parts else Formula.and_of parts
  in
  (* the value of [phi] at a valuation [bv] of the universals, a reading [pv]
     of the unknowns and tables [dv] of the fresh unknowns *)
  let rec value bv pv dv = function
    | Formula.Atom (Atom.App (Predicate.Var (p, _), args, _), _) -> (
        let name = Ident.name_of_pvar p in
        match List.Assoc.find bv ~equal:String.equal name with
        | Some v -> v
        | None -> (
            match List.Assoc.find pv ~equal:String.equal name with
            | Some v -> v
            | None ->
                let table = List.Assoc.find_exn dv ~equal:String.equal name in
                let index =
                  List.foldi args ~init:0 ~f:(fun i acc t ->
                      match t with
                      | Term.Var (x, _, _) ->
                          if List.Assoc.find_exn bv ~equal:String.equal
                               (Ident.name_of_tvar x)
                          then acc lor (1 lsl i)
                          else acc
                      | _ -> failwith "unexpected argument")
                in
                table land (1 lsl index) <> 0))
    | Formula.Atom (Atom.True _, _) -> true
    | Formula.Atom (Atom.False _, _) -> false
    | Formula.UnaryOp (Formula.Not, a, _) -> not (value bv pv dv a)
    | Formula.BinaryOp (Formula.And, a, c, _) -> value bv pv dv a && value bv pv dv c
    | Formula.BinaryOp (Formula.Or, a, c, _) -> value bv pv dv a || value bv pv dv c
    | _ -> failwith "unexpected formula"
  in
  let bools n = List.init (1 lsl n) ~f:(fun m -> List.init n ~f:(fun i -> m land (1 lsl i) <> 0)) in
  let valuations = List.map (bools 3) ~f:(List.zip_exn bnames) in
  let readings = List.map (bools 2) ~f:(List.zip_exn unknown_names) in
  let st = Random.State.make [| 20261030 |] in
  let cases = ref 0 and dropped = ref 0 in
  for _ = 1 to 300 do
    let phi = rand st (2 + Random.State.int st 2) in
    let counter = ref 0 in
    let fresh () = incr counter; Ident.Pvar (sprintf "Dsh%d" !counter) in
    let phis, defs =
      PE.definitional_split ~shared_args:true ~bound:1 ~unknowns ~universals ~fresh phi
    in
    (* the reduction's copy, same names drawn in the same order *)
    let counter' = ref 0 in
    let fresh' () = incr counter'; Ident.Pvar (sprintf "Dsh%d" !counter') in
    let phis', defs' =
      DefinitionalCnf.split ~shared_args:true ~bound:1 ~unknowns ~universals
        ~fresh:fresh' phi
    in
    check "shared args: the reduction's copy splits alike"
      (Stdlib.( = ) phis phis' && Stdlib.( = ) defs defs');
    counter := 0;
    let _, defs_all =
      PE.definitional_split ~bound:1 ~unknowns ~universals ~fresh phi
    in
    let bits = List.sum (module Int) defs ~f:(fun (_, ss) -> 1 lsl List.length ss) in
    if (not (List.is_empty defs)) && bits <= 14 then (
      incr cases;
      List.iter2_exn defs defs_all ~f:(fun (_, s1) (_, s2) ->
          check "shared args: no more arguments than all-free"
            (List.length s1 <= List.length s2);
          if List.length s1 < List.length s2 then incr dropped);
      (* every assignment of tables to the fresh unknowns *)
      let tables =
        List.fold defs ~init:[ [] ] ~f:(fun acc (p, ss) ->
            let n = 1 lsl (1 lsl List.length ss) in
            List.concat_map acc ~f:(fun dv ->
                List.init n ~f:(fun t -> (Ident.name_of_pvar p, t) :: dv)))
      in
      List.iter readings ~f:(fun pv ->
          let orig = List.for_all valuations ~f:(fun bv -> value bv pv [] phi) in
          let ext =
            List.exists tables ~f:(fun dv ->
                List.for_all valuations ~f:(fun bv ->
                    List.for_all phis ~f:(value bv pv dv)))
          in
          check "shared args: per-reading equisatisfiable" (Bool.equal orig ext)))
  done;
  (* integer variables: [x] is shared by both disjuncts and kept, [y] occurs
     in the first alone and is dropped *)
  let x = List.nth_exn xs 0 and y = List.nth_exn xs 1 in
  let app p t = Formula.mk_atom @@ Atom.mk_pvar_app (Ident.Pvar p) [ T_int.SInt ] [ t ] in
  let gt t n = Formula.mk_atom (T_int.mk_gt t (T_int.mk_int (Z.of_int n))) in
  let phi =
    Formula.mk_or
      (Formula.and_of [ gt x 0; gt y 0; app "P0" x ])
      (Formula.and_of [ Formula.mk_neg (gt x 0); app "P1" x ])
  in
  let counter = ref 0 in
  let fresh () = incr counter; Ident.Pvar (sprintf "Dint%d" !counter) in
  let _, defs =
    PE.definitional_split ~shared_args:true ~bound:1 ~unknowns
      ~universals:Set.Poly.empty ~fresh phi
  in
  check "shared args: integer case names both disjuncts" (List.length defs = 2);
  check "shared args: the shared integer variable is kept, the local one dropped"
    (List.for_all defs ~f:(fun (_, ss) -> List.length ss = 1));
  check "shared args: some cases checked" (!cases > 30);
  check "shared args: some argument dropped" (!dropped > 0);
  printf "shared args: cases=%d dropped=%d\n" !cases !dropped

let rec leaves = function
  | Formula.UnaryOp (_, a, _) -> leaves a
  | Formula.BinaryOp (_, a, b, _) -> leaves a + leaves b
  | _ -> 1

(* the gaining rule, on the random formulas of the main loop and on the
   proving side's shape *)
let check_gaining () =
  let universals =
    Set.Poly.of_list
      (List.map xs ~f:(function Term.Var (x, s, _) -> (x, s) | _ -> assert false))
  in
  let st = Random.State.make [| 20261031 |] in
  let cases = ref 0 and decided = ref 0 and fewer = ref 0 and nogain = ref 0 in
  for _ = 1 to 400 do
    let phi = rand_fml st (2 + Random.State.int st 3) in
    let bound = 1 + Random.State.int st 6 in
    let mk () =
      let counter = ref 0 in
      fun () ->
        incr counter;
        Ident.Pvar (sprintf "Dtest%d" !counter)
    in
    let phis, defs =
      DefinitionalCnf.split ~gain:true ~bound ~unknowns ~universals ~fresh:(mk ()) phi
    in
    let phis_e, defs_e =
      PE.definitional_split ~gain:true ~bound ~unknowns ~universals ~fresh:(mk ()) phi
    in
    check "gain: the eliminator's copy splits alike"
      (Stdlib.( = ) phis phis_e && Stdlib.( = ) defs defs_e);
    let _, defs_f =
      DefinitionalCnf.split ~fewest:true ~bound ~unknowns ~universals ~fresh:(mk ()) phi
    in
    incr cases;
    check "gain: no more fresh unknowns than the fewest rule"
      (List.length defs <= List.length defs_f);
    if List.length defs < List.length defs_f then incr fewer;
    check "gain: multiplies iff something is named"
      (Bool.equal
         (DefinitionalCnf.multiplies ~bound ~unknowns phi)
         (not (List.is_empty defs)));
    let unknowns' =
      Set.union unknowns
        (Set.Poly.of_list (List.map defs ~f:(fun (p, _) -> Ident.pvar_to_tvar p)))
    in
    List.iter phis ~f:(fun psi ->
        check "gain: a returned formula within the bound"
          (DefinitionalCnf.predicted_cnf_clauses unknowns' psi <= bound));
    if List.is_empty defs then (
      incr nogain;
      check "gain: nothing gains, so the plain form is within bound x leaves"
        (DefinitionalCnf.predicted_cnf_clauses unknowns phi <= bound * leaves phi));
    if Set.length (atoms_of (phi :: phis)) <= 16 then (
      incr decided;
      check "gain: returned formulas imply the input" (implies phis phi);
      check "gain: the input extends to the returned formulas" (extends phi phis))
  done;
  (* the proving side: [not U(x0) \/ /\_i (not (x_i > 0) \/ P1(x_i))], one
     clause beside a conjunction of six: nothing gains, so nothing is named,
     and the fewest rule names the conjunction *)
  let app p t = Formula.mk_atom @@ Atom.mk_pvar_app (Ident.Pvar p) [ T_int.SInt ] [ t ] in
  let gt t n = Formula.mk_atom (T_int.mk_gt t (T_int.mk_int (Z.of_int n))) in
  let x0 = List.nth_exn xs 0 in
  let conj =
    Formula.and_of
      (List.init 6 ~f:(fun i ->
           Formula.mk_or
             (Formula.mk_neg (gt (List.nth_exn xs (i % 3)) i))
             (app "P1" (List.nth_exn xs ((i + 1) % 3)))))
  in
  let phi = Formula.mk_or (Formula.mk_neg (app "P0" x0)) conj in
  let counter = ref 0 in
  let fresh () = incr counter; Ident.Pvar (sprintf "Dprv%d" !counter) in
  let phis, defs = DefinitionalCnf.split ~gain:true ~bound:2 ~unknowns ~universals ~fresh phi in
  check "gain: the proving side names nothing" (List.is_empty defs);
  check "gain: the proving side is distributed into its six clauses"
    (List.length phis = 6);
  check "gain: the proving side does not multiply"
    (not (DefinitionalCnf.multiplies ~bound:2 ~unknowns phi));
  let _, defs_f = DefinitionalCnf.split ~fewest:true ~bound:2 ~unknowns ~universals ~fresh phi in
  check "gain: the fewest rule names the proving side's conjunction"
    (List.length defs_f = 1);
  (* a real product is still named: three conjunctions of two *)
  let pair i =
    Formula.mk_and (gt (List.nth_exn xs i) 0) (app "P0" (List.nth_exn xs i))
  in
  let phi3 = Formula.or_of [ pair 0; pair 1; pair 2 ] in
  let _, defs3 = DefinitionalCnf.split ~gain:true ~bound:2 ~unknowns ~universals ~fresh phi3 in
  check "gain: a product of three pairs is named" (not (List.is_empty defs3));
  check "gain: some formulas name fewer than the fewest rule" (!fewer > 0);
  check "gain: some formulas name nothing" (!nogain > 0);
  printf "gain: cases=%d decided=%d fewer-than-fewest=%d nothing-named=%d\n"
    !cases !decided !fewer !nogain

let () =
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--fresh-only") then (
    check_fresh_universal_collision ();
    printf "fresh scope: %d ok, %d violations\n" !ok !bad;
    exit (if !bad = 0 then 0 else 1));
  check_boolean_dependency ();
  check_shared_args ();
  check_gaining ();
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--boolean-only") then (
    printf "Boolean dependency: %d ok, %d violations\n" !ok !bad;
    exit (if !bad = 0 then 0 else 1));
  check_fresh_universal_collision ();
  let st = Random.State.make [| 20261010 |] in
  let cases = ref 0 and split = ref 0 and fresh_total = ref 0 in
  let mut_defs = ref 0 and mut_guards = ref 0 in
  let fewer = ref 0 and fewest_cases = ref 0 in
  for _ = 1 to 400 do
    let phi = rand_fml st (2 + Random.State.int st 3) in
    let bound = 1 + Random.State.int st 6 in
    let predicted = PE.predicted_cnf_clauses unknowns phi in
    let counter = ref 0 in
    let fresh () =
      incr counter;
      Ident.Pvar (sprintf "Dtest%d" !counter)
    in
    let phis, defs = PE.definitional_split ~bound ~unknowns
      ~universals:(Set.Poly.of_list
        (List.map xs ~f:(function Term.Var (x, s, _) -> (x,s) | _ -> assert false)))
      ~fresh phi in
    (* the copy in [Ast.DefinitionalCnf] that a fixpoint-logic reduction
       calls must give the same count and the same formulas and definitions,
       drawn in the same order *)
    let counter' = ref 0 in
    let fresh' () =
      incr counter';
      Ident.Pvar (sprintf "Dtest%d" !counter')
    in
    let phis', defs' = DefinitionalCnf.split ~bound ~unknowns
      ~universals:(Set.Poly.of_list
        (List.map xs ~f:(function Term.Var (x, s, _) -> (x,s) | _ -> assert false)))
      ~fresh:fresh' phi in
    check "the reduction's copy predicts the same count"
      (DefinitionalCnf.predicted_cnf_clauses unknowns phi = predicted);
    check "the reduction's copy splits alike"
      (Stdlib.( = ) phis phis' && Stdlib.( = ) defs defs');
    (* the reduction's variant naming the fewest disjuncts: the same contract,
       and never more fresh unknowns than the plain split *)
    let counter_f = ref 0 in
    let fresh_f () =
      incr counter_f;
      Ident.Pvar (sprintf "Dtest%d" !counter_f)
    in
    let phis_f, defs_f = DefinitionalCnf.split ~fewest:true ~bound ~unknowns
      ~universals:(Set.Poly.of_list
        (List.map xs ~f:(function Term.Var (x, s, _) -> (x,s) | _ -> assert false)))
      ~fresh:fresh_f phi in
    check "fewest: no more fresh unknowns than the plain split"
      (List.length defs_f <= List.length defs);
    if List.length defs_f < List.length defs then incr fewer;
    let unknowns_f =
      Set.union unknowns
        (Set.Poly.of_list (List.map defs_f ~f:(fun (p, _) -> Ident.pvar_to_tvar p)))
    in
    List.iter phis_f ~f:(fun psi ->
        check "fewest: a returned formula within the bound"
          (DefinitionalCnf.predicted_cnf_clauses unknowns_f psi <= bound));
    if Set.length (atoms_of (phi :: phis_f)) <= 16 then (
      incr fewest_cases;
      check "fewest: returned formulas imply the input" (implies phis_f phi);
      check "fewest: the input extends to the returned formulas"
        (extends phi phis_f));
    let natoms = Set.length (atoms_of (phi :: phis)) in
    if natoms <= 16 then (
      incr cases;
      if predicted <= bound then
        check "within the bound: the formula alone"
          (List.length phis = 1 && List.is_empty defs
          && Stdlib.( == ) (List.hd_exn phis) phi)
      else (
        incr split;
        fresh_total := !fresh_total + List.length defs;
        let exi_senv =
          Map.Poly.of_alist_exn
            (List.map unknown_names ~f:(fun n -> (Ident.Tvar n, T_bool.SBool))
            @ List.map defs ~f:(fun (p, _) -> (Ident.pvar_to_tvar p, T_bool.SBool)))
        in
        let unknowns' = Map.key_set exi_senv in
        List.iter phis ~f:(fun psi ->
            let c = PE.predicted_cnf_clauses unknowns' psi in
            check "a returned formula within the bound" (c <= bound);
            check "its clausal form within the prediction"
              (Set.length (Formula.cnf_of exi_senv psi) <= c));
        check "returned formulas imply the input" (implies phis phi);
        check "the input extends to the returned formulas" (extends phi phis);
        (* mutants *)
        let no_defs = List.filter phis ~f:(Fn.non mentions_def_neg) in
        if (not (List.is_empty defs)) && not (implies no_defs phi) then incr mut_defs;
        let no_guards = List.map phis ~f:drop_guard in
        if (not (List.is_empty defs)) && not (extends phi no_guards) then
          incr mut_guards))
  done;
  check "some cases split" (!split > 50);
  check "the definition-dropping mutant is caught" (!mut_defs > 0);
  check "the guard-dropping mutant is caught" (!mut_guards > 0);
  printf
    "cases=%d split=%d fresh_unknowns=%d mutant_no_defs_caught=%d \
     mutant_no_guards_caught=%d\n"
    !cases !split !fresh_total !mut_defs !mut_guards;
  check "fewest names fewer somewhere" (!fewer > 0);
  printf "fewest: decided cases=%d with fewer fresh unknowns=%d\n" !fewest_cases
    !fewer;
  printf "%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
