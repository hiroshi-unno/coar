(* Does [PCSP.Problem.elim_fn_feeding_fn_predicate] drop a functional witness
 * exactly when that is equisatisfiable?
 *
 * The step drops every atom of a functional unknown [P] when, at every
 * occurrence, [P] is a body atom whose result variable [y] occurs only as a
 * whole input argument of other functional body atoms [Q], each [Q] fed by
 * [P] at the same positions at every one of its occurrences and given all of
 * [P]'s inputs.
 *
 * Checked:
 * - hand cases: the shape is dropped (also when resolution has copied the
 *   clause, so that [Q] occurs in two clauses); it is kept when [y] reaches
 *   the pure part, when [Q] lacks one of [P]'s inputs, when [y] is [Q]'s
 *   result, when [Q] occurs once more without [P], when [Q] is fed at
 *   different positions in two clauses, and when [P] occurs in a head;
 * - random cases over the Booleans, where satisfiability of a problem whose
 *   unknowns are all total functions can be decided by enumerating them: the
 *   problem and its reduction (the dropped unknown's atoms removed) are both
 *   satisfiable or both not;
 * - mutation: a reduction that drops every functional body atom whose result
 *   avoids the pure part and the ordinary atoms, without the conditions on
 *   its users, is caught by the same enumeration on the same random cases.
 *
 * Build and run with
 *   dune build test/fn_feeding_fn.exe && ./_build/default/test/fn_feeding_fn.exe *)

open Core
open Ast

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

(* a clause skeleton: body atoms of functional unknowns over Boolean
   variables (the last argument is the result), and a pure part in
   disjunctive normal form over literals *)
type atom = { f : string; args : string list }
type clause = { body : atom list; pure : (string * bool) list list }

let arity = function "P" -> 2 | "Q" -> 3 | "R" -> 2 | _ -> assert false
let tv s = Ident.Tvar s
let bvar x = Logic.Term.mk_var (tv x)

let fml_of { body; pure } =
  let neg t = Logic.BoolTerm.neg_of t in
  Logic.BoolTerm.or_of
    (List.map body ~f:(fun { f; args } ->
         neg (Logic.Term.mk_var_app (tv f) (List.map args ~f:bvar)))
    @ List.map pure ~f:(fun lits ->
        Logic.BoolTerm.and_of
          (List.map lits ~f:(fun (x, b) -> if b then bvar x else neg (bvar x)))))

let vars_of cls =
  List.dedup_and_sort ~compare:String.compare
  @@ List.concat_map cls ~f:(fun { body; pure } ->
      List.concat_map body ~f:(fun a -> a.args)
      @ List.concat_map pure ~f:(List.map ~f:fst))

let problem cls =
  let fns =
    List.dedup_and_sort ~compare:String.compare
    @@ List.concat_map cls ~f:(fun c -> List.map c.body ~f:(fun a -> a.f))
  in
  let senv =
    Map.Poly.of_alist_exn
    @@ List.map fns ~f:(fun f ->
        ( tv f,
          Logic.Sort.mk_fun
            (List.init (arity f) ~f:(fun _ -> Logic.BoolTerm.SBool)
            @ [ Logic.BoolTerm.SBool ]) ))
  in
  let kind_map = Map.Poly.map senv ~f:(fun _ -> Kind.FN) in
  let params = PCSP.Params.make ~kind_map senv in
  PCSP.Problem.of_formulas ~params
    (Set.Poly.of_list
    @@ List.map cls ~f:(fun c ->
        ( Map.Poly.of_alist_exn
            (List.map (vars_of [ c ]) ~f:(fun x -> (tv x, Logic.BoolTerm.SBool))),
          fml_of c )))

(* the functional unknowns still applied anywhere in the problem *)
let applied pcsp =
  Set.fold (PCSP.Problem.formulas_of pcsp) ~init:String.Set.empty
    ~f:(fun acc (_, phi) ->
      Set.fold (Logic.ExtTerm.fvs_of phi) ~init:acc ~f:(fun acc v ->
          let n = Ident.name_of_tvar v in
          if List.mem [ "P"; "Q"; "R" ] n ~equal:String.equal then Set.add acc n
          else acc))

let dropped cls =
  let before = applied (problem cls) in
  let after =
    applied (PCSP.Problem.elim_fn_feeding_fn_predicate (problem cls))
  in
  Set.to_list (Set.diff before after)

(* satisfiability by enumeration: every total function for every unknown *)
let sat cls =
  let fns =
    List.dedup_and_sort ~compare:String.compare
    @@ List.concat_map cls ~f:(fun c -> List.map c.body ~f:(fun a -> a.f))
  in
  let vars = vars_of cls in
  let assigns =
    List.fold vars ~init:[ [] ] ~f:(fun acc x ->
        List.concat_map acc ~f:(fun m -> [ (x, false) :: m; (x, true) :: m ]))
  in
  let tables f =
    (* a function of [arity f - 1] Boolean inputs, as a bit table *)
    let n = arity f - 1 in
    List.init (1 lsl (1 lsl n)) ~f:(fun bits -> (f, (n, bits)))
  in
  let interps =
    List.fold fns ~init:[ [] ] ~f:(fun acc f ->
        List.concat_map acc ~f:(fun m -> List.map (tables f) ~f:(fun t -> t :: m)))
  in
  let holds interp m { body; pure } =
    let v x = List.Assoc.find_exn m x ~equal:String.equal in
    let atom_true { f; args } =
      let n, bits = List.Assoc.find_exn interp f ~equal:String.equal in
      let ins, out = List.split_n args n in
      let idx =
        List.foldi ins ~init:0 ~f:(fun i acc x ->
            if v x then acc lor (1 lsl i) else acc)
      in
      Bool.equal (bits land (1 lsl idx) <> 0) (v (List.hd_exn out))
    in
    List.exists body ~f:(Fn.non atom_true)
    || List.exists pure ~f:(List.for_all ~f:(fun (x, b) -> Bool.equal (v x) b))
  in
  List.exists interps ~f:(fun interp ->
      List.for_all cls ~f:(fun c ->
          List.for_all assigns ~f:(fun m -> holds interp m c)))

let remove fs cls =
  List.map cls ~f:(fun c ->
      {
        c with
        body =
          List.filter c.body ~f:(fun a ->
              not (List.mem fs a.f ~equal:String.equal));
      })

let p a y = { f = "P"; args = [ a; y ] }
let q a b w = { f = "Q"; args = [ a; b; w ] }
let lit x = [ [ (x, true) ] ]

let () =
  let base = { body = [ p "x" "y"; q "y" "x" "w" ]; pure = lit "w" } in
  check "the feeding shape is dropped"
    Stdlib.(dropped [ base ] = [ "P" ]);
  check "a copied clause (Q in two clauses, fed alike) is dropped"
    Stdlib.(
      dropped
        [
          base;
          { body = [ p "u" "v"; q "v" "u" "z" ]; pure = [ [ ("z", false) ] ] };
        ]
      = [ "P" ]);
  check "y in the pure part is kept"
    Stdlib.(
      dropped [ { base with pure = [ [ ("w", true); ("y", true) ] ] } ] = []);
  check "a user missing one of P's inputs is kept"
    Stdlib.(dropped [ { body = [ p "x" "y"; q "y" "z" "w" ]; pure = lit "w" } ] = []);
  check "y as the user's result is kept"
    Stdlib.(dropped [ { body = [ p "x" "y"; q "x" "w" "y" ]; pure = lit "w" } ] = []);
  check "a user applied once more without P is kept"
    Stdlib.(dropped [ base; { body = [ q "a" "b" "c" ]; pure = lit "c" } ] = []);
  check "a user fed at different positions is kept"
    Stdlib.(
      dropped [ base; { body = [ p "u" "v"; q "u" "v" "z" ]; pure = lit "z" } ]
      = []);
  (* why the user must be fed at every occurrence: with [Q] also constrained
     unfed, [Q(a, b) := a] and [P] constantly true solve the problem, while
     dropping [P] asks [Q(y, x) = true] for every [y] *)
  let unfed =
    [
      base;
      { body = [ q "a" "b" "c" ]; pure = [ [ ("c", true); ("a", true) ]; [ ("c", false); ("a", false) ] ] };
    ]
  in
  check "an unfed occurrence makes the drop unsound, and it is kept"
    (sat unfed && (not (sat (remove [ "P" ] unfed))) && List.is_empty (dropped unfed));
  (* a head occurrence: [P(x, y)] positive, written as the pure part cannot
     carry it, so it is built as a formula directly *)
  let head_pcsp =
    let pr = problem [ base ] in
    let extra =
      ( Map.Poly.of_alist_exn [ (tv "s", Logic.BoolTerm.SBool); (tv "t", Logic.BoolTerm.SBool) ],
        Logic.Term.mk_var_app (tv "P") [ bvar "s"; bvar "t" ] )
    in
    PCSP.Problem.of_formulas ~params:(PCSP.Problem.params_of pr)
      (Set.add (PCSP.Problem.formulas_of pr) extra)
  in
  check "P applied in a head is kept"
    (Set.mem
       (applied (PCSP.Problem.elim_fn_feeding_fn_predicate head_pcsp))
       "P");
  (* random cases *)
  let rnd = Random.State.make [| 20261003 |] in
  let pick l = List.nth_exn l (Random.State.int rnd (List.length l)) in
  let vs = [ "x"; "y"; "z"; "w" ] in
  let rand_pure () =
    List.init (1 + Random.State.int rnd 2) ~f:(fun _ ->
        List.init (1 + Random.State.int rnd 2) ~f:(fun _ ->
            (pick [ "x"; "z"; "w"; "w"; "y" ], Random.State.bool rnd)))
  in
  let rand_clause () =
    (* perturbations of the feeding shape *)
    let a () = if Random.State.int rnd 4 = 0 then pick vs else "x" in
    let body =
      [ p (a ()) "y" ]
      @ (if Random.State.int rnd 5 = 0 then [] else [ q (if Random.State.int rnd 5 = 0 then pick vs else "y") (a ()) (if Random.State.int rnd 6 = 0 then pick vs else "w") ])
      @ (if Random.State.int rnd 4 = 0 then [ { f = "R"; args = [ pick vs; pick vs ] } ] else [])
    in
    { body; pure = rand_pure () }
  in
  let cases =
    List.init 300 ~f:(fun _ -> List.init (1 + Random.State.int rnd 2) ~f:(fun _ -> rand_clause ()))
  in
  let fired = ref 0 and agree = ref 0 and disagree = ref 0 in
  let naive_caught = ref 0 in
  List.iter cases ~f:(fun cls ->
      let d = dropped cls in
      if not (List.is_empty d) then incr fired;
      if Bool.equal (sat cls) (sat (remove d cls)) then incr agree
      else (
        incr disagree;
        printf "  disagreement on a case dropping %s\n"
          (String.concat ~sep:"," d));
      (* the mutant: drop every functional body atom whose result avoids the
         pure part, whatever its users are *)
      let naive =
        List.filter [ "P"; "Q"; "R" ] ~f:(fun f ->
            List.exists cls ~f:(fun c -> List.exists c.body ~f:(fun a -> String.equal a.f f))
            && List.for_all cls ~f:(fun c ->
                List.for_all c.body ~f:(fun a ->
                    (not (String.equal a.f f))
                    ||
                    let y = List.last_exn a.args in
                    (not
                       (List.exists c.pure
                          ~f:(List.exists ~f:(fun (x, _) -> String.equal x y))))
                    && not (List.mem (List.drop_last_exn a.args) y ~equal:String.equal))))
      in
      if not (Bool.equal (sat cls) (sat (remove naive cls))) then incr naive_caught);
  check
    (sprintf "random cases: the step fired on %d of 300 and agrees on all (%d agree, %d disagree)"
       !fired !agree !disagree)
    (!disagree = 0 && !fired > 0);
  check
    (sprintf "mutation: the unconditioned drop is caught on %d case(s)" !naive_caught)
    (!naive_caught > 0);
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
