(* Does the ground split of a MuStrat strategy check keep its contract: a
   counter-play it composes is a derivation of the check's own clauses, and
   nothing is composed when some atom of every goal is not derived?

   Checked here, on small CHC systems shaped like a strategy check whose
   checked side has ground term alternatives (each named by a nullary
   predicate [A_i] defined by [U(g_i) => A_i], the goal needing all of them):
   - a two-phase loop whose four alternatives each need tens of steps is split
     into four leaves, all derived, and the composed tree is a derivation: at
     every node, Z3 finds the node's clause (one of the problem's) satisfiable
     with its head fixed to the node's arguments and its body atoms to the
     children's, the leaves of the tree are facts, and the root applies a goal
     clause;
   - the counter-play written in Spacer's form reads back to the same tree
     (predicate, arguments and children at every node) by a reader written
     like the refinement's;
   - an alternative that cannot be derived (its chain never reaches the base
     case, or its predicate has no clause) yields no counter-play, the other
     alternatives still being counted as derived;
   - of two goals, one with an underivable atom, the other is used;
   - a goal with a variable is not of the shape;
   - a bound on the Z3 questions ([bounded_ask]) passes at most that many,
     leaves a split by matching alone unchanged with no question asked, and
     turns a split that needs more questions into no counter-play;
   - mutation: a tree with one argument changed, or one child dropped, fails
     the same validation, so the validation can fail.

   Build and run from the repository root with
     dune build test/ground_goals.exe && ./_build/default/test/ground_goals.exe *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld
module G = MuStrat.GroundGoals

let ok = ref 0
let bad = ref 0

let expect label b =
  if b then (
    incr ok;
    printf "ok   %s\n" label)
  else (
    incr bad;
    printf "FAIL %s\n" label)

let fixture text =
  let file = Filename_unix.temp_file "ground_goals" ".smt2" in
  Out_channel.write_all file ~data:text;
  let pcsp =
    PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:false file
  in
  Sys_unix.remove file;
  pcsp

(* [U x y]: exits when [x < 0]; for [y <= b] [x] rises, above [b] it falls,
   [y] rising at every step -- the dual check of a two-phase loop.  With
   [stuck] the falling phase rises instead, so no start with [y > b] ever
   exits. *)
let loop_clauses ~b ~stuck =
  sprintf
    "(declare-fun U (Int Int) Bool)\n\
     (assert (forall ((x Int) (y Int)) (=> (< x 0) (U x y))))\n\
     (assert (forall ((x Int) (y Int)) (=> (and (>= x 0) (<= y %d) (U (+ x 1) \
     (+ y 1))) (U x y))))\n\
     (assert (forall ((x Int) (y Int)) (=> (and (>= x 0) (> y %d) (U (%s x 1) \
     (+ y 1))) (U x y))))\n"
    b b
    (if stuck then "+" else "-")

let alternatives starts =
  String.concat
  @@ List.mapi starts ~f:(fun i (x, y) ->
      sprintf "(declare-fun A%d () Bool)\n(assert (=> (U %d %d) A%d))\n" i x y i)

let goal n =
  sprintf
    "(declare-fun G () Bool)\n(assert (=> (and %s) G))\n(assert (=> G false))\n"
    (String.concat ~sep:" " (List.init n ~f:(sprintf "A%d")))

let problem ?(extra = "") ~b ~stuck starts =
  fixture
    ("(set-logic HORN)\n" ^ loop_clauses ~b ~stuck ^ alternatives starts
    ^ goal (List.length starts)
    ^ extra)

let clauses_exn pcsp =
  match G.clauses_of_problem pcsp with
  | Some cs -> cs
  | None -> failwith "not clausal"

(* Z3's satisfiability of [phi], independent of the evaluator the search
   checks its instances with. *)
let sat phi =
  match
    Z3Smt.Z3interface.check_sat ~timeout:(Some 5000) ~id:None (get_fenv ())
      [ phi ]
  with
  | `Sat _ -> true
  | _ -> false

(* [valid_derivation clauses root]: the tree is a derivation of [query!0]
   from [clauses].  Every node's clause is one of [clauses] (by physical
   equality) with as many body atoms as children, each body atom over the
   child's predicate; its constraint is satisfiable with the head equal to the
   node's arguments and each body atom's arguments equal to its child's. *)
let valid_derivation clauses (root : G.node) =
  let rec node ~is_root (n : G.node) =
    let c = n.clause in
    List.exists clauses ~f:(fun c' -> phys_equal c c')
    && List.length c.body = List.length n.children
    && (match c.head with
      | None -> is_root
      | Some (p, _, _) -> (not is_root) && Ident.pvar_equal p n.pvar)
    && List.for_all2_exn c.body n.children ~f:(fun (p, _, _) (ch : G.node) ->
        Ident.pvar_equal p ch.pvar)
    && (let eqs ts vs = List.map2_exn ts vs ~f:Formula.eq in
        let head_eqs =
          match c.head with None -> [] | Some (_, _, ts) -> eqs ts n.args
        in
        let body_eqs =
          List.concat
            (List.map2_exn c.body n.children ~f:(fun (_, _, ts) ch ->
                 eqs ts ch.G.args))
        in
        sat (Formula.and_of ((c.constr :: head_eqs) @ body_eqs)))
    && List.for_all n.children ~f:(node ~is_root:false)
  in
  node ~is_root:true root

(* A reader of [G.to_cex]'s form written like the refinement's: [mp]'s first
   argument is the root's [hyper-res], whose arguments are the [asserted]
   clause, the children's [hyper-res] terms and the conclusion. *)
type tree = T of Ident.pvar * Term.t list * tree list

let rec read_hres t =
  let fvar, _, _, ts, _ = Term.let_fvar_app t in
  assert (String.equal (Ident.name_of_tvar fvar) "hyper-res");
  match ts with
  | asserted :: rest ->
      let a, _, _, _, _ = Term.let_fvar_app asserted in
      assert (String.equal (Ident.name_of_tvar a) "asserted");
      let kids, con = List.split_n rest (List.length rest - 1) in
      let con = T_bool.let_formula (List.hd_exn con) in
      let pvar, args =
        match fst (Formula.let_atom con) with
        | Atom.App (Predicate.Var (p, _), args, _) -> (p, args)
        | _ -> failwith "conclusion"
      in
      T (pvar, args, List.map kids ~f:read_hres)
  | [] -> failwith "hyper-res"

let rec same_tree (T (pvar, args, kids)) (n : G.node) =
  Ident.pvar_equal pvar n.pvar
  && List.equal Stdlib.( = )
       (List.map args ~f:Term.str_of)
       (List.map n.args ~f:Term.str_of)
  && List.length kids = List.length n.children
  && List.for_all2_exn kids n.children ~f:same_tree

let reads_back root =
  try
    let t, _, _ = Formula.let_eq (G.to_cex root) in
    let fvar, _, _, ts, _ = Term.let_fvar_app t in
    String.equal (Ident.name_of_tvar fvar) "mp"
    && List.length ts = 3
    && same_tree (read_hres (List.hd_exn ts)) root
  with exn when not (Common.Timer.is_async exn) -> false

let split ?(budget = 5000) clauses = G.split ~ask:G.ask_z3 ~budget clauses

let rec depth (n : G.node) =
  1 + List.fold n.children ~init:0 ~f:(fun a c -> Int.max a (depth c))

let () =
  (* 1. four alternatives, each derived *)
  let starts = [ (1, 1); (2, 1); (-1, 22); (0, 22) ] in
  let cs = clauses_exn (problem ~b:20 ~stuck:false starts) in
  (match split cs with
  | G.Derived { leaves; derived; root } ->
      expect "four alternatives: four leaves, four derived"
        (leaves = 4 && derived = 4);
      expect
        (sprintf "four alternatives: a chain of %d steps derived" (depth root))
        (depth root > 40);
      expect "four alternatives: the composed tree is a derivation"
        (valid_derivation cs root);
      expect "four alternatives: the counter-play reads back to the tree"
        (reads_back root);
      (* mutation: an argument changed somewhere deep, or a child dropped *)
      let rec mutate_arg (n : G.node) =
        match n.children with
        | [] ->
            {
              n with
              args =
                List.map n.args ~f:(fun t ->
                    T_int.mk_add t (T_int.mk_int (Z.of_int 1000)));
            }
        | c :: rest -> { n with children = mutate_arg c :: rest }
      in
      expect "mutation: a changed argument fails the validation"
        (not (valid_derivation cs (mutate_arg root)));
      expect "mutation: a dropped child fails the validation"
        (not
           (valid_derivation cs
              { root with children = List.tl_exn root.children }))
  | _ -> expect "four alternatives: derived" false);
  (* 2. one alternative stuck in a phase that never exits *)
  let cs = clauses_exn (problem ~b:20 ~stuck:true [ (-1, 5); (0, 30) ]) in
  (match split ~budget:500 cs with
  | G.Undecided { leaves; derived; _ } ->
      expect "stuck alternative: no counter-play, one of two derived"
        (leaves = 2 && derived = 1)
  | _ -> expect "stuck alternative: undecided" false);
  (* 3. an alternative over a predicate with no clause *)
  let cs =
    clauses_exn
      (fixture
         "(set-logic HORN)\n\
          (declare-fun V (Int) Bool)\n\
          (declare-fun W (Int) Bool)\n\
          (assert (forall ((x Int)) (=> (> x 0) (W x))))\n\
          (declare-fun A0 () Bool)\n\
          (declare-fun A1 () Bool)\n\
          (assert (=> (V 1) A0))\n\
          (assert (=> (W 1) A1))\n\
          (declare-fun G () Bool)\n\
          (assert (=> (and A0 A1) G))\n\
          (assert (=> G false))\n")
  in
  (match split cs with
  | G.Undecided { leaves; derived; _ } ->
      expect "no clause: no counter-play" (leaves = 2 && derived = 1)
  | _ -> expect "no clause: undecided" false);
  (* 4. two goals: the second's atoms are derived *)
  let cs =
    clauses_exn
      (fixture
         "(set-logic HORN)\n\
          (declare-fun V (Int) Bool)\n\
          (declare-fun W (Int) Bool)\n\
          (assert (forall ((x Int)) (=> (> x 0) (W x))))\n\
          (assert (forall ((x Int)) (=> (and (> x 0) (W (- x 1))) (W x))))\n\
          (assert (=> (and (V 1) (W 2)) false))\n\
          (assert (=> (and (W 3) (W 4)) false))\n")
  in
  (match split cs with
  | G.Derived { root; _ } ->
      expect "two goals: the derivable one is used"
        (valid_derivation cs root
        && List.equal String.equal
             (List.map root.children ~f:(fun n ->
                  String.concat_map_list ~sep:"," n.args ~f:Term.str_of))
             [ "3"; "4" ])
  | _ -> expect "two goals: derived" false);
  (* 5. a goal with a variable *)
  let cs =
    clauses_exn
      (fixture
         "(set-logic HORN)\n\
          (declare-fun W (Int) Bool)\n\
          (assert (forall ((x Int)) (=> (> x 0) (W x))))\n\
          (assert (forall ((x Int)) (=> (and (W x) (> x 5)) false)))\n")
  in
  expect "a goal with a variable: not the shape"
    (match split cs with G.Not_shape -> true | _ -> false);
  (* 6. [bounded_ask]: the bound on Z3 questions removes derivations and never
     adds one *)
  let calls = ref 0 in
  let stub _ =
    incr calls;
    None
  in
  let ask, n = G.bounded_ask ~max:2 stub in
  List.iter [ 1; 2; 3; 4 ] ~f:(fun _ -> ignore (ask (Formula.mk_true ())));
  expect "bounded ask: two of four calls passed on" (!calls = 2 && !n = 2);
  let ask, n = G.bounded_ask G.ask_z3 in
  ignore (ask (Formula.mk_true ()));
  ignore (ask (Formula.mk_true ()));
  expect "bounded ask: no bound passes every call" (!n = 2);
  (* the two-phase loop binds every variable in each head: split with no
     question at all *)
  let cs =
    clauses_exn (problem ~b:20 ~stuck:false [ (1, 1); (2, 1); (-1, 22) ])
  in
  let ask, n = G.bounded_ask ~max:0 G.ask_z3 in
  (match G.split ~ask ~budget:5000 cs with
  | G.Derived { root; derived; _ } ->
      expect "bound 0, matching only: derived with no question"
        (derived = 3 && !n = 0 && valid_derivation cs root)
  | _ -> expect "bound 0, matching only: derived" false);
  (* a step whose body variable the head does not bind needs Z3 *)
  let cs =
    clauses_exn
      (fixture
         "(set-logic HORN)\n\
          (declare-fun W (Int) Bool)\n\
          (assert (forall ((x Int)) (=> (<= x 0) (W x))))\n\
          (assert (forall ((x Int) (z Int)) (=> (and (> x 0) (< z x) (>= z (- \
          x 2)) (W z)) (W x))))\n\
          (declare-fun A0 () Bool)\n\
          (assert (=> (W 5) A0))\n\
          (declare-fun G () Bool)\n\
          (assert (=> A0 G))\n\
          (assert (=> G false))\n")
  in
  let ask, n = G.bounded_ask G.ask_z3 in
  (match G.split ~ask ~budget:5000 cs with
  | G.Derived { root; _ } ->
      expect "a step through Z3, unbounded: derived, asking"
        (!n > 0 && valid_derivation cs root)
  | _ -> expect "a step through Z3, unbounded: derived" false);
  let ask, n = G.bounded_ask ~max:2 G.ask_z3 in
  (match G.split ~ask ~budget:5000 cs with
  | G.Undecided { leaves; derived; _ } ->
      expect "a step through Z3, bound 2: undecided, two questions"
        (leaves = 1 && derived = 0 && !n = 2)
  | _ -> expect "a step through Z3, bound 2: undecided" false);
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
