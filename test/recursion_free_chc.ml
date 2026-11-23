(* Does [RecursionFreeChc.solve] give solutions of recursion-free Horn clause
   systems, and only solutions?  Every [Solved theta] is checked here,
   independently of the solver's own check: each predicate's formula
   mentions only its parameters, and every clause with [theta] substituted
   (by this file's own substitution) is valid by Z3.

   - TACAS 2015 (Unno and Terauchi), Example 5's [H_ex3]: answered by
     [Atomic_template] with one atom per predicate, and by
     [Single_refutation].
   - Its section 3.3 system with no atomic solution: over the reals
     [Atomic_template] declines and [Single_refutation] answers (with a
     disjunction); over the integers the system has an atomic solution
     ([x + y <= 1]), which [Atomic_template] finds.
   - Its Examples 1-3's [H_ex1] (body-joining [Q]): [Atomic_template] answers
     with one atom per predicate, and so does [Single_refutation], which
     conjoins the interpolants of [Q]'s two occurrences.
   - Its footnote 1's binary case [{P(x) <= A, bot <= P(x) /\ B}] on vhorn's
     linear interpolation pairs ([simple], [simple2], [beautiful]): both
     searches answer, and [Atomic_template] gives a single half-space.
   - A three-predicate tree, a slicing case (a predicate no fact reaches, one
     that reaches no goal), an unsolvable system ([No_solution] from
     [Single_refutation]), the integer parity pair (declined by both), a
     recursive system (declined).
   - Random small body-disjoint real systems: [Single_refutation] with the
     [Farkas_lra] leaf answers every one (Solved or No_solution) and the two
     searches never contradict each other.
   - [benchmarks/CHC/tacas2015/] inputs of at most eight clauses, unwound to
     depth 1 and 2 as recursion-free systems (one copy of each predicate per
     level); [Atomic_template]'s answers are checked.
   - Random small DAG-shaped real systems (a predicate reused in several
     bodies): every [Solved] is a solution, every [No_solution] carries a
     witness whose clause instances hold under its model (checked by Z3,
     independently of the library's evaluation), and the verdict agrees with
     that of the system's tree unfolding (one copy per occurrence path,
     body-disjoint): [No_solution] on one exactly when on the other.
   - PPDP 2009's Example A.1 ([izip]), expanded by hand to the tree
     [Pi = {eps, 1, 2}] of its Example A.2: solved, and the solution of the
     root copies is checked; an unsafe variant ([izip] called at [z, z + 1])
     is refuted with a witness.
   - A wrong solution fails the check below, so it can fail.

   Build and run from the repository root with
     dune build test/recursion_free_chc.exe && ./_build/default/test/recursion_free_chc.exe *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld
module S = Interpolation.RecursionFreeChc
module I = Interpolation.Interpolant

let fails = ref 0
let oks = ref 0

let check name b =
  if b then incr oks
  else (
    incr fails;
    printf "FAIL %s\n%!" name)

let valid phi = Z3Smt.Z3interface.is_valid ~id:None (get_fenv ()) phi

(* the independent check *)
let is_solution (sys : S.system) theta =
  let sol p =
    List.find_map theta ~f:(fun (q, phi) ->
        if Ident.pvar_equal p q then Some phi else None)
  in
  let at (a : S.app) =
    let params = List.Assoc.find_exn sys.preds a.pred ~equal:Ident.pvar_equal in
    let phi = Option.value_exn (sol a.pred) in
    Formula.subst
      (Map.Poly.of_alist_exn
         (List.map2_exn params a.args ~f:(fun (v, _) t -> (v, t))))
      phi
  in
  List.for_all sys.preds ~f:(fun (p, ps) ->
      match sol p with
      | None -> false
      | Some phi ->
          Set.is_subset
            (Set.Poly.map (Formula.term_sort_env_of phi) ~f:fst)
            ~of_:(Set.Poly.of_list (List.map ps ~f:fst)))
  && List.for_all sys.clauses ~f:(fun c ->
      valid
        (Formula.mk_imply
           (Formula.and_of (c.phi :: List.map c.body ~f:at))
           (match c.head with Some h -> at h | None -> Formula.mk_false ())))

(* the independent witness check: every instance of the derivation is
   implied by [sigma]'s equations, by Z3 *)
let witness_holds (w : S.witness) =
  let fixed =
    Formula.and_of
      (List.map w.sigma ~f:(fun ((x, s), t) -> Formula.eq (Term.mk_var x s) t))
  in
  let rec instances (d : S.derivation) =
    let st = Term.subst d.renaming in
    Formula.subst d.renaming d.clause.phi
    :: List.concat
         (List.map2_exn d.clause.body d.children
            ~f:(fun b (child : S.derivation) ->
              let h = Option.value_exn child.clause.head in
              List.map2_exn b.args h.args ~f:(fun t u ->
                  Formula.eq (st t) (Term.subst child.renaming u))))
    @ List.concat_map d.children ~f:instances
  in
  List.for_all (instances w.derivation) ~f:(fun phi ->
      valid (Formula.mk_imply fixed phi))

let atoms_of phi =
  List.length
    (List.filter
       (Formula.conjuncts_list_of phi
       |> List.concat_map ~f:Formula.disjuncts_list_of)
       ~f:(function Formula.Atom _ -> true | _ -> false))

let run ?(leaves = [ I.Farkas_lra ]) search sys =
  S.solve ~search ~leaves
    ~solve_chc:(fun ~bpvs:_ _ -> failwith "no CHC solver in this test")
    ~qelim:Fn.id ~id:None sys

let name = function
  | S.Single_refutation -> "Single_refutation"
  | S.Atomic_template -> "Atomic_template"

let show (theta : S.solution) =
  String.concat ~sep:"; "
    (List.map theta ~f:(fun (p, phi) ->
         Ident.name_of_pvar p ^ " = " ^ Formula.str_of phi))

(* [expect tag search sys want]: [want] is [`Solved n] (solved, and when [n]
   is [Some k] every non-trivial formula has at most [k] atoms), [`No] or
   [`Declined]. *)
let expect tag search sys want =
  let tag = tag ^ " by " ^ name search in
  match (run search sys, want) with
  | S.Solved theta, `Solved atoms ->
      printf "%s: %s\n%!" tag (show theta);
      check (tag ^ ": a solution") (is_solution sys theta);
      Option.iter atoms ~f:(fun k ->
          check (tag ^ ": atoms")
            (List.for_all theta ~f:(fun (_, phi) -> atoms_of phi <= k)))
  | S.No_solution w, `No ->
      check (tag ^ ": the witness holds") (witness_holds w)
  | S.Declined r, `Declined ->
      printf "%s: declined (%s)\n%!" tag r;
      check tag true
  | S.Solved theta, _ ->
      check (tag ^ ": unexpected solution " ^ show theta) false
  | S.No_solution _, _ -> check (tag ^ ": unexpected No_solution") false
  | S.Declined r, _ -> check (tag ^ ": unexpected decline: " ^ r) false

(* builders *)
let real = T_real.SReal
let int = T_int.SInt

let k s n =
  if Term.is_real_sort s then T_real.mk_real (Q.of_int n)
  else T_int.mk_int (Z.of_int n)

let v s n = Term.mk_var (Ident.Tvar n) s
let neg s t = if Term.is_real_sort s then T_real.mk_rneg t else T_int.mk_neg t

let add s a b =
  if Term.is_real_sort s then T_real.mk_radd a b else T_int.mk_add a b

let sub s a b =
  if Term.is_real_sort s then T_real.mk_rsub a b else T_int.mk_sub a b

let mul s n t =
  if Term.is_real_sort s then T_real.mk_rmul (k s n) t
  else T_int.mk_mul (k s n) t

let pv n = Ident.Pvar n
let app p args : S.app = { pred = pv p; args }
let cl ?head body phi : S.clause = { head; body; phi }
let params s ns = List.map ns ~f:(fun n -> (Ident.Tvar n, s))
let ( <=. ) = Formula.leq
let ( >=. ) = Formula.geq
let ( =. ) = Formula.eq
let ( <. ) = Formula.lt
let ( >. ) = Formula.gt

(* Example 5's H_ex3 *)
let h_ex3 s : S.system =
  let x = v s "x" and y = v s "y" in
  let q i = sprintf "Q%d" i in
  {
    preds =
      [ (pv "Q1", params s [ "a"; "b" ]); (pv "Q2", params s [ "a"; "b" ]) ];
    clauses =
      List.concat_map [ 1; 2 ] ~f:(fun i ->
          [
            cl
              ~head:(app (q i) [ x; y ])
              []
              (Formula.and_of [ x >=. k s 0; y >=. k s 2 ]);
            cl
              ~head:(app (q i) [ x; y ])
              []
              (Formula.and_of [ x >=. k s 2; y >=. k s 0 ]);
          ])
      @ [
          cl
            [ app "Q1" [ x; y ]; app "Q2" [ neg s x; neg s y ] ]
            (Formula.mk_true ());
        ];
  }

(* section 3.3's system with no atomic solution *)
let non_atomic s : S.system =
  let x = v s "x" and y = v s "y" in
  {
    preds = [ (pv "P", params s [ "a"; "b" ]) ];
    clauses =
      [
        cl
          ~head:(app "P" [ x; y ])
          []
          (Formula.and_of [ x <=. k s 0; y <=. k s 1 ]);
        cl
          ~head:(app "P" [ x; y ])
          []
          (Formula.and_of [ x <=. k s 1; y <=. k s 0 ]);
        cl [ app "P" [ x; y ] ] (Formula.and_of [ x >. k s 0; y >. k s 0 ]);
      ];
  }

(* Examples 1-3's H_ex1 *)
let h_ex1 s : S.system =
  let x = v s "x" and y = v s "y" and z = v s "z" in
  {
    preds =
      [ (pv "P", params s [ "a"; "b"; "c" ]); (pv "Q", params s [ "a"; "b" ]) ];
    clauses =
      [
        cl
          ~head:(app "P" [ x; y; z ])
          []
          (Formula.and_of [ x >=. z; y >=. sub s (k s 2) z ]);
        cl
          ~head:(app "Q" [ x; y ])
          [ app "P" [ x; y; z ] ]
          (Formula.or_of [ z =. k s 0; z =. k s 1; z =. k s 2 ]);
        cl
          [ app "Q" [ x; y ]; app "Q" [ neg s x; neg s y ] ]
          (Formula.mk_true ());
      ];
  }

(* footnote 1: interpolation of [a] against [b] as a two-clause system over
   the shared variables *)
let binary_system a b : S.system =
  let shared =
    Set.to_list
      (Set.inter (Formula.term_sort_env_of a) (Formula.term_sort_env_of b))
  in
  let args = List.map shared ~f:(fun (x, s) -> Term.mk_var x s) in
  {
    preds =
      [
        ( pv "I",
          List.mapi shared ~f:(fun i (_, s) ->
              (Ident.Tvar (sprintf "p%d" i), s)) );
      ];
    clauses = [ cl ~head:(app "I" args) [] a; cl [ app "I" args ] b ];
  }

let vhorn_pairs s =
  let x = v s "x" and y = v s "y" in
  [
    ("simple", (Formula.and_of [ x =. k s 0; y =. k s 0 ], y <. x));
    ( "simple2",
      ( Formula.and_of [ y <=. k s 1; add s (mul s 2 x) (mul s 2 y) <=. k s 3 ],
        Formula.and_of [ k s 1 <=. x; x <=. k s 2; k s 1 <=. y; y <=. k s 2 ] )
    );
    ( "beautiful",
      ( Formula.or_of
          [
            Formula.and_of [ x <=. k s 1; y <=. k s 3 ];
            Formula.and_of [ k s 1 <=. x; x <=. k s 2; y <=. k s 2 ];
            Formula.and_of [ k s 2 <=. x; x <=. k s 3; y <=. k s 1 ];
          ],
        Formula.or_of
          [
            Formula.and_of [ x >=. k s 2; y >=. k s 3 ];
            Formula.and_of [ x >=. k s 3; k s 2 <=. y; y <=. k s 3 ];
          ] ) );
  ]

(* a goal over R, R from P and Q *)
let tree s : S.system =
  let x = v s "x" and y = v s "y" and z = v s "z" in
  {
    preds =
      [
        (pv "R", params s [ "a" ]);
        (pv "P", params s [ "a" ]);
        (pv "Q", params s [ "a" ]);
      ];
    clauses =
      [
        cl [ app "R" [ x ] ] (x <. k s 0);
        cl ~head:(app "R" [ x ])
          [ app "P" [ y ]; app "Q" [ z ] ]
          (x =. add s y z);
        cl ~head:(app "P" [ y ]) [] (y >=. k s 1);
        cl ~head:(app "Q" [ z ]) [] (z >=. k s 2);
      ];
  }

(* U is reached by no fact (false), W reaches no goal (true) *)
let sliced s : S.system =
  let x = v s "x" in
  {
    preds =
      [
        (pv "P", params s [ "a" ]);
        (pv "U", params s [ "a" ]);
        (pv "W", params s [ "a" ]);
      ];
    clauses =
      [
        cl ~head:(app "P" [ x ]) [] (x >=. k s 0);
        cl ~head:(app "P" [ x ]) [ app "U" [ x ] ] (Formula.mk_true ());
        cl ~head:(app "W" [ x ]) [ app "P" [ x ] ] (Formula.mk_true ());
        cl [ app "P" [ x ] ] (x <. k s 0);
      ];
  }

let unsolvable s : S.system =
  let x = v s "x" in
  {
    preds = [ (pv "P", params s [ "a" ]) ];
    clauses =
      [
        cl ~head:(app "P" [ x ]) [] (x >=. k s 0);
        cl [ app "P" [ x ] ] (x >=. k s 5);
      ];
  }

let parity : S.system =
  let z = v int "z" and x = v int "x" and y = v int "y" in
  {
    preds = [ (pv "P", params int [ "a" ]) ];
    clauses =
      [
        cl ~head:(app "P" [ z ]) [] (z =. mul int 2 x);
        cl [ app "P" [ z ] ] (z =. add int (mul int 2 y) (k int 1));
      ];
  }

let recursive : S.system =
  let x = v int "x" in
  {
    preds = [ (pv "P", params int [ "a" ]) ];
    clauses =
      [
        cl ~head:(app "P" [ x ]) [] (x =. k int 0);
        cl
          ~head:(app "P" [ add int x (k int 1) ])
          [ app "P" [ x ] ]
          (Formula.mk_true ());
        cl [ app "P" [ x ] ] (x <. k int 0);
      ];
  }

let () =
  let both = [ S.Atomic_template; S.Single_refutation ] in
  List.iter [ real; int ] ~f:(fun s ->
      let tag n = n ^ " over " ^ Term.str_of_sort s in
      expect (tag "H_ex3") S.Atomic_template (h_ex3 s) (`Solved (Some 1));
      expect (tag "H_ex3") S.Single_refutation (h_ex3 s) (`Solved None);
      (* over the rationals no atom separates; over the integers the strict
         goal atoms round to [x >= 1], [y >= 1], and [x + y <= 1] does *)
      expect (tag "non-atomic") S.Atomic_template (non_atomic s)
        (if Term.is_real_sort s then `Declined else `Solved (Some 1));
      expect (tag "non-atomic") S.Single_refutation (non_atomic s)
        (`Solved None);
      expect (tag "H_ex1") S.Atomic_template (h_ex1 s) (`Solved (Some 1));
      (* body-joining [Q]: the search conjoins its two occurrences'
         interpolants *)
      expect (tag "H_ex1") S.Single_refutation (h_ex1 s) (`Solved None);
      List.iter (vhorn_pairs s) ~f:(fun (n, (a, b)) ->
          expect
            (tag ("binary " ^ n))
            S.Atomic_template (binary_system a b) (`Solved (Some 1));
          expect
            (tag ("binary " ^ n))
            S.Single_refutation (binary_system a b) (`Solved None));
      List.iter both ~f:(fun search ->
          expect (tag "tree") search (tree s) (`Solved None);
          expect (tag "sliced") search (sliced s) (`Solved None);
          expect (tag "unsolvable") search (unsolvable s)
            (match search with S.Single_refutation -> `No | _ -> `Declined)));
  List.iter [ S.Atomic_template; S.Single_refutation ] ~f:(fun search ->
      expect "parity" search parity `Declined;
      expect "recursive" search recursive `Declined);
  (* the sliced predicates' values *)
  (match run S.Single_refutation (sliced real) with
  | S.Solved theta ->
      let get p = List.Assoc.find_exn theta (pv p) ~equal:Ident.pvar_equal in
      check "sliced U is false" (Formula.is_false (get "U"));
      check "sliced W is true" (Formula.is_true (get "W"))
  | _ -> check "sliced answered" false);
  (* the check can fail *)
  check "a wrong solution is rejected"
    (not (is_solution (unsolvable real) [ (pv "P", Formula.mk_true ()) ]))

(* random small body-disjoint real systems: a goal over one or two
   predicates, each defined by one or two clauses over fresh child
   predicates down to depth two *)
let () =
  let rng = Random.State.make [| 1030 |] in
  let s = real in
  let int_in lo hi = lo + Random.State.int rng (hi - lo + 1) in
  let counter = ref 0 in
  let lit vars =
    let t =
      List.fold vars
        ~init:(k s (int_in (-3) 3))
        ~f:(fun acc x -> add s acc (mul s (int_in (-2) 2) x))
    in
    match int_in 0 4 with 0 -> t <. k s 0 | 1 -> t =. k s 0 | _ -> t <=. k s 0
  in
  let cube vars =
    Formula.and_of (List.init (int_in 1 2) ~f:(fun _ -> lit vars))
  in
  let total = 120 in
  let solved = ref 0 and no = ref 0 and atomic = ref 0 in
  for _ = 1 to total do
    let preds = ref [] and clauses = ref [] in
    let rec define depth =
      incr counter;
      let p = sprintf "R%d" !counter in
      let arity = int_in 1 2 in
      preds := (pv p, params s (List.init arity ~f:(sprintf "a%d"))) :: !preds;
      for _ = 1 to int_in 1 2 do
        let hv = List.init arity ~f:(fun i -> v s (sprintf "h%d" i)) in
        let children = if depth >= 2 then 0 else int_in 0 1 in
        let body =
          List.init children ~f:(fun _ ->
              let q, qa = define (depth + 1) in
              app q
                (List.init qa ~f:(fun i -> v s (sprintf "c%d_%d" !counter i))))
        in
        let vars = hv @ List.concat_map body ~f:(fun (b : S.app) -> b.args) in
        clauses := cl ~head:(app p hv) body (cube vars) :: !clauses
      done;
      (p, arity)
    in
    let goal_body =
      List.init (int_in 1 2) ~f:(fun j ->
          let q, qa = define 1 in
          app q (List.init qa ~f:(fun i -> v s (sprintf "g%d_%d" j i))))
    in
    let gvars = List.concat_map goal_body ~f:(fun (b : S.app) -> b.args) in
    clauses := cl goal_body (cube gvars) :: !clauses;
    let sys : S.system = { preds = List.rev !preds; clauses = !clauses } in
    let sr = run S.Single_refutation sys and at = run S.Atomic_template sys in
    (match sr with
    | S.Solved theta ->
        incr solved;
        check "random: Single_refutation's answer is a solution"
          (is_solution sys theta)
    | S.No_solution w ->
        incr no;
        check "random: the witness holds" (witness_holds w)
    | S.Declined r -> check ("random: Single_refutation declined: " ^ r) false);
    match at with
    | S.Solved theta ->
        incr atomic;
        check "random: Atomic_template's answer is a solution"
          (is_solution sys theta);
        check "random: no contradiction"
          (match sr with S.No_solution _ -> false | _ -> true)
    | S.No_solution _ ->
        check "random: Atomic_template never says No_solution" false
    | S.Declined _ -> ()
  done;
  printf
    "random: %d systems, Single_refutation %d solved and %d unsolvable, \
     Atomic_template %d solved\n\
     %!"
    total !solved !no !atomic

(* tacas2015 inputs unwound to recursion-free systems *)
let () =
  let dir = "benchmarks/CHC/tacas2015" in
  let files =
    Sys_unix.readdir dir |> Array.to_list
    |> List.filter ~f:(fun f ->
        String.is_suffix f ~suffix:".smt2"
        && (not (String.is_suffix f ~suffix:".ml.smt2"))
        &&
        let n =
          In_channel.read_lines (Filename.concat dir f)
          |> List.count ~f:(String.is_prefix ~prefix:"(assert")
        in
        n > 0 && n <= 8)
    |> List.sort ~compare:String.compare
  in
  let read file =
    let pcsp =
      PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:false file
      |> PCSP.Problem.to_cnf
    in
    let senv = PCSP.Problem.senv_of pcsp in
    let clauses =
      match PCSP.Problem.clauses_of_opt pcsp with
      | None -> []
      | Some cls -> Set.to_list (ClauseSet.to_old_clause_set senv cls)
    in
    let app_of = function
      | Atom.App (Predicate.Var (p, _), args, _) -> { S.pred = p; args }
      | _ -> failwith "not a predicate application"
    in
    let preds =
      Map.Poly.to_alist senv
      |> List.map ~f:(fun (Ident.Tvar n, srt) ->
          let args = Logic.Sort.args_of srt in
          ( Ident.Pvar n,
            List.mapi args ~f:(fun i s ->
                (Ident.Tvar (sprintf "a%d" i), Logic.ExtTerm.to_old_sort s)) ))
    in
    let clauses =
      List.map clauses ~f:(fun (_, ps, ns, phi) ->
          let head =
            match Set.to_list ps with
            | [] -> None
            | [ a ] -> Some (app_of a)
            | _ -> failwith "a disjunctive head"
          in
          cl ?head (List.map (Set.to_list ns) ~f:app_of) (Formula.mk_neg phi))
    in
    (preds, clauses)
  in
  (* one copy [P@d] per level [d = 0 .. depth]; a clause heads level [d]
     from its body at level [d - 1]; facts at every level; goals at
     [depth] *)
  let unwind (preds, clauses) depth : S.system =
    let at d (a : S.app) =
      {
        a with
        pred = Ident.Pvar (sprintf "%s@%d" (Ident.name_of_pvar a.pred) d);
      }
    in
    {
      preds =
        List.concat_map
          (List.init (depth + 1) ~f:Fn.id)
          ~f:(fun d ->
            List.map preds ~f:(fun (p, ps) ->
                (Ident.Pvar (sprintf "%s@%d" (Ident.name_of_pvar p) d), ps)));
      clauses =
        List.concat_map clauses ~f:(fun (c : S.clause) ->
            match c.head with
            | None -> [ { c with body = List.map c.body ~f:(at depth) } ]
            | Some h ->
                List.filter_map
                  (List.init (depth + 1) ~f:Fn.id)
                  ~f:(fun d ->
                    if d = 0 && not (List.is_empty c.body) then None
                    else
                      Some
                        {
                          c with
                          head = Some (at d h);
                          body = List.map c.body ~f:(at (d - 1));
                        }));
    }
  in
  let solved = ref 0 and declined = ref 0 in
  List.iter files ~f:(fun f ->
      match read (Filename.concat dir f) with
      | exception exn ->
          printf "tacas2015 %s: not read (%s)\n%!" f (Exn.to_string exn)
      | input ->
          List.iter [ 1; 2 ] ~f:(fun depth ->
              let sys = unwind input depth in
              match run S.Atomic_template sys with
              | S.Solved theta ->
                  incr solved;
                  check
                    (sprintf "tacas2015 %s depth %d: a solution" f depth)
                    (is_solution sys theta)
              | S.No_solution _ ->
                  check
                    (sprintf "tacas2015 %s depth %d: No_solution" f depth)
                    false
              | S.Declined _ -> incr declined));
  printf "tacas2015: %d files, %d unwindings solved, %d declined\n%!"
    (List.length files) !solved !declined

(* the tree unfolding of a recursion-free system: one copy of a predicate
   per occurrence path from a goal, so every copy occurs once in bodies *)
let tree_unfolding (sys : S.system) : S.system =
  let counter = ref 0 in
  let preds = ref [] and clauses = ref [] in
  let rec copy p =
    incr counter;
    let name = sprintf "%s#%d" (Ident.name_of_pvar p) !counter in
    preds :=
      (pv name, List.Assoc.find_exn sys.preds p ~equal:Ident.pvar_equal)
      :: !preds;
    List.iter sys.clauses ~f:(fun (c : S.clause) ->
        match c.head with
        | Some h when Ident.pvar_equal h.pred p ->
            let body =
              List.map c.body ~f:(fun (b : S.app) ->
                  { b with pred = copy b.pred })
            in
            clauses :=
              { c with head = Some { h with pred = pv name }; body } :: !clauses
        | _ -> ());
    pv name
  in
  List.iter sys.clauses ~f:(fun (c : S.clause) ->
      if Option.is_none c.head then
        let body =
          List.map c.body ~f:(fun (b : S.app) -> { b with pred = copy b.pred })
        in
        clauses := { c with body } :: !clauses);
  { preds = List.rev !preds; clauses = List.rev !clauses }

(* random small DAG-shaped real systems *)
let () =
  let rng = Random.State.make [| 1031 |] in
  let s = real in
  let int_in lo hi = lo + Random.State.int rng (hi - lo + 1) in
  let lit vars =
    let t =
      List.fold vars
        ~init:(k s (int_in (-3) 3))
        ~f:(fun acc x -> add s acc (mul s (int_in (-2) 2) x))
    in
    match int_in 0 4 with 0 -> t <. k s 0 | 1 -> t =. k s 0 | _ -> t <=. k s 0
  in
  let cube vars =
    Formula.and_of (List.init (int_in 1 2) ~f:(fun _ -> lit vars))
  in
  let total = 80 in
  let solved = ref 0 and no = ref 0 and declined = ref 0 and shared = ref 0 in
  for n = 1 to total do
    let counter = ref 0 and vc = ref 0 in
    let preds = ref [] and clauses = ref [] in
    let pool = ref [] in
    let fresh_args arity =
      List.init arity ~f:(fun _ ->
          incr vc;
          v s (sprintf "u%d" !vc))
    in
    let rec define depth =
      incr counter;
      let p = sprintf "D%d_%d" n !counter in
      let arity = int_in 1 2 in
      preds := (pv p, params s (List.init arity ~f:(sprintf "a%d"))) :: !preds;
      for _ = 1 to int_in 1 2 do
        let hv = List.init arity ~f:(fun i -> v s (sprintf "h%d" i)) in
        let children = if depth >= 2 then 0 else int_in 0 2 in
        let body =
          List.init children ~f:(fun _ ->
              let q, qa = pick (depth + 1) in
              app q (fresh_args qa))
        in
        let vars = hv @ List.concat_map body ~f:(fun (b : S.app) -> b.args) in
        clauses := cl ~head:(app p hv) body (cube vars) :: !clauses
      done;
      pool := (p, arity) :: !pool;
      (p, arity)
    and pick depth =
      if (not (List.is_empty !pool)) && int_in 0 2 > 0 then
        List.nth_exn !pool (Random.State.int rng (List.length !pool))
      else define depth
    in
    let goal_body =
      List.init (int_in 1 3) ~f:(fun _ ->
          let q, qa = pick 1 in
          app q (fresh_args qa))
    in
    let gvars = List.concat_map goal_body ~f:(fun (b : S.app) -> b.args) in
    clauses := cl goal_body (cube gvars) :: !clauses;
    let sys : S.system = { preds = List.rev !preds; clauses = !clauses } in
    if not (S.is_body_disjoint sys) then incr shared;
    let tree = tree_unfolding sys in
    check "random DAG: the unfolding is body-disjoint" (S.is_body_disjoint tree);
    let dag = run S.Single_refutation sys
    and tr = run S.Single_refutation tree in
    (match dag with
    | S.Solved theta ->
        incr solved;
        check "random DAG: the answer is a solution" (is_solution sys theta)
    | S.No_solution w ->
        incr no;
        check "random DAG: the witness holds" (witness_holds w)
    | S.Declined r ->
        incr declined;
        printf "random DAG %d: declined (%s)\n%!" n r);
    let is_no = function S.No_solution _ -> true | _ -> false in
    let decided = function S.Declined _ -> false | _ -> true in
    if decided dag && decided tr then
      check
        (sprintf "random DAG %d: the verdict agrees with the tree unfolding's" n)
        (Bool.equal (is_no dag) (is_no tr))
  done;
  printf
    "random DAG: %d systems (%d not body-disjoint), %d solved, %d unsolvable, \
     %d declined\n\
     %!"
    total !shared !solved !no !declined

(* PPDP 2009's Example A.1 (izip), expanded by hand to Example A.2's tree
   [Pi = {eps, 1, 2}]: [P1], [P2] are the root copies, [P1_i], [P2_i] the
   copies under occurrence path [i], which have no defining clauses. *)
let izip ~unsafe : S.system =
  let n1 = v int "n1" and n2 = v int "n2" and z = v int "z" in
  let one = k int 1 and zero = k int 0 in
  let ( +. ) = add int in
  {
    preds =
      [
        (pv "P1", params int [ "a" ]);
        (pv "P2", params int [ "a"; "b" ]);
        (pv "P1_1", params int [ "a" ]);
        (pv "P2_1", params int [ "a"; "b" ]);
        (pv "P1_2", params int [ "a" ]);
        (pv "P2_2", params int [ "a"; "b" ]);
      ];
    clauses =
      [
        cl
          [ app "P1" [ n1 ]; app "P2" [ n1; n2 ] ]
          (Formula.or_of
             [
               Formula.and_of [ n1 =. zero; Formula.mk_neg (n2 =. zero) ];
               Formula.and_of [ n1 >. zero; n2 <=. zero ];
               n1 <. zero;
             ]);
        cl ~head:(app "P1" [ n1 ]) [] (Formula.and_of [ n1 =. z; z >=. zero ]);
        cl ~head:(app "P1" [ n1 ])
          [ app "P1_1" [ n1 +. one ]; app "P2_1" [ n1 +. one; n2 ] ]
          (Formula.and_of [ n1 >=. zero; n2 >. zero ]);
        cl
          ~head:(app "P2" [ n1; n2 ])
          []
          (Formula.and_of
             [
               n1 =. z; z >=. zero; (if unsafe then n2 =. z +. one else n2 =. z);
             ]);
        cl
          ~head:(app "P2" [ n1; n2 ])
          [ app "P1_2" [ n1 +. one ]; app "P2_2" [ n1 +. one; n2 +. one ] ]
          (Formula.and_of [ n1 >=. zero; n2 >=. zero ]);
      ];
  }

let () =
  let leaves = [ I.Farkas_lia; I.Farkas_lra ] in
  (match run ~leaves S.Single_refutation (izip ~unsafe:false) with
  | S.Solved theta ->
      printf "izip: %s\n%!" (show theta);
      check "izip: a solution" (is_solution (izip ~unsafe:false) theta)
  | S.No_solution _ -> check "izip: unexpected No_solution" false
  | S.Declined r -> check ("izip: declined: " ^ r) false);
  match run ~leaves S.Single_refutation (izip ~unsafe:true) with
  | S.No_solution w ->
      check "unsafe izip: the witness holds" (witness_holds w);
      check "unsafe izip: the witness is rooted at the goal"
        (Option.is_none w.derivation.clause.head)
  | _ -> check "unsafe izip: refuted" false

let () =
  printf "recursion_free_chc: %d checks passed, %d failed\n%!" !oks !fails;
  if !fails > 0 then exit 1
