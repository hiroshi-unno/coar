(* Do the Farkas leaves of binary interpolation give interpolants, and only
   interpolants?  For a pair [A], [B] with [A /\ B] unsatisfiable the leaf is
   asked through [Interpolant.binary] with [phi1 = A] and [phi2 = not B];
   every answer [I] is checked here by Z3, independently of the leaf's own
   check: [A => I] valid, [I /\ B] unsatisfiable, and the free variables of
   [I] among those [A] and [B] share.

   - The four linear Craig interpolation inputs of the vhorn code base
     (`craig_interpolation/{beautiful,monniaux,simple,simple2}.fml`, the
     first "Beautiful Interpolants Fig. 1"), written out below, over the
     reals and over the integers, through [Farkas_lra]; over the integers
     through [Farkas_lia] as well.  [monniaux] has 2,048 cubes on its [B]
     side and is declined by the leaves' pair bound (256); the others are
     answered.
   - Random pairs: [A] over [x, y, a] and [B] over [x, y, b], each a
     disjunction of one or two random cubes, kept when Z3 finds [A /\ B]
     unsatisfiable; [Farkas_lra] must answer every real pair (a rational
     refutation of each cube pair exists) and every answer passes the
     checks.
   - The integer caveat: [z = 2 x] against [z = 2 y + 1] (shared [z]) is
     declined by both leaves; [x < y] against [y < x + 1] over the integers
     is declined by [Farkas_lra] (rationally satisfiable) and answered by
     [Farkas_lia] (each strict row rounded).
   - A wrong "interpolant" ([true] for a satisfiable [B]) fails the checks
     below, so they can fail.

   Build and run with
     dune build test/interpolant_binary.exe && ./_build/default/test/interpolant_binary.exe *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld
module I = Interpolation.Interpolant

let fails = ref 0
let oks = ref 0

let check name b =
  if b then incr oks
  else (
    incr fails;
    printf "FAIL %s\n%!" name)

let valid phi = Z3Smt.Z3interface.is_valid ~id:None (get_fenv ()) phi
let fvs phi = Set.Poly.map (Formula.term_sort_env_of phi) ~f:fst

let shared a b =
  Set.to_list
    (Set.inter (Formula.term_sort_env_of a) (Formula.term_sort_env_of b))

let is_interpolant a b itp =
  valid (Formula.mk_imply a itp)
  && valid (Formula.mk_neg (Formula.and_of [ itp; b ]))
  && Set.is_subset (fvs itp) ~of_:(Set.inter (fvs a) (fvs b))

let ask leaf a b =
  I.binary ~leaves:[ leaf ]
    ~solve_chc:(fun ~bpvs:_ _ -> failwith "no CHC solver in this test")
    ~qelim:Fn.id (shared a b) a (Formula.mk_neg b)

(* the vhorn inputs, over integer or real variables *)
let vhorn_cases s =
  let v n = Term.mk_var (Ident.Tvar n) s in
  let k n =
    if Term.is_real_sort s then T_real.mk_real (Q.of_int n)
    else T_int.mk_int (Z.of_int n)
  in
  let add a b =
    if Term.is_real_sort s then T_real.mk_radd a b else T_int.mk_add a b
  in
  let mul2 t =
    if Term.is_real_sort s then T_real.mk_rmul (k 2) t else T_int.mk_mul (k 2) t
  in
  let ( <=. ) = Formula.leq and ( >=. ) = Formula.geq and ( =. ) = Formula.eq in
  let x = v "x" and y = v "y" in
  let beautiful =
    ( Formula.or_of
        [
          Formula.and_of [ x <=. k 1; y <=. k 3 ];
          Formula.and_of [ k 1 <=. x; x <=. k 2; y <=. k 2 ];
          Formula.and_of [ k 2 <=. x; x <=. k 3; y <=. k 1 ];
        ],
      Formula.or_of
        [
          Formula.and_of [ x >=. k 2; y >=. k 3 ];
          Formula.and_of [ x >=. k 3; k 2 <=. y; y <=. k 3 ];
        ] )
  in
  let monniaux =
    let a j = v (sprintf "a%02d" j) in
    ( x <=. k 0,
      Formula.and_of
        ((x >=. List.fold (List.init 11 ~f:a) ~init:(k 1) ~f:add)
        :: List.init 11 ~f:(fun j ->
            Formula.or_of [ a j =. k 0; a j =. k (1 lsl j) ])) )
  in
  let simple = (Formula.and_of [ x =. k 0; y =. k 0 ], Formula.lt y x) in
  let simple2 =
    ( Formula.and_of [ y <=. k 1; add (mul2 x) (mul2 y) <=. k 3 ],
      Formula.and_of [ k 1 <=. x; x <=. k 2; k 1 <=. y; y <=. k 2 ] )
  in
  [
    ("beautiful", beautiful);
    ("monniaux", monniaux);
    ("simple", simple);
    ("simple2", simple2);
  ]

let () =
  List.iter [ T_real.SReal; T_int.SInt ] ~f:(fun s ->
      let leaves =
        if Term.is_real_sort s then [ I.Farkas_lra ]
        else [ I.Farkas_lra; I.Farkas_lia ]
      in
      List.iter (vhorn_cases s) ~f:(fun (name, (a, b)) ->
          List.iter leaves ~f:(fun leaf ->
              let tag =
                sprintf "%s over %s by %s" name (Term.str_of_sort s)
                  (match leaf with
                  | I.Farkas_lra -> "Farkas_lra"
                  | _ -> "Farkas_lia")
              in
              match ask leaf a b with
              | I.Interpolant itp ->
                  check (tag ^ ": an interpolant") (is_interpolant a b itp);
                  check (tag ^ ": within the pair bound")
                    (not (String.equal name "monniaux"));
                  if String.length (Formula.str_of itp) < 300 then
                    printf "%s: %s\n%!" tag (Formula.str_of itp)
              | I.Declined when String.equal name "monniaux" ->
                  (* 2,048 cubes on the [B] side: past the leaves' bound of
                     256 cube pairs, which applies to every query *)
                  printf "%s: declined (the pair bound)\n%!" tag
              | _ -> check (tag ^ ": answered") false)))

(* random pairs over the reals *)
let () =
  let rng = Random.State.make [| 1030 |] in
  let s = T_real.SReal in
  let v n = Term.mk_var (Ident.Tvar n) s in
  let k n = T_real.mk_real (Q.of_int n) in
  let atom vars =
    let t =
      List.fold vars
        ~init:(k (Random.State.int rng 7 - 3))
        ~f:(fun acc x ->
          T_real.mk_radd acc
            (T_real.mk_rmul (k (Random.State.int rng 5 - 2)) (v x)))
    in
    match Random.State.int rng 3 with
    | 0 -> Formula.leq t (k 0)
    | 1 -> Formula.lt t (k 0)
    | _ -> Formula.eq t (k 0)
  in
  let side vars =
    Formula.or_of
      (List.init
         (1 + Random.State.int rng 2)
         ~f:(fun _ ->
           Formula.and_of
             (List.init (1 + Random.State.int rng 3) ~f:(fun _ -> atom vars))))
  in
  let asked = ref 0 and answered = ref 0 in
  for trial = 1 to 300 do
    let a = side [ "x"; "y"; "a" ] and b = side [ "x"; "y"; "b" ] in
    if valid (Formula.mk_neg (Formula.and_of [ a; b ])) then (
      incr asked;
      let tag =
        sprintf "random %d: %s | %s" trial (Formula.str_of a) (Formula.str_of b)
      in
      match ask I.Farkas_lra a b with
      | I.Interpolant itp ->
          incr answered;
          check (tag ^ ": an interpolant") (is_interpolant a b itp)
      | _ -> check (tag ^ ": answered") false)
  done;
  printf "random real pairs: %d unsatisfiable asked, %d answered\n%!" !asked
    !answered

(* the integer caveat *)
let () =
  let v n = Term.mk_var (Ident.Tvar n) T_int.SInt in
  let k n = T_int.mk_int (Z.of_int n) in
  let a = Formula.eq (v "z") (T_int.mk_mul (k 2) (v "x")) in
  let b =
    Formula.eq (v "z") (T_int.mk_add (T_int.mk_mul (k 2) (v "y")) (k 1))
  in
  List.iter [ I.Farkas_lra; I.Farkas_lia ] ~f:(fun leaf ->
      check "parity: declined"
        (match ask leaf a b with I.Declined -> true | _ -> false));
  let a = Formula.lt (v "x") (v "y") in
  let b = Formula.lt (v "y") (T_int.mk_add (v "x") (k 1)) in
  check "x < y < x + 1: declined over the rationals"
    (match ask I.Farkas_lra a b with I.Declined -> true | _ -> false);
  match ask I.Farkas_lia a b with
  | I.Interpolant itp ->
      check "x < y < x + 1: answered over the integers" (is_interpolant a b itp)
  | _ -> check "x < y < x + 1: answered over the integers" false

(* the checks can fail *)
let () =
  let v n = Term.mk_var (Ident.Tvar n) T_real.SReal in
  let a = Formula.leq (v "x") (T_real.mk_real Q.zero) in
  let b = Formula.geq (v "x") (T_real.mk_real Q.one) in
  check "a wrong interpolant fails the checks"
    (not (is_interpolant a b (Formula.mk_true ())))

(* The generated CHC predicate must not alias a shared program variable. *)
let () =
  let name = Ident.Tvar "interp" in
  let phi = Formula.eq (Term.mk_var name T_int.SInt) (T_int.zero ()) in
  let solve_chc ~bpvs _ =
    check "CHC interpolant unknown avoids the shared program name"
      (not (Set.mem bpvs name));
    let unknown = Set.choose_exn bpvs in
    let solution =
      Logic.ExtTerm.mk_lambda
        [ (name, Logic.IntTerm.SInt) ]
        (Logic.ExtTerm.of_old_formula phi)
    in
    Ok (PCSP.Problem.Sat (Map.Poly.singleton unknown solution), 0)
  in
  let passed =
    try
      match
        I.binary ~leaves:[ I.Spacer_chc ] ~solve_chc ~qelim:Fn.id
          [ (name, T_int.SInt) ]
          phi phi
      with
      | I.Interpolant itp -> is_interpolant phi (Formula.mk_neg phi) itp
      | _ -> false
    with exn ->
      eprintf "CHC shared-name control raised %s\n%!" (Exn.to_string exn);
      false
  in
  check "CHC shared-name interpolant retains its original meaning" passed

(* The requested predicate arguments bound the result vocabulary, even when
   both sides mention an additional common state variable. *)
let () =
  let x = Term.mk_var (Ident.Tvar "outside_projection_args") T_int.SInt in
  let phi = Formula.geq x (T_int.zero ()) in
  List.iter [ I.Qe_strongest; I.Qe_weakest ] ~f:(fun leaf ->
      let answer =
        I.binary ~leaves:[ leaf ]
          ~solve_chc:(fun ~bpvs:_ _ -> failwith "unused CHC leaf")
          ~qelim:Fn.id [] phi phi
      in
      check "projection leaf respects the requested empty vocabulary"
        (match answer with
        | I.Interpolant interpolant -> Set.is_empty (Formula.fvs_of interpolant)
        | I.Declined | I.No_interpolant -> true);
      let ask args left right =
        I.binary ~leaves:[ leaf ]
          ~solve_chc:(fun ~bpvs:_ _ -> failwith "unused CHC leaf")
          ~qelim:Fn.id args left right
      in
      check "projection retains a valid result over the full vocabulary"
        (match
           ask [ (Ident.Tvar "outside_projection_args", T_int.SInt) ] phi phi
         with
        | I.Interpolant interpolant ->
            is_interpolant phi (Formula.mk_neg phi) interpolant
        | _ -> false);
      check "projection retains constant results with empty arguments"
        (match ask [] (Formula.mk_false ()) (Formula.mk_true ()) with
        | I.Interpolant interpolant -> Set.is_empty (Formula.fvs_of interpolant)
        | _ -> false));
  let fallback_called = ref false in
  let outcome =
    I.binary
      ~leaves:[ I.Qe_strongest; I.Spacer_chc ]
      ~solve_chc:(fun ~bpvs:_ _ ->
        fallback_called := true;
        Result.Ok (PCSP.Problem.Unsat None, 0))
      ~qelim:Fn.id [] phi phi
  in
  check "out-of-vocabulary projection continues to the next leaf"
    (!fallback_called
    && match outcome with I.No_interpolant -> true | _ -> false)

(* The contract on pairs outside the shapes above, asked of every leaf with
   a real CHC solver ([config/solver/spacer_sol.json]) and Z3's quantifier
   elimination, as MuCyc asks them.  Every pair has [A /\ B] unsatisfiable,
   so a leaf may answer an interpolant -- checked here: quantifier-free
   (but for the CHC leaf), [A => I] valid, [I /\ B] unsatisfiable, every free variable (with its
   sort) among the arguments -- or decline; [No_interpolant] is a
   violation, and so is an exception.  Each outcome is printed, so the
   refusals can be read as well. *)
let spacer_solver =
  lazy
    (let cfg =
       match
         PCSPSolver.Config.load_ext_file
           (Common.Util.ExtFile.Filename "./config/solver/spacer_sol.json")
       with
       | Ok c -> Common.Util.ExtFile.unwrap_or_abort c
       | Error e -> failwith (Error.to_string_hum e)
     in
     let module S = PCSPSolver.Solver.Make (struct
       let config = cfg
     end) in
     fun ~bpvs chcs ->
       S.reset ();
       S.solve ~timeout:(Some 10) ~bpvs chcs)

let z3_qelim phi =
  Z3Smt.Z3interface.qelim ~id:None ~fenv:(get_fenv ()) phi

let contract_pairs () =
  let iv n = Term.mk_var (Ident.Tvar n) T_int.SInt in
  let rv n = Term.mk_var (Ident.Tvar n) T_real.SReal in
  let bv n = Term.mk_var (Ident.Tvar n) T_bool.SBool in
  let i n = T_int.mk_int (Z.of_int n) in
  let r q = T_real.mk_real (Q.of_string q) in
  let aii = T_array.SArray (T_int.SInt, T_int.SInt) in
  let av n = Term.mk_var (Ident.Tvar n) aii in
  let ( =. ) = Formula.eq and ( <=. ) = Formula.leq and ( >=. ) = Formula.geq in
  let ( <. ) = Formula.lt and ( >. ) = Formula.gt in
  let div_pairs =
    (* [q = x div -2 /\ q >= 1] against [x = -1]: Euclidean and ceiling
       division give q = 1 there (no interpolant needed: satisfiable), the
       truncated and flooring ones q = 0, so only they are Craig pairs; and
       [m = x rem 2 /\ m < 0] against [x >= 0] (rem negative only below 0
       for truncated division, never for Euclidean) *)
    List.concat_map
      [
        ("trunc", Value.Truncated);
        ("floor", Value.Flooring);
        ("euclid", Value.Euclidean);
      ]
      ~f:(fun (n, m) ->
        let rem_a =
          Formula.and_of
            [ iv "m" =. T_int.mk_rem m (iv "x") (i 2); iv "m" <. i 0 ]
        in
        let div_a =
          Formula.and_of
            [ iv "q" =. T_int.mk_div m (iv "x") (i (-2)); iv "q" >=. i 1 ]
        in
        (match m with
        | Value.Truncated | Value.Flooring ->
            [ ("div_" ^ n ^ " by -2", div_a, iv "x" =. i (-1)) ]
        | _ -> [])
        @
        match m with
        | Value.Euclidean ->
            (* A unsatisfiable: Euclidean remainders are never negative *)
            [ ("rem_" ^ n ^ " negative", rem_a, iv "x" >=. i 0) ]
        | _ -> [ ("rem_" ^ n ^ " negative", rem_a, iv "x" >=. i 0) ])
  in
  div_pairs
  @ [
      ( "even against odd (div 2 in A)",
        iv "x" =. T_int.mk_mul (i 2) (T_int.mk_div Value.Euclidean (iv "x") (i 2)),
        iv "x" =. T_int.mk_add (T_int.mk_mul (i 2) (iv "y")) (i 1) );
      ( "mixed Int/Real",
        Formula.and_of
          [ T_irb.mk_int_to_real (iv "x") >=. rv "r"; rv "r" >=. r "1/2" ],
        iv "x" <=. i 0 );
      ( "shared array, local index",
        Formula.and_of
          [ iv "j" =. i 0; T_array.mk_select T_int.SInt T_int.SInt (av "a") (iv "j") >. i 0 ],
        T_array.mk_select T_int.SInt T_int.SInt (av "a") (i 0) <=. i 0 );
      ( "local array, shared index",
        Formula.and_of
          [
            av "b"
            =. T_array.mk_store T_int.SInt T_int.SInt (av "c") (iv "k") (iv "x");
            T_array.mk_select T_int.SInt T_int.SInt (av "b") (iv "k") <=. i 0;
          ],
        iv "x" >. i 0 );
      ( "Boolean condition of an ite term",
        Formula.and_of
          [ iv "y" =. T_bool.mk_if_then_else (bv "b") (iv "x") (T_int.mk_add (iv "x") (i 1)); iv "y" <=. i 0 ],
        Formula.and_of [ iv "x" >=. i 1; Formula.of_bool_var (Ident.Tvar "b") ] );
      ( "Boolean ite formula",
        Formula.eq
          (T_bool.mk_if_then_else (bv "b")
             (T_bool.of_formula (iv "x" >. i 0))
             (T_bool.of_formula (iv "x" <. i 0)))
          (T_bool.mk_true ()),
        iv "x" =. i 0 );
      ( "a name of A at another sort in B",
        Formula.and_of [ iv "w" >=. i 1; iv "z" =. iv "w" ],
        Formula.and_of [ iv "z" <=. i 0; Formula.of_bool_var (Ident.Tvar "w") ] );
      ( "same name, Int in A and Real in B",
        Formula.and_of [ iv "w" >=. i 1; iv "z" =. iv "w" ],
        Formula.and_of [ iv "z" <=. i 0; rv "w" >=. r "0" ] );
      ("unsatisfiable A", Formula.and_of [ iv "u" >=. i 1; iv "u" <=. i 0 ], iv "x" >=. i 0);
      ("unsatisfiable B", iv "x" >=. i 0, Formula.mk_false ());
      ( "non-linear only",
        iv "y" =. T_int.mk_mul (iv "x") (iv "x"),
        iv "y" <. i 0 );
      ( "non-linear on both sides",
        Formula.and_of [ iv "y" =. T_int.mk_mul (iv "x") (iv "x"); iv "y" <=. i 3 ],
        Formula.and_of [ iv "x" =. T_int.mk_mul (iv "z") (iv "z"); iv "x" >=. i 2 ] );
    ]

let () =
  let undecided = ref 0 in
  let sat phis =
    Z3Smt.Z3interface.check_sat ~id:None (get_fenv ()) phis
  in
  let leaves =
    I.[ Spacer_chc; Qe_strongest; Qe_weakest; Farkas_lra; Farkas_lia; Mbp_cover 8 ]
  in
  List.iter (contract_pairs ()) ~f:(fun (name, a, b) ->
      (match sat [ a; b ] with
      | `Unsat -> ()
      | _ -> check (sprintf "pair %s: A /\\ B unsatisfiable" name) false);
      let args = shared a b in
      List.iter leaves ~f:(fun leaf ->
          let tag = sprintf "%s on %s" (I.leaf_name leaf) name in
          match
            I.binary ~leaves:[ leaf ] ~solve_chc:(Lazy.force spacer_solver)
              ~qelim:z3_qelim args a (Formula.mk_neg b)
          with
          | I.Interpolant itp ->
              let vocab =
                Set.is_subset (Formula.term_sort_env_of itp)
                  ~of_:(Set.Poly.of_list args)
              in
              let qf = Formula.is_quantifier_free itp in
              let first = sat [ a; Formula.mk_neg itp ] in
              let second = sat [ itp; b ] in
              let decided =
                function `Sat _ | `Unsat -> true | _ -> false
              in
              printf "  %s: %s\n%!" tag (Formula.str_of itp);
              if not (decided first && decided second) then (
                incr undecided;
                printf "  UNDECIDED check %s\n%!" tag);
              (* every leaf but the CHC one claims a quantifier-free answer
                 (Spacer's answers over arrays may be quantified) *)
              check (tag ^ ": quantifier-free")
                (qf || Stdlib.( = ) leaf I.Spacer_chc);
              check (tag ^ ": arguments only") vocab;
              check (tag ^ ": A => I")
                (match first with `Sat _ -> false | _ -> true);
              check (tag ^ ": I /\\ B unsat")
                (match second with `Sat _ -> false | _ -> true)
          | I.No_interpolant ->
              check (tag ^ ": no interpolant claimed of an unsat pair") false
          | I.Declined -> printf "  %s: declined\n%!" tag
          | exception exn when not (Common.Timer.is_async exn) ->
              check
                (sprintf "%s: raised %s" tag (Exn.to_string exn))
                false));
  printf "contract probes: %d checks undecided\n%!" !undecided

(* The same pairs through Spacer's blocking loop alone (no leaves behind
   it), with its default options, with division by a literal admitted
   ([rem_numeral]), and with the summing and weakening steps on. *)
let () =
  let sat phis = Z3Smt.Z3interface.check_sat ~id:None (get_fenv ()) phis in
  let base : I.blocking =
    {
      max_rounds = 100;
      sum_bounds = false;
      expand_bounds = I.Keep_numerals;
      rem_numeral = false;
      phi1_bounds = false;
    }
  in
  let variants =
    [
      ("blocking", base);
      ("blocking_rem", { base with rem_numeral = true });
      ( "blocking_sum_weaken_bounds",
        {
          base with
          rem_numeral = true;
          sum_bounds = true;
          expand_bounds = I.Weaken_numerals { strict = true };
          phi1_bounds = true;
        } );
    ]
  in
  List.iter (contract_pairs ()) ~f:(fun (name, a, b) ->
      let args = shared a b in
      List.iter variants ~f:(fun (vname, blk) ->
          let tag = sprintf "%s on %s" vname name in
          match
            I.binary ~search:(I.Spacer_blocking blk) ~leaves:[]
              ~solve_chc:(Lazy.force spacer_solver) ~qelim:z3_qelim args a
              (Formula.mk_neg b)
          with
          | I.Interpolant itp ->
              printf "  %s: %s\n%!" tag (Formula.str_of itp);
              check (tag ^ ": arguments only")
                (Set.is_subset (Formula.term_sort_env_of itp)
                   ~of_:(Set.Poly.of_list args));
              check (tag ^ ": A => I")
                (match sat [ a; Formula.mk_neg itp ] with
                | `Sat _ -> false
                | _ -> true);
              check (tag ^ ": I /\\ B unsat")
                (match sat [ itp; b ] with `Sat _ -> false | _ -> true)
          | I.No_interpolant ->
              check (tag ^ ": no interpolant claimed of an unsat pair") false
          | I.Declined -> printf "  %s: declined\n%!" tag
          | exception exn when not (Common.Timer.is_async exn) ->
              check (sprintf "%s: raised %s" tag (Exn.to_string exn)) false))

(* The same pairs as the two-clause systems [P(args) <= A] and
   [bot <= P(args) /\ B] of the recursion-free searches, with the leaves
   [mucyc_unwind_interp.json] gives them: [Solved] must map [P] to an
   interpolant (checked as above), [No_solution] is a violation. *)
let () =
  let module R = Interpolation.RecursionFreeChc in
  let sat phis = Z3Smt.Z3interface.check_sat ~id:None (get_fenv ()) phis in
  let p = Ident.Pvar "P" in
  List.iter (contract_pairs ()) ~f:(fun (name, a, b) ->
      let args = shared a b in
      let app =
        { R.pred = p; args = List.map args ~f:(fun (v, s) -> Term.mk_var v s) }
      in
      let sys =
        {
          R.preds = [ (p, args) ];
          clauses =
            [
              { R.head = Some app; body = []; phi = a };
              { R.head = None; body = [ app ]; phi = b };
            ];
        }
      in
      List.iter [ R.Single_refutation; R.Atomic_template ] ~f:(fun search ->
          let tag =
            sprintf "%s on %s"
              (match search with
              | R.Single_refutation -> "single_refutation"
              | R.Atomic_template -> "atomic_template")
              name
          in
          match
            R.solve ~search
              ~leaves:I.[ Farkas_lia; Farkas_lra; Spacer_chc ]
              ~solve_chc:(Lazy.force spacer_solver) ~qelim:z3_qelim
              ~timeout:10000 ~id:None sys
          with
          | R.Solved theta ->
              let itp = List.Assoc.find_exn theta p ~equal:Ident.pvar_equal in
              printf "  %s: %s\n%!" tag (Formula.str_of itp);
              check (tag ^ ": quantifier-free") (Formula.is_quantifier_free itp);
              check (tag ^ ": arguments only")
                (Set.is_subset (Formula.term_sort_env_of itp)
                   ~of_:(Set.Poly.of_list args));
              check (tag ^ ": A => I")
                (match sat [ a; Formula.mk_neg itp ] with
                | `Unsat -> true
                | _ -> false);
              check (tag ^ ": I /\\ B unsat")
                (match sat [ itp; b ] with `Unsat -> true | _ -> false)
          | R.No_solution _ ->
              check (tag ^ ": no solution claimed of an unsat pair") false
          | R.Declined why -> printf "  %s: declined (%s)\n%!" tag why
          | exception exn when not (Common.Timer.is_async exn) ->
              check (sprintf "%s: raised %s" tag (Exn.to_string exn)) false))

let () =
  printf "%d ok, %d violations\n" !oks !fails;
  if !fails > 0 then exit 1
