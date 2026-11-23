(* Does linear-arithmetic model-based projection keep its contract on random inputs?

   [test/mbp_contract.ml] checks hand-written cases of every theory.  This draws random
   conjunctions of linear atoms over x, y, z -- comparisons strict and non-strict,
   equations and disequations with non-unit coefficients, divisibility atoms and their
   negations, and integer quotients and remainders of all four rounding modes
   (Euclidean, truncated, flooring, ceiling) with negative divisors -- takes a model
   of each from Z3, eliminates
   x, and asks Z3 whether the result
     (1) no longer mentions x,
     (2) holds in the model, and
     (3) implies  exists x. input.
   A phase runs either [Mbp.LIA] / [Mbp.LRA] on the normalized atoms, or the whole
   driver [Interpolation.MbpProject.get_mbp_with] on the formula, which is where a
   quotient or remainder is turned into fresh variables before the theory rule runs.
   A projection that raises is counted, not failed: every caller falls back on the
   model's value then.  The exactness of the quotient and remainder axioms the driver
   adds is [test/div_mod_modes.ml]'s question.

   Build and run with
     dune build test/mbp_arith_fuzz.exe && ./_build/default/test/mbp_arith_fuzz.exe
   Expected output: every phase with 0 violations; exit status 0.
   [./_build/default/test/mbp_arith_fuzz.exe SEED N FLAGS] runs one phase, FLAGS letters
   among r (reals), n (with r: a non-linear atom x * y + c >= 0 among them),
   w (wider coefficients, more atoms), d (divisors 1, -1 and negative),
   m (quotient and remainder terms), p (the whole driver), t (trace the projection). *)
open Core
open Ast
open Ast.LogicOld

let fenv = Map.Poly.empty

let sat phi =
  (* a term Z3 cannot encode is an undecided query, not a verdict *)
  try Z3Smt.Z3interface.check_sat ~timeout:(Some 5000) ~id:None fenv [ phi ]
  with Failure _ -> `Timeout

let contract_phase ~seed ~n flags =
  let has c = String.mem flags c in
  let real = has 'r' and mods = has 'm' and wide = has 'w' in
  let no_print (s : string lazy_t) =
    if has 't' then printf "   %s\n%!" (Lazy.force s)
  in
  let st = Random.State.make [| seed |] in
  let rint lo hi = lo + Random.State.int st (hi - lo + 1) in
  let sort = if real then T_real.SReal else T_int.SInt in
  let v name = Term.mk_var (Ident.Tvar name) sort in
  let num k =
    if real then T_real.mk_real (Q.of_int k) else T_int.mk_int (Z.of_int k)
  in
  let mul k t =
    if real then T_real.mk_rmul (num k) t else T_int.mk_mul (num k) t
  in
  let add a b = if real then T_real.mk_radd a b else T_int.mk_add a b in
  let lin () =
    let w = if wide then 7 else 4 in
    let a = rint (-w) w and b = rint (-3) 3 and c = rint (-3) 3 in
    let k = rint (-6) 6 in
    let t = mul (if a = 0 then 1 else a) (v "x") in
    let t = if b = 0 then t else add t (mul b (v "y")) in
    let t = if c = 0 then t else add t (mul c (v "z")) in
    add t (num k)
  in
  let divisor () =
    if has 'd' then
      match rint 0 5 with 0 -> -rint 2 4 | 1 -> 1 | 2 -> -1 | _ -> rint 2 4
    else rint 2 4
  in
  let divrem () =
    (* Z3 encodes all four modes, so the oracle checks the driver's reading of each *)
    let m =
      match rint 0 3 with
      | 0 -> Value.Euclidean
      | 1 -> Value.Truncated
      | 2 -> Value.Flooring
      | _ -> Value.Ceiling
    in
    let d = if rint 0 2 = 0 then -rint 2 3 else rint 2 3 in
    let e = if rint 0 1 = 0 then v "x" else add (v "x") (v "y") in
    (if rint 0 1 = 0 then T_int.mk_rem else T_int.mk_div) m e (num d)
  in
  let atom () =
    let t = lin () and zero = num 0 in
    let eq a b = Atom.mk_app (Predicate.Psym T_bool.Eq) [ a; b ] in
    let neq a b = Atom.mk_app (Predicate.Psym T_bool.Neq) [ a; b ] in
    if real then
      match rint 0 (if has 'n' then 6 else 5) with
      | 6 ->
          (* a non-linear atom: no bound rule reads it, so it stays among the
             atoms the projection substitutes into *)
          T_real.mk_rgeq (add (T_real.mk_rmul (v "x") (v "y")) (num (rint (-3) 3))) zero
      | 0 -> T_real.mk_rgeq t zero
      | 1 -> T_real.mk_rgt t zero
      | 2 -> T_real.mk_rleq t zero
      | 3 -> T_real.mk_rlt t zero
      | 4 -> eq t zero
      | _ -> neq t zero
    else
      match rint 0 9 with
      | 0 -> T_int.mk_geq t zero
      | 1 -> T_int.mk_gt t zero
      | 2 -> T_int.mk_leq t zero
      | 3 -> T_int.mk_lt t zero
      | 4 -> eq t zero
      | 5 -> neq t zero
      | 6 -> T_int.mk_pdiv (num (divisor ())) t
      | 7 -> T_int.mk_not_pdiv (num (divisor ())) t
      | 8 when mods -> eq (divrem ()) (add (v "y") (num (rint (-2) 2)))
      | _ -> T_int.mk_geq t zero
  in
  let x = Ident.Tvar "x" in
  let ok = ref 0 and viol = ref 0 and raised = ref 0 in
  let unsat_in = ref 0 and undec = ref 0 in
  for i = 1 to n do
    let atoms =
      List.init (rint 1 (if wide then 6 else 4)) ~f:(fun _ -> atom ())
    in
    let conj = Formula.and_of @@ List.map atoms ~f:Formula.mk_atom in
    match sat conj with
    | `Sat m -> (
        let model =
          List.fold [ "x"; "y"; "z" ]
            ~init:
              (Map.Poly.of_alist_reduce ~f:(fun a _ -> a)
              @@ List.filter (remove_dontcare m) ~f:(fun (y, _) ->
                  List.mem [ "x"; "y"; "z" ] (Ident.name_of_tvar y)
                    ~equal:String.equal))
            ~f:(fun m s ->
              if Map.Poly.mem m (Ident.Tvar s) then m
              else Map.Poly.set m ~key:(Ident.Tvar s) ~data:(num 0))
        in
        let project () =
          if has 'p' then
            Interpolation.MbpProject.get_mbp_with
              ~conditionals:Interpolation.MbpProject.All_paths
              ~check_validity:false ~print:no_print model
              (Set.Poly.singleton (x, sort))
              conj
          else
            (* the real callers hand the theory rules normalized atoms *)
            let atoms = List.map atoms ~f:Normalizer.normalize_atom in
            Formula.and_of @@ List.map ~f:Formula.mk_atom @@ Set.to_list
            @@ (if real then Mbp.LRA.model_based_projection
                else Mbp.LIA.model_based_projection)
                 ~print:no_print model x (Set.Poly.of_list atoms)
        in
        match project () with
        | exception e ->
            incr raised;
            if has 't' then
              printf "RAISED %d %s: %s\n%!" i (Formula.str_of conj)
                (Exn.to_string e)
        | res -> (
            let show what =
              incr viol;
              printf "VIOLATION [%s seed %d case %d] %s\n  input: %s\n  model: %s\n  result: %s\n%!"
                flags seed i what (Formula.str_of conj) (TermSubst.str_of model)
                (Formula.str_of res)
            in
            let holds =
              try Evaluator.eval @@ Evaluator.simplify @@ Formula.subst model res
              with _ -> false
            in
            if Set.mem (Formula.fvs_of res) x then
              show "(1) the result still mentions x"
            else if not holds then show "(2) the model does not satisfy the result"
            else
              match
                sat (Formula.mk_and res
                       (Formula.mk_neg (Formula.mk_exists [ (x, sort) ] conj)))
              with
              | `Unsat -> incr ok
              | `Sat _ -> show "(3) the result does not imply exists x. input"
              | _ -> incr undec))
    | `Unsat -> incr unsat_in
    | _ -> incr undec
  done;
  printf
    "phase %S seed %d: %d ok, %d violations, %d raised, %d unsatisfiable inputs, %d undecided\n%!"
    flags seed !ok !viol !raised !unsat_in !undec;
  !viol

let () =
  let argv = Sys.get_argv () in
  let bad =
    if Array.length argv > 1 then
      let flags = if Array.length argv > 3 then argv.(3) else "" in
      contract_phase ~seed:(Int.of_string argv.(1))
        ~n:(if Array.length argv > 2 then Int.of_string argv.(2) else 300)
        flags
    else
      List.sum
        (module Int)
        [ "wd"; "wr"; "mp" ]
        ~f:(fun flags -> contract_phase ~seed:1 ~n:150 flags)
  in
  if bad > 0 then exit 1
