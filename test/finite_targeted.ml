(* Does the targeted finite instance ([finite_forall_sorts.targeted])
 * build the same problem as substituting into every clause?
 *
 * The finite instantiation of a universally quantified sort replaces the sort
 * by an n-constructor enumeration throughout a problem.  With the switch on, a
 * clause whose sorts, binders, symbols, unknowns and applied functions reach no
 * quantified sort is kept as it is, without the round trip through the other
 * term representation and the substitution the switch-off path gives every
 * clause.  The two must give the same instance.
 *
 * For each problem and each size n in {1, 2}, the instance is built both ways
 * the way the pass builds it for its nested solve (the enumeration registered,
 * the substituted environments installed), then normalised as the pass
 * normalises it ([normalize], [to_nnf], [to_cnf]) with every fresh-name counter
 * reset first.  The raw instances and the normalised ones must be the same
 * values (the unknowns' signatures and every formula with its variables' sorts,
 * compared structurally) and print the same.
 *
 * The problems are 400 random ones over two quantified sorts, an arity-zero
 * datatype whose field is a quantified sort (the by-name monomorphisation of a
 * front end), a parametric list used at a quantified sort (the reader refuses
 * one problem using it at a quantified sort and at Int), a record
 * over Int, a function over a quantified sort and one over Int, and unknowns
 * over each, mixing clauses that mention a quantified sort only through a
 * clause variable, a nested binder, a constructor under one, an unknown, a
 * datatype field or an applied function with clauses that mention none, each
 * compared as read and after normalisation, plus one built directly whose only
 * mention of a quantified sort is a binder nested in its formula (the reader
 * lifts such binders out; the pass's input after elimination need not).
 *
 * It must not pass vacuously: the random problems must leave clauses
 * untouched, and two mutants of the clause test -- one that reads only the
 * clause variables' sorts, one that touches nothing -- must each give a
 * different instance on some problem.
 *
 * Given files on the command line, it compares those instead (the random
 * problems are skipped).  A file is counted as compared only when the pass
 * would instantiate it (a quantified sort in an unknown's signature) and the
 * targeted build left at least one clause untouched.
 *
 * Per file, the build time of each way is printed (TIME lines).  Run from the
 * repository root:
 *   dune build test/finite_targeted.exe && ./_build/default/test/finite_targeted.exe [file.smt2 ...] *)

open Core
open Ast
open Ast.LogicOld
module P = Preprocessing.Preprocessor

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

let reset_counters () =
  List.iter
    Ident.
      [
        tvar_count;
        dontcare_count;
        dummy_tvar_count;
        svar_count;
        evar_count;
        rvar_count;
        pvar_count;
        parameter_cout;
        head_arg_count;
      ]
    ~f:(fun c -> Atomic.set c 0)

let parse_file file =
  PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
    ~skolem_pred:true file

let parse text =
  let file = Filename_unix.temp_file "finite_targeted" ".smt2" in
  Out_channel.write_all file ~data:text;
  let pcsp = parse_file file in
  Sys_unix.remove file;
  pcsp

let enumeration n name =
  List.fold (List.init n ~f:Fn.id)
    ~init:(Datatype.make name [ Datatype.mk_dt name [] ] Datatype.FDt)
    ~f:(fun dt i ->
      Datatype.add_cons dt @@ Datatype.mk_cons @@ sprintf "%s_%d" name i)

(* the quantified sorts the pass instantiates: those of the unknowns *)
let svars_of pcsp =
  Set.Poly.union_list
  @@ List.map (Map.Poly.data (PCSP.Problem.senv_of pcsp)) ~f:(fun so ->
      Term.svs_of_sort @@ Logic.ExtTerm.to_old_sort so)

(* A problem as a value [Stdlib.compare] can read: the unknowns' signatures
   and every formula with its variables' sorts, as lists (a Base set or map
   holds its comparator, a closure, which [compare] raises on).  The printed
   form is not enough: it shows no sort, so it does not see the substitution
   at all.  Values built by different insertions into one set are compared
   in the set's own order, which is the order [to_list] gives. *)
let key p =
  ( Map.Poly.to_alist (PCSP.Problem.senv_of p),
    List.map (Set.to_list (PCSP.Problem.formulas_of p)) ~f:(fun (senv, t) ->
        (Map.Poly.to_alist senv, t)) )

let same a b =
  Stdlib.compare (key a) (key b) = 0
  && String.equal (PCSP.Problem.str_of a) (PCSP.Problem.str_of b)

let normalised p =
  reset_counters ();
  PCSP.Problem.to_cnf @@ PCSP.Problem.to_nnf @@ PCSP.Problem.normalize p

(* builds the size-n instance both ways (and, given [mutants], the mutants'
   clause sets); returns whether the raw and the normalised instances agree,
   how many clauses the targeted build left untouched, the two build times and
   the mutants' agreement with the full build *)
let compare_at ?(mutants = false) pcsp n =
  let svars = svars_of pcsp in
  let smap =
    Map.Poly.of_alist_exn
    @@ List.map (Set.to_list svars) ~f:(fun sv ->
        let name =
          PCSatCommon.CellQual.finite_sort_instance_name n
            (Ident.name_of_svar sv)
        in
        let dt = enumeration n name in
        update_dtenv @@ DTEnv.update_dt (get_dtenv ()) dt;
        (sv, T_dt.SDT dt))
  in
  let dtenv = get_dtenv () and fenv = get_fenv () in
  let dtenv_substituted, fenv_substituted = P.finite_instance_envs smap dtenv fenv in
  set_dtenv dtenv_substituted;
  set_fenv fenv_substituted;
  Exn.protect
    ~finally:(fun () ->
      set_dtenv dtenv;
      set_fenv fenv)
    ~f:(fun () ->
      let t0 = Time_float.now () in
      let full =
        P.finite_instance_problem smap ~dtenv_substituted ~fenv_substituted pcsp
      in
      let t1 = Time_float.now () in
      let targeted =
        P.finite_instance_problem ~targeted:true ~fenv smap ~dtenv_substituted
          ~fenv_substituted pcsp
      in
      let t2 = Time_float.now () in
      let touch =
        P.clause_reaches_sort_key smap ~exi_senv:(PCSP.Problem.senv_of pcsp)
          ~fenv
      in
      let untouched =
        Set.count (PCSP.Problem.formulas_of pcsp) ~f:(fun c -> not (touch c))
      in
      let f (uni_senv, phi) =
        ( Map.Poly.map uni_senv ~f:(Term.subst_sorts_sort smap),
          Formula.subst_sorts smap phi )
      in
      let mutant_results =
        if not mutants then []
        else
          let full_cls = PCSP.Problem.map_old pcsp ~f in
          let keys sv = Map.Poly.mem smap sv in
          List.map
            [
              (fun (uni_senv, _) ->
                Map.Poly.exists uni_senv
                  ~f:(Logic.ExtTerm.sort_reaches_svar keys));
              (fun _ -> false);
            ]
            ~f:(fun touch ->
              same full_cls (PCSP.Problem.map_old_where pcsp ~touch ~f))
      in
      let raw_same =
        same full targeted
      in
      let norm_same = same (normalised full) (normalised targeted) in
      ( raw_same,
        norm_same,
        untouched,
        Time_float.Span.to_sec (Time_float.diff t1 t0),
        Time_float.Span.to_sec (Time_float.diff t2 t1),
        mutant_results ))

(* ---------------------------------------------------------- random problems *)

let header =
  "(set-logic DQHORN)\n\
   (declare-forall-sort T)\n\
   (declare-forall-sort U)\n\
   (declare-datatypes ((Box<T> 0)) (((box (unbox T)))))\n\
   (declare-datatypes ((Pair 0)) (((pair (fst Int) (snd Int)))))\n\
   (declare-datatypes ((Lst 1)) ((par (A) ((nil) (cons (hd A) (tl (Lst A)))))))\n\
   (define-fun same ((a T) (b T)) Bool (= a b))\n\
   (define-fun pos ((a Int)) Bool (> a 0))\n\
   (declare-fun X (T) Bool)\n\
   (declare-fun V (U Int) Bool)\n\
   (declare-fun Y (Int) Bool)\n\
   (declare-fun Z (Int Int) Bool)\n\
   (declare-fun W (Box<T> Int) Bool)\n"

(* clause templates: the first group mentions no quantified sort, the second
   mentions one in the way its comment names *)
let plain =
  [|
    "(assert (forall ((x Int)) (=> (> x 0) (Y x))))";
    "(assert (forall ((x Int) (y Int)) (=> (and (Y x) (= y (+ x 1))) (Z x y))))";
    "(assert (forall ((p Pair)) (=> (Y (fst p)) (Y (snd p)))))";
    "(assert (forall ((p Pair) (q Pair)) (=> (and (= p (pair 1 2)) (Y (fst \
     q))) (Z (snd p) (fst q)))))";
    "(assert (forall ((x Int) (y Int)) (=> (and (Z x y) (pos y)) (Y (- y x)))))";
    "(assert (forall ((x Int)) (=> (and (Y x) (forall ((z Int)) (Z x z))) (Y \
     (* 2 x)))))";
    "(assert (forall ((x Int)) (=> (Y x) (>= x (- 3)))))";
  |]

let with_t =
  [|
    (* a clause variable *)
    "(assert (forall ((x T)) (X x)))";
    (* an applied function over T *)
    "(assert (forall ((x T) (y T)) (=> (and (X x) (X y)) (same x y))))";
    (* an arity-zero datatype whose field is T *)
    "(assert (forall ((b Box<T>) (n Int)) (=> (W b n) (X (unbox b)))))";
    (* a parametric datatype at T *)
    "(assert (forall ((l (Lst T)) (n Int)) (=> (and ((_ is cons) l) (X (hd \
     l))) (Y n))))";
    (* a nested binder only *)
    "(assert (forall ((n Int)) (=> (and (Y n) (forall ((x T)) (X x))) (Y (+ n \
     1)))))";
    (* a constructor symbol over T, under a nested existential (the reader
       does not resolve a quantified sort inside [as], so a closed [nil] at
       [Lst T] cannot be written on its own) *)
    "(assert (forall ((n Int)) (=> (and (Y n) (exists ((l (Lst T))) ((_ is \
     nil) (tl l)))) (Y 0))))";
    (* an unknown over another quantified sort *)
    "(assert (forall ((u U) (n Int)) (=> (and (V u n) (Y n)) (V u (+ n 1)))))";
    (* an unknown only *)
    "(assert (forall ((b Box<T>)) (=> (W b 0) (W b 1))))";
  |]

let random_problem () =
  let k = 2 + Random.int 6 and m = 1 + Random.int 3 in
  let pick a = a.(Random.int (Array.length a)) in
  header
  ^ String.concat ~sep:"\n"
      (List.init k ~f:(fun _ -> pick plain) @ List.init m ~f:(fun _ -> pick with_t))
  ^ "\n(check-sat)\n"

let files = List.tl_exn (Array.to_list (Sys.get_argv ()))

let () =
  if List.is_empty files then (
  Random.init 20261007;
  let untouched_total = ref 0 and mutant_caught = Array.create ~len:2 false in
  for i = 1 to 400 do
    let text = random_problem () in
    (* as read, where a quantifier nested in a premise is still a binder
       inside the formula, and after the normalisation the pass's input has
       been through *)
    let read = parse text in
    List.iter
      [ ("as read", read); ("normalised", PCSP.Problem.to_nnf @@ PCSP.Problem.normalize read) ]
      ~f:(fun (form, pcsp) ->
        List.iter [ 1; 2 ] ~f:(fun n ->
            let raw, norm, untouched, _, _, muts =
              compare_at ~mutants:true pcsp n
            in
            untouched_total := !untouched_total + untouched;
            List.iteri muts ~f:(fun j same ->
                if not same then mutant_caught.(j) <- true);
            check (sprintf "random %d (%s) size %d: raw instance equal" i form n) raw;
            check
              (sprintf "random %d (%s) size %d: normalised instance equal" i form n)
              norm))
  done;
  (* a clause that mentions T only through a binder nested in its formula,
     which no problem the reader returns has (it lifts such a binder out), but
     the pass's input after elimination can *)
  (let read = parse (random_problem ()) in
   let t_sort =
     match
       Map.Poly.find (PCSP.Problem.senv_of read) (Ident.Tvar "X")
     with
     | Some so -> List.hd_exn (Logic.Sort.args_of so) |> Logic.ExtTerm.to_old_sort
     | None -> failwith "no X"
   in
   let n = Ident.Tvar "n" and x = Ident.Tvar "x" in
   let nested =
     ( Map.Poly.singleton n T_int.SInt,
       Formula.or_of
         [
           Formula.mk_atom
             (Atom.mk_pvar_app (Ident.Pvar "Y") [ T_int.SInt ]
                [ Term.mk_var n T_int.SInt ]);
           Formula.exists [ (x, t_sort) ]
             (Formula.mk_neg
                (Formula.mk_atom
                   (Atom.mk_pvar_app (Ident.Pvar "X") [ t_sort ]
                      [ Term.mk_var x t_sort ])));
         ] )
   in
   let pcsp =
     PCSP.Problem.of_old_formulas ~params:(PCSP.Problem.params_of read)
       (Set.Poly.singleton nested)
   in
   List.iter [ 1; 2 ] ~f:(fun n ->
       let raw, norm, _, _, _, muts = compare_at ~mutants:true pcsp n in
       List.iteri muts ~f:(fun j same ->
           if not same then mutant_caught.(j) <- true);
       check (sprintf "nested binder size %d: raw instance equal" n) raw;
       check (sprintf "nested binder size %d: normalised instance equal" n) norm));
  check "random problems leave clauses untouched" (!untouched_total > 0);
  check "mutant reading only clause variables is caught" mutant_caught.(0);
  check "mutant touching nothing is caught" mutant_caught.(1);
  printf "random: %d untouched clauses over 400 problems x 2 sizes\n%!"
    !untouched_total)

(* ------------------------------------------------------------ corpus files *)

let () =
  let compared = ref 0 and skipped = ref 0 in
  List.iter files ~f:(fun file ->
      match
        Common.Timer.try_with_sync (fun () ->
            PCSP.Problem.to_nnf @@ PCSP.Problem.normalize @@ parse_file file)
      with
      | None ->
          incr skipped;
          printf "SKIP %s (not read)\n%!" file
      | Some pcsp when Set.is_empty (svars_of pcsp) ->
          incr skipped;
          printf "SKIP %s (no quantified sort in an unknown)\n%!" file
      | Some pcsp ->
          let total = Set.length (PCSP.Problem.formulas_of pcsp) in
          List.iter [ 1; 2 ] ~f:(fun n ->
              let raw, norm, untouched, t_full, t_tgt, _ = compare_at pcsp n in
              printf "TIME %s size %d clauses %d untouched %d full %.3f s targeted \
                      %.3f s raw %s normalised %s\n%!"
                file n total untouched t_full t_tgt
                (if raw then "same" else "DIFF")
                (if norm then "same" else "DIFF");
              if n = 1 && untouched > 0 then incr compared;
              check (sprintf "%s size %d: normalised instance equal" file n) norm))
  ;
  printf "files: %d compared with an untouched clause, %d skipped\n" !compared
    !skipped;
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
