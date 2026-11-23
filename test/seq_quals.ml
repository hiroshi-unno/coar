(* Two qualifier families a sequence gets from the clauses, beside the ones an
   array already had.

   A WRITE: a clause that builds [seq.store s i v] from an unknown's arguments
   offers that unknown the equality [t = seq.store s i v] with its other
   sequence arguments.  The writes are taken from the problem, so a problem
   with none contributes nothing, and the equalities appear only with the
   switch.

   A READ: an atom about a sequence's elements, [seq.nth s j > b] under
   [0 <= j <= i], is lifted to the sequence's cell columns as an array read is,
   giving [#cval@s > b] and [0 <= #cidx@s <= i].  A cell of a sequence exists
   only inside [0 <= j < seq.len s] (or at the sentinel, whose value is a
   constant), and the read-back puts that range in front of the universal, so
   what must never come out of the lifting is a qualifier that still reads the
   sequence: that read would carry no range premise.  A lifted schema also
   instantiates nothing unless the template gives the sequence cells.

   No benchmark can state any of this: an input records a problem, not the
   qualifiers a run derives from it.  The clauses are parsed from SMT-LIB text
   and handed to the qualifier generator directly.

     dune build test/seq_quals.exe && ./_build/default/test/seq_quals.exe
   (from the repository root: the generator's configuration is read from
   config/pcsat/qualifier/tb_cell.json) *)
open Core
open Ast
open Ast.LogicOld
module C = PCSatCommon.CellQual
module G = Qualifier.Generator

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    print_endline ("VIOLATION " ^ name))

let problem_of text =
  let file = Filename_unix.temp_file "seq_quals" ".smt2" in
  Out_channel.write_all file ~data:text;
  let pcsp =
    PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:false file
  in
  Sys_unix.remove file;
  (* the generator reads clauses, as the solution template hands them over *)
  PCSP.Problem.to_cnf (PCSP.Problem.to_nnf pcsp)

let base_config =
  lazy
    (match
       G.Config.of_yojson
         (Yojson.Safe.from_file "./config/pcsat/qualifier/tb_cell.json")
     with
    | Ok c -> c
    | Error e -> failwith e)

(* The qualifiers the generator offers [pvar], as formulas, under [cfg]. *)
let quals_of cfg pcsp pvar sorts =
  let module Gen =
    G.Make
      (struct
        let config = cfg
      end)
      (struct
        let problem = pcsp
      end)
  in
  let params = sort_env_list_of_sorts sorts in
  List.concat_map (List.init Gen.num_of_domains ~f:Fn.id) ~f:(fun n ->
      Set.to_list
      @@ Gen.generate (Ident.Pvar pvar) params Set.Poly.empty
           (Map.Poly.empty, ClauseGraph.create ())
           n)
  |> List.map ~f:snd

let mentions_store phi =
  not @@ Set.is_empty @@ Formula.filtered_terms_of ~f:T_seq.is_store phi

let cfg ?(lift_index = true) ?(lift_read = false) ~nth ~store () =
  let base = Lazy.force base_config in
  {
    base with
    G.Config.families =
      {
        base.families with
        lift =
          {
            base.families.lift with
            index = (if lift_index then Lift { max_vars = 1 } else Off);
            read = lift_read;
            seq_nth = nth;
          };
        seq_store_equalities = store;
      };
  }

let seqi = T_seq.mk_seq_sort T_int.SInt

(* {1 The write family} *)

(* [R] takes the old sequence, the index and another sequence; the clause
   writes into the old one and hands the result to [W].  No atom of the clause
   mentions only one unknown's arguments, so the ordinary extraction offers
   neither unknown anything about the write. *)
let write_problem =
  "(set-logic HORN)\n\
   (declare-fun R ((Seq Int) Int (Seq Int)) Bool)\n\
   (declare-fun W ((Seq Int) Int (Seq Int)) Bool)\n\
   (assert (forall ((s (Seq Int)) (i Int) (t (Seq Int)) (u (Seq Int)))\n\
  \  (=> (and (R s i t) (= u (seq.store s i 0))) (W u i t))))\n\
   (assert (forall ((s (Seq Int)) (i Int) (t (Seq Int)))\n\
  \  (=> (W s i t) (= (seq.len s) (seq.len t)))))\n\
   (check-sat)\n"

(* the same shape with no write *)
let no_write_problem =
  "(set-logic HORN)\n\
   (declare-fun R ((Seq Int) Int (Seq Int)) Bool)\n\
   (declare-fun W ((Seq Int) Int (Seq Int)) Bool)\n\
   (assert (forall ((s (Seq Int)) (i Int) (t (Seq Int)) (u (Seq Int)))\n\
  \  (=> (and (R s i t) (= u (seq.++ s (seq.unit 0)))) (W u i t))))\n\
   (assert (forall ((s (Seq Int)) (i Int) (t (Seq Int)))\n\
  \  (=> (W s i t) (= (seq.len s) (seq.len t)))))\n\
   (check-sat)\n"

let () =
  let sorts = [ seqi; T_int.SInt; seqi ] in
  let pcsp = problem_of write_problem in
  let on = quals_of (cfg ~nth:false ~store:true ()) pcsp "R" sorts in
  let off = quals_of (cfg ~nth:false ~store:false ()) pcsp "R" sorts in
  let stores_on = List.filter on ~f:mentions_store in
  printf "write family: %d with the switch, %d without\n"
    (List.length stores_on)
    (List.length (List.filter off ~f:mentions_store));
  List.iter stores_on ~f:(fun q -> printf "  %s\n" (Formula.str_of q));
  check "a write offers a store equality with the switch"
    (not (List.is_empty stores_on));
  check "every offered write qualifier is a store equality"
    (List.for_all stores_on ~f:C.is_seq_store_equality);
  check "no store equality without the switch"
    (not (List.exists off ~f:mentions_store));
  (* the write's variables are not all arguments of [W], so [W] gets none *)
  check "an unknown not holding the write's variables gets none"
    (not
       (List.exists ~f:mentions_store
          (quals_of (cfg ~nth:false ~store:true ()) pcsp "W" sorts)));
  let pcsp' = problem_of no_write_problem in
  check "a problem with no write contributes no store equality"
    (not
       (List.exists ~f:mentions_store
          (quals_of (cfg ~nth:false ~store:true ()) pcsp' "R" sorts)))

(* the pure helpers, without the generator *)
let () =
  let v n s = (Ident.Tvar n, s) in
  let tv (n, s) = Term.mk_var n s in
  let s = v "s" seqi and t = v "t" seqi and i = v "i" T_int.SInt in
  let r = v "r" (T_seq.mk_seq_sort T_real.SReal) in
  let st = T_seq.mk_store T_int.SInt (tv s) (tv i) (T_int.zero ()) in
  let eqs = C.seq_store_equalities ~args:[ s; i; t; r ] [ st ] in
  check "one equality: the other sequence of the write's sort"
    (List.length eqs = 1);
  check "the equality is the write about t"
    (List.for_all eqs ~f:(fun q ->
         Set.mem (Formula.tvs_of q) (fst t) && C.is_seq_store_equality q));
  check "a write over a non-argument offers nothing"
    (List.is_empty (C.seq_store_equalities ~args:[ i; t ] [ st ]));
  check "no write, no equality"
    (List.is_empty (C.seq_store_equalities ~args:[ s; i; t ] []));
  check "a ground write offers nothing"
    (List.is_empty
       (C.seq_store_equalities ~args:[ s; i; t ]
          [
            T_seq.mk_store T_int.SInt
              (T_seq.mk_empty T_int.SInt)
              (T_int.zero ()) (T_int.zero ());
          ]));
  (* the cut recognises the offered shape after the normalisation every
     qualifier goes through, and nothing else *)
  List.iter eqs ~f:(fun q ->
      let q' =
        Evaluator.simplify (Normalizer.normalize (Evaluator.simplify q))
      in
      check "a normalised store equality is still recognised"
        (C.is_seq_store_equality q'));
  check "a plain sequence equality is not a store equality"
    (not (C.is_seq_store_equality (Formula.eq (tv s) (tv t))))

(* {1 The read family} *)

let read_problem =
  "(set-logic HORN)\n\
   (declare-fun I ((Seq Int) Int Int) Bool)\n\
   (assert (forall ((s (Seq Int)) (i Int) (j Int) (b Int))\n\
  \  (=> (and (<= 0 j) (<= j i) (I s i b) (> (seq.nth s j) b)) false)))\n\
   (assert (forall ((s (Seq Int)) (i Int) (j Int) (b Int))\n\
  \  (=> (and (<= 0 j) (I s i b) (> (seq.nth s j) (seq.nth s i))) false)))\n\
   (assert (forall ((s (Seq Int)) (i Int) (b Int))\n\
  \  (=> (and (I s i b) (= (seq.nth s i) 7)) false)))\n\
   (check-sat)\n"

(* its array twin, whose liftings the sequence switch must leave alone *)
let array_problem =
  "(set-logic HORN)\n\
   (declare-fun I ((Array Int Int) Int Int) Bool)\n\
   (assert (forall ((a (Array Int Int)) (i Int) (j Int) (b Int))\n\
  \  (=> (and (<= 0 j) (<= j i) (I a i b) (> (select a j) b)) false)))\n\
   (check-sat)\n"

let placeholder_quals = List.filter ~f:C.mentions_placeholder

let () =
  let sorts = [ seqi; T_int.SInt; T_int.SInt ] in
  let pcsp = problem_of read_problem in
  let on = quals_of (cfg ~nth:true ~store:false ()) pcsp "I" sorts in
  let off = quals_of (cfg ~nth:false ~store:false ()) pcsp "I" sorts in
  let lifted_on = placeholder_quals on in
  printf "read family (index lifting): %d with the switch, %d without\n"
    (List.length lifted_on)
    (List.length (placeholder_quals off));
  List.iter lifted_on ~f:(fun q -> printf "  %s\n" (Formula.str_of q));
  check "a sequence read is lifted with the switch"
    (not (List.is_empty lifted_on));
  check "nothing is lifted from a sequence read without the switch"
    (List.is_empty (placeholder_quals off));
  check "the element fact is lifted to the value column"
    (List.exists lifted_on ~f:(fun q ->
         Set.exists (Formula.tvs_of q) ~f:(fun (Ident.Tvar x) ->
             String.is_prefix x ~prefix:C.val_prefix)));
  check "no lifted qualifier keeps a sequence read"
    (not (List.exists lifted_on ~f:C.mentions_seq_read));
  (* the guarded form, for a read at a term the predicate takes *)
  let on_read =
    placeholder_quals
      (quals_of (cfg ~lift_read:true ~nth:true ~store:false ()) pcsp "I" sorts)
  in
  let off_read =
    placeholder_quals
      (quals_of (cfg ~lift_read:true ~nth:false ~store:false ()) pcsp "I" sorts)
  in
  printf "read family (guarded lifting too): %d with the switch, %d without\n"
    (List.length on_read) (List.length off_read);
  check "the guarded lifting adds a qualifier for an in-scope read"
    (List.length on_read > List.length lifted_on);
  check "the guarded lifting keeps no sequence read"
    (not (List.exists on_read ~f:C.mentions_seq_read));
  check "no guarded lifting without the switch" (List.is_empty off_read);
  (* the array route, with and without the sequence switch *)
  let asorts =
    [ T_array.mk_array_sort T_int.SInt T_int.SInt; T_int.SInt; T_int.SInt ]
  in
  let apcsp = problem_of array_problem in
  let a_on =
    placeholder_quals (quals_of (cfg ~nth:true ~store:true ()) apcsp "I" asorts)
  in
  let a_off =
    placeholder_quals
      (quals_of (cfg ~nth:false ~store:false ()) apcsp "I" asorts)
  in
  check "the array liftings are unchanged by the sequence switches"
    (List.length a_on = List.length a_off
    && List.for_all a_on ~f:(fun q ->
        List.exists a_off ~f:(fun q' -> Stdlib.(q = q'))));
  check "the array read is lifted at all" (not (List.is_empty a_off));
  (* a lifted schema instantiates only at a sequence the template gives cells *)
  let cells ~sequences =
    let params = sort_env_list_of_sorts sorts in
    List.map (C.array_paths ~sequences sorts) ~f:(fun path ->
        let base = fst (List.nth_exn params path.C.param) in
        ( Ident.Tvar (C.name_of_path path base),
          [
            ( [ Term.mk_var (Ident.Tvar "cj") T_int.SInt ],
              Term.mk_var (Ident.Tvar "cv") T_int.SInt );
          ] ))
  in
  let inst sequences =
    List.concat_map lifted_on ~f:(C.instantiate ~cells:(cells ~sequences))
  in
  check "a sequence schema instantiates nothing without sequence cells"
    (List.is_empty (inst false));
  check "a sequence schema instantiates at the sequence's cell"
    (List.length (inst true) = List.length lifted_on);
  check "an instantiated schema reads no sequence"
    (not (List.exists (inst true) ~f:C.mentions_seq_read))

(* the pure lifting of one atom *)
let atom_of phi = fst (Formula.let_atom phi)

let () =
  let s = Term.mk_var (Ident.Tvar "s") seqi in
  let j = Ident.Tvar "j" and i = Term.mk_var (Ident.Tvar "i") T_int.SInt in
  let b = Term.mk_var (Ident.Tvar "b") T_int.SInt in
  let jt = Term.mk_var j T_int.SInt in
  let nth_j = T_seq.mk_nth T_int.SInt s jt in
  let nth_i = T_seq.mk_nth T_int.SInt s i in
  let access_path = function Term.Var (x, _, _) -> Some (x, []) | _ -> None in
  let reads =
    List.filter_map [ nth_j; nth_i ] ~f:(C.seq_nth_read ~access_path)
  in
  check "both reads are collected" (List.length reads = 2);
  check "a read of a real sequence is not collected"
    (Option.is_none
       (C.seq_nth_read ~access_path
          (T_seq.mk_nth T_real.SReal
             (Term.mk_var (Ident.Tvar "r") (T_seq.mk_seq_sort T_real.SReal))
             jt)));
  check "a read of an unreachable sequence is not collected"
    (Option.is_none (C.seq_nth_read ~access_path:(fun _ -> None) nth_j));
  let a = Ident.Tvar "s" in
  let lift atm = C.lift_seq_index_atom ~reads ~out_of_scope:[ j ] a atm in
  let l1 = lift (atom_of (Formula.gt nth_j b)) in
  check "s[j] > b becomes #cval@s > b"
    ((not (C.mentions_seq_read_atom l1))
    && Set.for_all (Atom.tvs_of l1) ~f:(fun v ->
        C.is_placeholder v || Ident.tvar_equal v (Ident.Tvar "b")));
  let l2 = lift (atom_of (Formula.gt nth_j nth_i)) in
  check "s[j] > s[i] keeps the in-scope read, which the caller must reject"
    (C.mentions_seq_read_atom l2);
  let l3 = lift (atom_of (Formula.leq (T_int.zero ()) jt)) in
  check "0 <= j becomes 0 <= #cidx@s"
    (Set.for_all (Atom.tvs_of l3) ~f:C.is_placeholder
    && not (Set.is_empty (Atom.tvs_of l3)))

(* {1 Reads of sequences whose elements are not integers}

   A read of a sequence of reals inside arithmetic and a read of a sequence of
   Booleans standing as a formula are ordinary SMT-LIB, and both have to be read
   before anything about lifting can be asked of them.  In the guarded lifting
   they are the one case its drop test exists for: the read of the integer
   sequence in the same atom is collected and replaced by the value column, the
   other read is not collected, so the lifted atom would still read a sequence
   -- one with no range premise -- unless it is dropped. *)
let mixed_problem =
  "(set-logic HORN)\n\
   (declare-fun J ((Seq Int) (Seq Real) Int) Bool)\n\
   (declare-fun K ((Seq Int) (Seq Bool) Int) Bool)\n\
   (assert (forall ((s (Seq Int)) (r (Seq Real)) (i Int))\n\
  \  (=> (and (J s r i) (> (seq.nth s i) (to_int (+ (seq.nth r i) 1.0)))) \
   false)))\n\
   (assert (forall ((s (Seq Int)) (bs (Seq Bool)) (i Int))\n\
  \  (=> (and (K s bs i) (seq.nth bs i) (not (seq.nth bs (+ i 1)))) false)))\n\
   (assert (forall ((s (Seq Int)) (bs (Seq Bool)) (i Int))\n\
  \  (=> (and (K s bs i) (= (seq.nth bs i) (> (seq.nth s i) 0))) false)))\n\
   (check-sat)\n"

let () =
  let seqr = T_seq.mk_seq_sort T_real.SReal in
  let seqb = T_seq.mk_seq_sort T_bool.SBool in
  let pcsp =
    try Some (problem_of mixed_problem)
    with exn ->
      printf "mixed problem: %s\n" (Exn.to_string exn);
      None
  in
  check "a real read in arithmetic and a Boolean read as a formula parse"
    (Option.is_some pcsp);
  Option.iter pcsp ~f:(fun pcsp ->
      List.iter
        [ ("J", [ seqi; seqr; T_int.SInt ]); ("K", [ seqi; seqb; T_int.SInt ]) ]
        ~f:(fun (pv, sorts) ->
          let lifted =
            placeholder_quals
              (quals_of
                 (cfg ~lift_read:true ~nth:true ~store:false ())
                 pcsp pv sorts)
          in
          printf "mixed reads, %s: %d lifted\n" pv (List.length lifted);
          List.iter lifted ~f:(fun q -> printf "  %s\n" (Formula.str_of q));
          check
            (pv ^ ": no lifted qualifier keeps a read of a non-integer sequence")
            (not (List.exists lifted ~f:C.mentions_seq_read))))

(* The higher-order bridge: a Boolean sequence read standing as an atom, which
   is what substituting it for a Boolean argument of a candidate produces, is a
   Bool-valued application like an array read and converts to one. *)
let () =
  let module L = Logic in
  let bs = Ident.Tvar "bs" and i = Ident.Tvar "i" in
  let uni_senv =
    Map.Poly.of_alist_exn
      [ (bs, L.SeqTerm.SSeq L.BoolTerm.SBool); (i, L.IntTerm.SInt) ]
  in
  let nth =
    L.Term.mk_apps
      (L.SeqTerm.mk_nth L.BoolTerm.SBool)
      [ L.Term.mk_var bs; L.Term.mk_var i ]
  in
  let conv f =
    try Some (f ())
    with exn ->
      printf "bridge: %s\n" (Exn.to_string exn);
      None
  in
  let atom =
    conv (fun () -> L.ExtTerm.to_old_fml Map.Poly.empty uni_senv nth)
  in
  check "a Boolean sequence read converts as an atom" (Option.is_some atom);
  let neg =
    conv (fun () ->
        L.ExtTerm.to_old_fml Map.Poly.empty uni_senv (L.BoolTerm.neg_of nth))
  in
  check "and under a negation" (Option.is_some neg);
  Option.iter atom ~f:(fun phi ->
      check "the converted atom reads the sequence"
        (Set.exists (Formula.funsyms_of phi) ~f:(function
          | T_seq.SqNth _ -> true
          | _ -> false));
      (* and back: the atom the bridge built survives the other direction *)
      check "the atom converts back and forth"
        (Option.is_some
           (conv (fun () ->
                L.ExtTerm.to_old_fml Map.Poly.empty uni_senv
                  (L.ExtTerm.of_old_formula phi)))))

(* The normaliser: an element of a sequence of reals is an atom of the real
   normal form, as an element of a sequence of integers is of the integer one;
   and a Boolean read compared with [true] is not turned back into itself. *)
let () =
  let r = Term.mk_var (Ident.Tvar "r") (T_seq.mk_seq_sort T_real.SReal) in
  let i = Term.mk_var (Ident.Tvar "i") T_int.SInt in
  let nth = T_seq.mk_nth T_real.SReal r i in
  let t = T_real.mk_radd nth (T_real.mk_real Q.one) in
  let n =
    try Some (Normalizer.normalize_term t)
    with exn ->
      printf "normaliser: %s\n" (Exn.to_string exn);
      None
  in
  check "a real sequence read normalises" (Option.is_some n);
  Option.iter n ~f:(fun n ->
      check "the normal form keeps the read"
        (Set.exists (Term.funsyms_of n) ~f:(function
          | T_seq.SqNth _ -> true
          | _ -> false)))

(* A Boolean read compared with [true]: the simplifier used to rewrite
   [t = true] into the formula of [t], which is [t = true] again, and loop
   without end; a regression shows as this test not finishing. *)
let () =
  let bs = Term.mk_var (Ident.Tvar "bs") (T_seq.mk_seq_sort T_bool.SBool) in
  let i = Term.mk_var (Ident.Tvar "i") T_int.SInt in
  let phi = Formula.of_bool_term (T_seq.mk_nth T_bool.SBool bs i) in
  let phi' = Evaluator.simplify phi in
  check "a Boolean sequence read simplifies to itself"
    (Set.exists (Formula.funsyms_of phi') ~f:(function
      | T_seq.SqNth _ -> true
      | _ -> false))

let () =
  printf "%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
