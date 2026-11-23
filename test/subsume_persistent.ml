(* Does the persistent subsumption ([Persistent] of [elim_subsume]) keep and
 * drop exactly the clauses the per-call interned one does, call after call, with
 * its tables kept between calls?
 *
 * [PvarEliminator.ClauseSubsume.reduce_persistent] must return the set
 * [reduce_interned] returns (checked physically, element by element in
 * order) on every call of a sequence that imitates an elimination: each step
 * removes the clauses of one unknown from the last result and adds new
 * clauses built from the disjuncts and atoms of the clauses present
 * (physically shared, the shape of a resolvent) and from fresh, structurally
 * equal copies (physically distinct), so the tables meet literals they hold,
 * literals equal to ones they hold, and literals they pruned.  Between calls
 * the tables must hold only the literals of the last result and the scratch
 * arrays must be clean.  Sequences are cut by [reset_interner] at random, and
 * one long sequence must run the ids past the point where the tables are
 * dropped whole.  Subsumption must fire on most calls, so the agreement is
 * not vacuous, and a mutant that keeps physical ids across calls while
 * forgetting the structural table (so equal literals can get two ids) must be
 * told apart on some call.  No solver runs.
 *
 *   dune build test/subsume_persistent.exe && ./_build/default/test/subsume_persistent.exe *)

open Core
open Ast
open Ast.LogicOld
module CS = Preprocessing.PvarEliminator.ClauseSubsume

let int_s = T_int.SInt
let v n = Term.mk_var (Ident.Tvar n) int_s
let num i = T_int.mk_int (Z.of_int i)
let vars = [| "x"; "y"; "z" |]
let preds = [| "P"; "Q"; "R" |]
let pick a = a.(Random.int (Array.length a))

let atom () =
  Atom.mk_pvar_app (Ident.Pvar (pick preds)) [ int_s ] [ v (pick vars) ]

(* pure disjunct [i], built afresh at every call; every fourth is large *)
let disjunct i =
  let base = Formula.geq (v vars.(i mod 3)) (num i) in
  if i mod 4 = 0 then
    Formula.mk_neg
      (Formula.and_of
         (List.init 30 ~f:(fun j ->
              Formula.leq
                (T_int.mk_add (v vars.(j mod 3)) (num j))
                (num (i + j)))))
  else base

let senv =
  Map.Poly.of_alist_exn
    (List.map (Array.to_list vars) ~f:(fun n ->
         (Ident.Tvar n, Logic.ExtTerm.of_old_sort int_s)))

let fresh_clause ~npool () =
  let ps = Set.Poly.of_list (List.init (Random.int 2) ~f:(fun _ -> atom ())) in
  let ns = Set.Poly.of_list (List.init (Random.int 3) ~f:(fun _ -> atom ())) in
  let ds = List.init (Random.int 4) ~f:(fun _ -> disjunct (Random.int npool)) in
  (senv, ps, ns, Formula.or_of ds)

(* a clause made of parts of the clauses present (the same values) and,
   now and then, a fresh part *)
let shared_clause ~npool (present : ClauseOld.t array) () =
  if Array.is_empty present then fresh_clause ~npool ()
  else
    let parts f =
      List.concat
        (List.init (1 + Random.int 2) ~f:(fun _ -> f (pick present)))
    in
    let ps =
      parts (fun (_, ps, _, _) -> List.take (Set.to_list ps) (Random.int 2))
    in
    let ns =
      parts (fun (_, _, ns, _) -> List.take (Set.to_list ns) (Random.int 3))
    in
    let ds =
      parts (fun (_, _, _, phi) ->
          List.take (Formula.disjuncts_list_of phi) (Random.int 4))
    in
    let ds =
      if Random.int 3 = 0 then disjunct (Random.int npool) :: ds else ds
    in
    let ps = if Random.int 4 = 0 then atom () :: ps else ps in
    (senv, Set.Poly.of_list ps, Set.Poly.of_list ns, Formula.or_of ds)

let mentions p ((_, ps, ns, _) : ClauseOld.t) =
  Set.exists (Set.union ps ns) ~f:(fun a ->
      Set.mem (Atom.pvs_of a) (Ident.Pvar p))

let same a b =
  Set.equal a b
  && List.for_all2_exn (Set.to_list a) (Set.to_list b) ~f:phys_equal

(* the literals of a clause set, as [CS.lits_of] reads them *)
let lits_of_set cls =
  Set.fold cls ~init:Set.Poly.empty ~f:(fun acc cl ->
      Set.union acc (CS.lits_of cl))

(* the tables between calls: only literals of [result], and clean scratch *)
let tables_ok result =
  let cell = Stdlib.Domain.DLS.get CS.interner_key in
  match !cell with
  | None -> true
  | Some st ->
      let lits = lits_of_set result in
      Hashtbl.for_alli st.CS.structural ~f:(fun ~key ~data ->
          Set.mem lits key && data < st.CS.next_id)
      && Array.for_all st.CS.freq ~f:(fun n -> n = 0)
      && Array.for_all st.CS.index ~f:(fun b -> phys_equal b CS.no_bucket)
      && Array.for_all st.CS.keep ~f:not
      && Hashtbl.length st.CS.structural <= Set.length lits

(* the mutant: physical ids of pure disjuncts kept across calls, the
   structural table started afresh each call, so a fresh copy of a disjunct
   known physically gets a second id *)
let mutant_next = ref 0
let mutant_pure : int ClauseOld.PhysFormula.t = ClauseOld.PhysFormula.create 256

let mutant_reduce (cls : ClauseOld.t Set.Poly.t) =
  let tbl = Hashtbl.create (module CS.LitKey) in
  let fresh l =
    match Hashtbl.find tbl l with
    | Some i -> i
    | None ->
        let i = !mutant_next in
        incr mutant_next;
        Hashtbl.add_exn tbl ~key:l ~data:i;
        i
  in
  let intern = function
    | CS.Pure d as l -> (
        match ClauseOld.PhysFormula.find_opt mutant_pure d with
        | Some i -> i
        | None ->
            let i = fresh l in
            ClauseOld.PhysFormula.add mutant_pure d i;
            i)
    | l -> fresh l
  in
  let sized =
    List.stable_sort ~compare:(fun (_, a) (_, b) ->
        Int.compare (Array.length a) (Array.length b))
    @@ List.map (Set.to_list cls) ~f:(fun cl -> (cl, CS.lit_ids intern cl))
  in
  let kept = ref [] in
  Set.Poly.of_list
  @@ List.filter_map sized ~f:(fun (cl, l) ->
      if List.exists !kept ~f:(fun a -> CS.sorted_subset a l) then None
      else (
        kept := l :: !kept;
        Some cl))

let () =
  Random.init 20261005;
  let calls = ref 0
  and agree = ref 0
  and fired = ref 0
  and clean = ref 0
  and mutant_caught = ref false
  and max_ids = ref 0
  and dropped_whole = ref 0 in
  let step cls =
    incr calls;
    let a = CS.reduce_interned cls and b = CS.reduce_persistent cls in
    (match !(Stdlib.Domain.DLS.get CS.interner_key) with
    | Some st -> max_ids := Int.max !max_ids st.CS.next_id
    | None -> incr dropped_whole);
    if same a b then incr agree
    else
      printf "disagree on a set of %d clauses: interned %d, persistent %d\n"
        (Set.length cls) (Set.length a) (Set.length b);
    if tables_ok b then incr clean
    else printf "tables not clean after a call on %d clauses\n" (Set.length cls);
    if Set.length a < Set.length cls then incr fired;
    if not (Set.equal a (mutant_reduce cls)) then mutant_caught := true;
    a
  in
  let sequence ~len ~start ~add ~npool =
    let cls =
      ref
        (Set.Poly.of_list
           (List.init start ~f:(fun _ -> fresh_clause ~npool ())))
    in
    for _ = 1 to len do
      cls := step !cls;
      if Random.int 10 = 0 then CS.reset_interner ();
      let p = pick preds in
      let rest = Set.filter !cls ~f:(fun c -> not (mentions p c)) in
      let present = Array.of_list (Set.to_list !cls) in
      cls :=
        Set.union rest
          (Set.Poly.of_list
             (List.init add ~f:(fun _ ->
                  if Random.int 4 = 0 then fresh_clause ~npool ()
                  else shared_clause ~npool present ())))
    done
  in
  for _ = 1 to 200 do
    CS.reset_interner ();
    sequence ~len:(5 + Random.int 20) ~start:(5 + Random.int 30)
      ~add:(2 + Random.int 15) ~npool:12
  done;
  for _ = 1 to 20 do
    CS.reset_interner ();
    sequence ~len:(10 + Random.int 10) ~start:(100 + Random.int 200)
      ~add:(20 + Random.int 60) ~npool:40
  done;
  (* one long run of fresh literals, past the size at which the tables are
     dropped whole *)
  CS.reset_interner ();
  let big = ref 0 in
  let distinct () =
    let ds =
      List.init (1 + Random.int 3) ~f:(fun _ ->
          Formula.geq (v (pick vars)) (num (Random.int 1_000_000_000)))
    in
    (senv, Set.Poly.empty, Set.Poly.empty, Formula.or_of ds)
  in
  while !big < 400 do
    incr big;
    ignore (step (Set.Poly.of_list (List.init 120 ~f:(fun _ -> distinct ()))))
  done;
  (* the empty clause subsumes everything after it *)
  let empty = (senv, Set.Poly.empty, Set.Poly.empty, Formula.mk_false ()) in
  ignore
    (step
       (Set.Poly.of_list
          (empty :: List.init 20 ~f:(fun _ -> fresh_clause ~npool:12 ()))));
  printf "agree: %d of %d calls\n" !agree !calls;
  printf "tables clean and pruned after: %d of %d calls\n" !clean !calls;
  printf "subsumption fired: %d of %d calls\n" !fired !calls;
  printf "largest id count: %d; tables dropped whole: %d times\n" !max_ids
    !dropped_whole;
  printf "split-id mutant caught: %b\n" !mutant_caught;
  let ok =
    !agree = !calls && !clean = !calls
    && !fired * 2 > !calls
    && !mutant_caught && !dropped_whole > 0
  in
  printf "subsume_persistent: %s\n" (if ok then "ok" else "FAILED");
  if not ok then exit 1
