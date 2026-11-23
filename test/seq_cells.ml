(* SEQUENCES as a cell source: which sequences a predicate gets cells for, how
   a sequence value a solver model writes is read into cells, and the range
   premise every sequence cell carries.

   A sequence is an array together with a length, and a read outside the length
   is a value the theory leaves open -- fixed within a model, different across
   models.  So a sequence cell [(j, seq.nth s j)] means something only for
   [0 <= j < seq.len s], and the contract pinned here is that nothing offered or
   read back leaves that range: the example side offers only positions below
   the length (at most a fixed number of them), a parametric cell's index is
   confined to it, and the read-back of a candidate puts it in front of the
   cell's universal.  The one cell outside the range is the SENTINEL, at
   index -1, whose value is a stored constant rather than a read; it is there
   only when asked for, and it is what keeps a candidate from being true on
   every empty sequence.  With the switch off a sequence is not a path at all,
   which is what every consumer saw before.  No benchmark states any of this,
   an input recording a problem and not the cells a run builds from a model.
     dune build test/seq_cells.exe && ./_build/default/test/seq_cells.exe *)
open Core
open Ast
open Ast.LogicOld
module C = PCSatCommon.CellQual
module A = PCSatCommon.CellArray

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    print_endline ("VIOLATION " ^ name))

let int = T_int.SInt
let real = T_real.SReal
let i n = T_int.mk_int (Z.of_int n)
let seq se = T_seq.mk_seq_sort se
let arr k v = T_array.mk_array_sort k v
let empty = T_seq.mk_empty int
let unit_ t = T_seq.mk_unit int t
let cat a b = T_seq.mk_concat int a b
let of_old = Logic.ExtTerm.of_old_term
let none = Map.Poly.empty

let datatype name conses =
  let dt = Datatype.mk_dt name [] in
  let conses =
    List.map conses ~f:(fun (cname, fields) ->
        Datatype.mk_cons
          ~sels:(List.map fields ~f:(fun (f, s) -> Datatype.mk_sel f s))
          cname)
  in
  Datatype.update_conses (Datatype.make name [ dt ] Datatype.FDt) conses

let sdt name conses = T_dt.SDT (datatype name conses)

let seq_path =
  match C.array_paths ~sequences:true [ seq int ] with
  | [ p ] -> p
  | _ -> failwith "setup: a Seq Int parameter must be one path"

let ints ts =
  List.filter_map ts ~f:(function
    | Logic.Con (Logic.IntTerm.Int z, _) -> Some (Z.to_int z)
    | _ -> None)

(* the indices a sequence value offers, and the value at each *)
let offered t =
  let a = A.eval_path ~params:none seq_path t in
  let cands =
    A.level_candidates ~path:seq_path ~extra:[] ~from_array:true ~witnesses:[] a
  in
  (a, A.cell_tuples ~path:seq_path a cands)

let int_of_old t = Z.to_int (T_int.let_int t)

(* the values as integers; a value that is not a literal (a read past the end
   left as [seq.nth]) makes the list empty, so a check on it fails rather than
   raises *)
let values cells =
  try
    List.map cells ~f:(fun (_, v) ->
        int_of_old (Logic.ExtTerm.to_old_trm none none v))
  with _ -> []

let indices cells = List.concat_map cells ~f:(fun (is, _) -> ints is)

(* every offered index lies inside the sequence *)
let in_range (a : A.cell_array) cells =
  let len = Option.value_exn a.A.seq_len in
  List.for_all (indices cells) ~f:(fun j -> 0 <= j && j < len)

(* --- 1. paths: off, a sequence is not a path; on, it is one with one Int level --- *)
let () =
  check "switch off: a sequence is no path"
    (List.is_empty (C.array_paths [ seq int ]));
  match C.array_paths ~sequences:true [ int; seq int ] with
  | [ p ] ->
      check "seq: container is Sequence" (C.is_sequence p);
      check "seq: starts at parameter 1" (p.C.param = 1);
      check "seq: one Int index level" (Stdlib.(p.C.index_sorts = [ int ]));
      check "seq: elem sort" (Stdlib.(p.C.elem_sort = int));
      check "seq: width is index plus value" (C.cell_width p = 2);
      check "seq: its sort is the sequence sort"
        (String.equal (Term.str_of_sort (C.curried_sort p)) (Term.str_of_sort (seq int)))
  | ps -> check "seq: exactly one path" (List.length ps = 1)

(* --- 2. a sequence inside a single-constructor tuple is reached; not through
       a multi-constructor datatype --- *)
let () =
  let boxed = sdt "SBox" [ ("mk", [ ("items", seq int); ("n", int) ]) ] in
  (match C.array_paths ~sequences:true [ boxed ] with
  | [ p ] ->
      check "boxed seq: a sequence path" (C.is_sequence p);
      check "boxed seq: through the tuple's selector"
        (match p.C.selectors with [ (_, "items") ] -> true | _ -> false)
  | ps -> check "boxed seq: exactly one path" (List.length ps = 1));
  let opt = sdt "SOpt" [ ("some", [ ("get", seq int) ]); ("none", []) ] in
  check "seq under a multi-constructor datatype: not followed"
    (List.is_empty (C.array_paths ~sequences:true [ opt ]))

(* --- 3. what a sequence may hold, and the order beside an array --- *)
let () =
  check "Seq Real: a path" (List.length (C.array_paths ~sequences:true [ seq real ]) = 1);
  check "Seq of arrays: no path"
    (List.is_empty (C.array_paths ~sequences:true [ seq (arr int int) ]));
  check "Seq of sequences: no path"
    (List.is_empty (C.array_paths ~sequences:true [ seq (seq int) ]));
  match C.array_paths ~sequences:true [ arr int int; seq int ] with
  | [ a; s ] ->
      check "array then sequence, in parameter order"
        ((not (C.is_sequence a)) && C.is_sequence s);
      check "total width of an array and a sequence"
        (C.total_cell_width [ a; s ] = 4)
  | ps -> check "array and sequence: two paths" (List.length ps = 2)

(* --- 4. the empty sequence: length 0, no cell, vacuous --- *)
let () =
  let a, cells = offered empty in
  check "empty: length 0" (Stdlib.(a.A.seq_len = Some 0));
  check "empty: no cell" (List.is_empty cells);
  check "empty: vacuous" (A.vacuous_sequence a)

(* --- 5. seq.unit: one cell, at 0 --- *)
let () =
  let a, cells = offered (unit_ (i 7)) in
  check "unit: length 1" (Stdlib.(a.A.seq_len = Some 1));
  check "unit: the cell (0, 7)"
    (Stdlib.(indices cells = [ 0 ]) && Stdlib.(values cells = [ 7 ]));
  check "unit: not vacuous" (not (A.vacuous_sequence a))

(* --- 6. nested concatenations read in order --- *)
let () =
  let t = cat (cat (unit_ (i 1)) (unit_ (i 2))) (cat (unit_ (i 3)) empty) in
  let a, cells = offered t in
  check "nested ++: length 3" (Stdlib.(a.A.seq_len = Some 3));
  check "nested ++: positions 0 1 2" (Stdlib.(indices cells = [ 0; 1; 2 ]));
  check "nested ++: values in order" (Stdlib.(values cells = [ 1; 2; 3 ]));
  check "nested ++: every index in range" (in_range a cells)

(* --- 7. the cap: a long sequence offers only its first positions --- *)
let () =
  let t =
    List.fold (List.init 12 ~f:Fn.id) ~init:empty ~f:(fun acc n -> cat acc (unit_ (i (10 + n))))
  in
  let a, cells = offered t in
  check "long: length is the whole length" (Stdlib.(a.A.seq_len = Some 12));
  check "long: capped at seq_cell_cap"
    (Stdlib.( = ) (indices cells) (List.init A.seq_cell_cap ~f:Fn.id));
  check "long: values of the leading positions"
    (Stdlib.( = ) (values cells) (List.init A.seq_cell_cap ~f:(fun n -> 10 + n)));
  check "long: every index in range" (in_range a cells)

(* --- 8. a store at a literal index replaces inside and changes nothing outside --- *)
let () =
  let base = cat (unit_ (i 1)) (unit_ (i 2)) in
  let _, cells = offered (T_seq.mk_store int base (i 1) (i 9)) in
  check "store inside: replaced" (Stdlib.(values cells = [ 1; 9 ]));
  let a, cells = offered (T_seq.mk_store int base (i 5) (i 9)) in
  check "store outside: unchanged" (Stdlib.(values cells = [ 1; 2 ]));
  check "store outside: length kept" (Stdlib.(a.A.seq_len = Some 2))

(* --- 9. a sequence whose elements the term does not state is refused --- *)
let () =
  let v = Term.mk_var (Ident.Tvar "s_free") (seq int) in
  check "variable sequence: refused rather than read"
    (match A.eval_path ~params:none seq_path v with
    | _ -> false
    | exception PCSP.Problem.NoTemplate _ -> true)

(* --- 10. the range premise: the read-back and the parametric cells carry it --- *)
let mentions_len_and_zero (phi : Formula.t) =
  let s = Formula.str_of phi in
  String.is_substring s ~substring:"seq.len"
  && String.is_substring s ~substring:"0"

let () =
  let s = Term.mk_var (Ident.Tvar "s") (seq int) in
  let j = Term.mk_var (Ident.Tvar "j") int in
  (match C.seq_cell_guard seq_path s j with
  | Some g ->
      check "first-order guard: 0 <= j /\\ j < seq.len s" (mentions_len_and_zero g);
      (* the guard is what it says: true at 0 of a one-element sequence and
         false at 1 *)
      let at k sq =
        Formula.is_true
          (Evaluator.simplify
             (Formula.subst
                (Map.Poly.of_alist_exn [ (Ident.Tvar "j", i k); (Ident.Tvar "s", sq) ])
                g))
      in
      check "first-order guard: holds inside" (at 0 (unit_ (i 4)));
      check "first-order guard: fails at the length" (not (at 1 (unit_ (i 4))));
      check "first-order guard: fails below 0" (not (at (-1) (unit_ (i 4))))
  | None -> check "first-order guard: present for a sequence" false);
  (match C.array_paths [ arr int int ] with
  | [ ap ] ->
      check "array: no guard" (Option.is_none (C.seq_cell_guard ap s j));
      check "array: no read-back guard"
        (Option.is_none (A.cell_read_guard ~path:ap (of_old s) [ of_old j ]))
  | _ -> check "array path" false);
  (match A.cell_read_guard ~path:seq_path (of_old s) [ of_old j ] with
  | Some g ->
      check "read-back guard: 0 <= j /\\ j < seq.len s"
        (mentions_len_and_zero
           (Logic.ExtTerm.to_old_fml none
              (Map.Poly.of_alist_exn
                 [ (Ident.Tvar "s", Logic.ExtTerm.of_old_sort (seq int));
                   (Ident.Tvar "j", Logic.IntTerm.SInt) ])
              g))
  | None -> check "read-back guard: present for a sequence" false);
  check "read: a sequence cell is read by seq.nth"
    (String.is_substring
       (Logic.ExtTerm.str_of (A.cell_read ~path:seq_path (of_old s) [ of_old j ]))
       ~substring:"seq.nth");
  (* a parametric head cell: its fresh index is confined to [0, length) *)
  let a = A.eval_path ~params:none seq_path (cat (unit_ (i 1)) (unit_ (i 2))) in
  let ps, _, _, conds = A.parametric_cells ~full:true ~path:seq_path a ~qpa:1 in
  match ps with
  | [ (jv, _) ] ->
      let jt = Term.mk_var jv int in
      let holds k =
        Formula.is_true
          (Evaluator.simplify
             (Formula.subst (Map.Poly.singleton jv (i k)) (Formula.and_of conds)))
      in
      ignore jt;
      check "parametric: index 0 and 1 admitted" (holds 0 && holds 1);
      check "parametric: the length is excluded" (not (holds 2));
      check "parametric: below 0 is excluded" (not (holds (-1)))
  | _ -> check "parametric: one fresh index" false

(* --- 11. the sentinel cell: one extra cell at index -1 holding the element
       sort's constant, so that a candidate says something on the empty
       sequence too.  Its value is stored, never read: nothing offered or read
       back reads the sequence outside its length --- *)
let offered_s t =
  let a = A.eval_path ~sentinel:true ~params:none seq_path t in
  let cands =
    A.level_candidates ~path:seq_path ~extra:[] ~from_array:true ~witnesses:[] a
  in
  (a, A.cell_tuples ~path:seq_path a cands)

(* every offered index is the sentinel or inside the sequence *)
let in_range_or_sentinel (a : A.cell_array) cells =
  let len = Option.value_exn a.A.seq_len in
  List.for_all (indices cells) ~f:(fun j ->
      j = A.seq_sentinel_index || (0 <= j && j < len))

let () =
  (* off: the sentinel is not there, and the empty sequence stays vacuous *)
  let a, cells = offered empty in
  check "sentinel off: no sentinel" (not (A.has_seq_sentinel a));
  check "sentinel off: empty offers nothing" (List.is_empty cells);
  (* on, empty: exactly the sentinel, and not vacuous *)
  let a, cells = offered_s empty in
  check "sentinel on, empty: the sentinel is there" (A.has_seq_sentinel a);
  check "sentinel on, empty: not vacuous" (not (A.vacuous_sequence a));
  check "sentinel on, empty: one cell, at -1, holding 0"
    (Stdlib.(indices cells = [ -1 ]) && Stdlib.(values cells = [ 0 ]));
  check "sentinel on, empty: length still 0" (Stdlib.(a.A.seq_len = Some 0));
  (* on, unit: the sentinel and the position *)
  let _, cells = offered_s (unit_ (i 7)) in
  check "sentinel on, unit: cells (-1, 0) and (0, 7)"
    (Stdlib.(indices cells = [ -1; 0 ]) && Stdlib.(values cells = [ 0; 7 ]));
  (* on, long: the sentinel, then the capped positions, and nothing else *)
  let t =
    List.fold (List.init 12 ~f:Fn.id) ~init:empty ~f:(fun acc n -> cat acc (unit_ (i (10 + n))))
  in
  let a, cells = offered_s t in
  check "sentinel on, long: -1 then the capped prefix"
    (Stdlib.( = ) (indices cells) (-1 :: List.init A.seq_cell_cap ~f:Fn.id));
  check "sentinel on, long: every index the sentinel or in range"
    (in_range_or_sentinel a cells);
  (* an array is untouched by the setting *)
  match C.array_paths [ arr int int ] with
  | [ ap ] ->
      let st = T_array.mk_store int int (T_array.mk_const_array int int (i 0)) (i 3) (i 5) in
      let a = A.eval_path ~sentinel:true ~params:none ap st in
      check "sentinel on, array: no sentinel" (not (A.has_seq_sentinel a))
  | _ -> check "array path" false

(* the read-back: guard and read with the sentinel, evaluated at points *)
let () =
  let s = Term.mk_var (Ident.Tvar "s") (seq int) in
  let j = Term.mk_var (Ident.Tvar "j") int in
  let senv =
    Map.Poly.of_alist_exn
      [ (Ident.Tvar "s", Logic.ExtTerm.of_old_sort (seq int)); (Ident.Tvar "j", Logic.IntTerm.SInt) ]
  in
  let at k sq phi =
    Evaluator.simplify
      (Formula.subst (Map.Poly.of_alist_exn [ (Ident.Tvar "j", i k); (Ident.Tvar "s", sq) ]) phi)
  in
  (match A.cell_read_guard ~sentinel:true ~path:seq_path (of_old s) [ of_old j ] with
  | Some g ->
      let g = Logic.ExtTerm.to_old_fml none senv g in
      check "sentinel guard: holds at -1 on the empty sequence"
        (Formula.is_true (at (-1) empty g));
      check "sentinel guard: holds at 0 on a unit" (Formula.is_true (at 0 (unit_ (i 4)) g));
      check "sentinel guard: fails at the length" (Formula.is_false (at 1 (unit_ (i 4)) g));
      check "sentinel guard: fails at -2" (Formula.is_false (at (-2) (unit_ (i 4)) g))
  | None -> check "sentinel guard: present" false);
  (* the read: the stored constant at -1, the element in range *)
  let r = A.cell_read ~sentinel:true ~path:seq_path (of_old s) [ of_old j ] in
  let r = Logic.ExtTerm.to_old_trm none senv r in
  let value k sq =
    Evaluator.simplify_term
      (Term.subst (Map.Poly.of_alist_exn [ (Ident.Tvar "j", i k); (Ident.Tvar "s", sq) ]) r)
  in
  check "sentinel read: 0 at -1, reading nothing"
    (match T_int.let_int (value (-1) empty) with
    | z -> Z.equal z Z.zero
    | exception _ -> false);
  check "sentinel read: the element at 0"
    (match T_int.let_int (value 0 (unit_ (i 4))) with
    | z -> Z.equal z (Z.of_int 4)
    | exception _ -> false);
  (* off, the read is the plain read, as before *)
  check "sentinel off: the read is seq.nth alone"
    (not
       (String.is_substring
          (Logic.ExtTerm.str_of (A.cell_read ~path:seq_path (of_old s) [ of_old j ]))
          ~substring:"ite"))

(* a parametric head cell with the sentinel: its index starts at -1, where the
   value is the stored constant *)
let () =
  let a = A.eval_path ~sentinel:true ~params:none seq_path (cat (unit_ (i 1)) (unit_ (i 2))) in
  let ps, _, args, conds = A.parametric_cells ~full:true ~path:seq_path a ~qpa:1 in
  match (ps, List.last args) with
  | [ (jv, _) ], Some v ->
      let holds k =
        Formula.is_true
          (Evaluator.simplify
             (Formula.subst (Map.Poly.singleton jv (i k)) (Formula.and_of conds)))
      in
      check "sentinel parametric: -1, 0 and 1 admitted" (holds (-1) && holds 0 && holds 1);
      check "sentinel parametric: the length excluded" (not (holds 2));
      check "sentinel parametric: -2 excluded" (not (holds (-2)));
      let v_at k = Evaluator.simplify_term (Term.subst (Map.Poly.singleton jv (i k)) v) in
      check "sentinel parametric: the value at -1 is 0"
        (match T_int.let_int (v_at (-1)) with z -> Z.equal z Z.zero | exception _ -> false);
      check "sentinel parametric: the value at 1 is the element"
        (match T_int.let_int (v_at 1) with z -> Z.equal z (Z.of_int 2) | exception _ -> false)
  | _ -> check "sentinel parametric: one fresh index and a value" false

(* --- 12. which qualifiers speak of a sequence only through its length --- *)
let () =
  let s = Term.mk_var (Ident.Tvar "s") (seq int) in
  let x = Term.mk_var (Ident.Tvar "x") int in
  let y = Term.mk_var (Ident.Tvar "y") int in
  let a = Term.mk_var (Ident.Tvar "a") (arr int int) in
  let len = T_seq.mk_len int s in
  check "length only: x < seq.len s" (C.speaks_of_sequence_length_only (Formula.lt x len));
  check "length only: not a read, x < seq.nth s 0"
    (not (C.speaks_of_sequence_length_only (Formula.lt x (T_seq.mk_nth int s (i 0)))));
  check "length only: not without a sequence, x <= y"
    (not (C.speaks_of_sequence_length_only (Formula.leq x y)));
  check "length only: not with a read beside the length"
    (not
       (C.speaks_of_sequence_length_only
          (Formula.and_of [ Formula.lt x len; Formula.gt (T_seq.mk_nth int s x) (i 0) ])));
  check "length only: not with an array beside the length"
    (not
       (C.speaks_of_sequence_length_only (Formula.lt (T_array.mk_select int int a (i 0)) len)))

(* --- 13. a parametric sequence grounded at a sequence that carries cells ---

   Grounding chooses which instance of a parametric example the learner sees,
   and any instance is a consequence, so what is pinned is not soundness but
   usefulness and the range: the literal is never empty, its elements differ,
   it changes with the instance, every position it has is a cell and no cell
   is at or past its length, a parameter a condition mentions is left alone,
   and with the switch off nothing changes. *)
let elems_of t = Option.value ~default:[] (A.seq_elements_old t)
let ints_of_old ts = List.filter_map ts ~f:(fun t -> try Some (int_of_old t) with _ -> None)
let distinct l = List.length (List.dedup_and_sort ~compare:Int.compare l) = List.length l
let sv name = Ident.Tvar name

let () =
  let g ?indices ?(width = 3) ?(inst = 0) name =
    A.varying_sequence ~width ?indices ~inst (sv name) int
  in
  (match g "$1" with
  | Some t ->
      let es = ints_of_old (elems_of t) in
      check "varying seq: three positions at width 3" (List.length es = 3);
      check "varying seq: elements differ" (distinct es);
      let a, cells = offered t in
      check "varying seq: every position is a cell"
        (List.length cells = 3 && Stdlib.( = ) a.A.seq_len (Some 3));
      check "varying seq: no cell at or past the length, none below 0"
        (List.for_all cells ~f:(fun (idxs, _) ->
             match ints idxs with [ k ] -> 0 <= k && k < 3 | _ -> false))
  | None -> check "varying seq: an Int sequence is grounded" false);
  (match g ~width:0 "$1" with
  | Some t -> check "varying seq: width 0 still gives a non-empty sequence" (List.length (elems_of t) >= 1)
  | None -> check "varying seq: width 0 still grounds" false);
  (match (g "$1", g ~inst:1 "$1") with
  | Some t0, Some t1 ->
      check "varying seq: two instances differ"
        (not (String.equal (Term.str_of t0) (Term.str_of t1)));
      check "varying seq: the odd instance is one position longer"
        (List.length (elems_of t1) = List.length (elems_of t0) + 1)
  | _ -> check "varying seq: both instances grounded" false);
  (match (g "$1", g "$2") with
  | Some t1, Some t2 ->
      check "varying seq: two parameters differ"
        (not (String.equal (Term.str_of t1) (Term.str_of t2)))
  | _ -> check "varying seq: both parameters grounded" false);
  (match g "$1" ~indices:(List.map ~f:Z.of_int [ 5; -2 ]) with
  | Some t -> check "varying seq: long enough to hold the argument index 5" (List.length (elems_of t) = 6)
  | None -> check "varying seq: grounded with indices" false);
  (match g "$1" ~indices:[ Z.of_int 20 ] ~inst:1 with
  | Some t ->
      let n = List.length (elems_of t) in
      let _, cells = offered t in
      check "varying seq: never longer than the cells offered" (n <= A.seq_cell_cap);
      check "varying seq: capped sequence, every position a cell" (List.length cells = n)
  | None -> check "varying seq: grounded with a large index" false);
  (match A.varying_sequence ~width:3 ~inst:0 (sv "$1") T_bool.SBool with
  | Some t ->
      let es = List.map (elems_of t) ~f:Term.str_of in
      check "varying seq: a Bool sequence is non-empty and holds both values"
        (List.length es = 3 && List.length (List.dedup_and_sort ~compare:String.compare es) = 2)
  | None -> check "varying seq: a Bool sequence is grounded" false);
  check "varying seq: a Real sequence is left to the dummy"
    (Option.is_none (A.varying_sequence ~width:3 ~inst:0 (sv "$1") real))

(* the clause-level grounding: switch, condition variables, uniformity *)
let () =
  let p = Ident.Pvar "P" in
  let s1 = sv "$1" and s2 = sv "$2" in
  let senv = Map.Poly.of_alist_exn [ (s1, seq int); (s2, seq int) ] in
  let v x = Term.mk_var x (seq int) in
  (* [$2] occurs in the condition, [$1] does not; [$1] occurs in both atoms *)
  let cond = Formula.lt (i 0) (T_seq.mk_len int (v s2)) in
  let head = ExAtom.mk_ppapp (senv, cond) p [ seq int; seq int ] [ v s1; v s2 ] in
  let body =
    ExAtom.mk_ppapp (Map.Poly.singleton s1 (seq int), Formula.mk_true ()) p
      [ seq int; seq int ] [ v s1; v s1 ]
  in
  let clause =
    { ExClause.positive = Set.Poly.singleton head; negative = Set.Poly.singleton body }
  in
  let ground ~sequences =
    A.ground_varying ~arrays:false ~sequences ~width:3 ~at_args:false ~inst:0 clause
  in
  let off = ground ~sequences:false in
  check "clause grounding: switch off leaves the clause as it is" (phys_equal off clause);
  let on = ground ~sequences:true in
  let params = ExClause.params_of on in
  check "clause grounding: the unconditioned parameter is gone" (not (Map.Poly.mem params s1));
  check "clause grounding: the parameter a condition mentions stays" (Map.Poly.mem params s2);
  let args =
    Set.to_list (Set.union on.ExClause.positive on.ExClause.negative)
    |> List.concat_map ~f:(function
         | ExAtom.PApp (_, ts) | ExAtom.PPApp (_, (_, ts)) -> ts
         | ExAtom.FCon _ -> [])
  in
  let literals =
    List.filter_map args ~f:(fun t -> Option.map (A.seq_elements_old t) ~f:(fun _ -> Term.str_of t))
  in
  check "clause grounding: [$1] became one non-empty literal in every atom"
    (List.length literals = 3
    && List.length (List.dedup_and_sort ~compare:String.compare literals) = 1
    && List.for_all args ~f:(fun t ->
           match A.seq_elements_old t with Some es -> List.length es >= 1 | None -> true))

(* --- 14. the validator's re-ask for a sequence that carries information --- *)
let () =
  check "lacks variety: the empty sequence" (A.sequence_lacks_variety empty);
  check "lacks variety: one position" (A.sequence_lacks_variety (unit_ (i 3)));
  check "lacks variety: one element repeated"
    (A.sequence_lacks_variety (cat (unit_ (i 3)) (unit_ (i 3))));
  check "lacks variety: not two different elements"
    (not (A.sequence_lacks_variety (cat (unit_ (i 3)) (unit_ (i 4)))));
  check "lacks variety: a variable is not judged"
    (not (A.sequence_lacks_variety (Term.mk_var (sv "s") (seq int))));
  let s = Term.mk_var (sv "s") (seq int) in
  let j = Term.mk_var (sv "j") int in
  let k = sv "k" in
  let phi =
    Formula.and_of
      [
        Formula.gt (T_seq.mk_nth int s j) (i 0);
        Formula.eq (T_seq.mk_nth int s (T_int.mk_add j (i 1))) (i 0);
        Formula.forall [ (k, int) ]
          (Formula.geq (T_seq.mk_nth int s (Term.mk_var k int)) (i 0));
      ]
  in
  check "read indices: j and j+1, not the bound k"
    (List.length (A.seq_read_indices phi (sv "s")) = 2);
  let sat_with cond value =
    let phi = Formula.subst (Map.Poly.singleton (sv "s") value) cond in
    match Z3Smt.Z3interface.check_sat ~timeout:(Some 5000) ~id:None Map.Poly.empty [ phi ] with
    | `Sat _ -> Some true
    | `Unsat -> Some false
    | _ -> None
  in
  let fallback = A.sequence_vary_condition ~elem_sort:int ~read_indices:[] s in
  check "vary condition: the empty sequence does not meet it"
    (Stdlib.( = ) (sat_with fallback empty) (Some false));
  check "vary condition: one position does not meet it, even with the read past the end open"
    (Stdlib.( = ) (sat_with fallback (unit_ (i 5))) (Some false));
  check "vary condition: [3; 3] does not meet it"
    (Stdlib.( = ) (sat_with fallback (cat (unit_ (i 3)) (unit_ (i 3)))) (Some false));
  check "vary condition: [3; 4] meets it"
    (Stdlib.( = ) (sat_with fallback (cat (unit_ (i 3)) (unit_ (i 4)))) (Some true));
  let at_reads =
    A.sequence_vary_condition ~elem_sort:int
      ~read_indices:(A.seq_read_indices phi (sv "s")) s
  in
  let at_j jv t =
    sat_with (Formula.subst (Map.Poly.singleton (sv "j") (i jv)) at_reads) t
  in
  check "vary condition at the reads: j = 0 on [3; 4] meets it"
    (Stdlib.( = ) (at_j 0 (cat (unit_ (i 3)) (unit_ (i 4)))) (Some true));
  check "vary condition at the reads: j = 1 on [3; 4] reads past the end and does not"
    (Stdlib.( = ) (at_j 1 (cat (unit_ (i 3)) (unit_ (i 4)))) (Some false))

(* --- 15. relations between WHOLE sequences, and the read-back of a candidate
       that does not use a cell.  A position-free equality between two
       sequence terms has one truth value in every model at a ground row, and
       it is the only thing that can say [x = seq.extract y i n]; so it is kept
       through the cell-only cut, and a read without [seq.nth] is what makes it
       theory-fixed.  A read-back universal whose body does not mention its
       index is replaced by the premise [exists j. guard j]: that premise must
       be exactly the guard's satisfiability, or dropping the binder would
       change the candidate --- *)
let () =
  let sv n = Term.mk_var (Ident.Tvar n) (seq int) in
  let x = sv "x" and y = sv "y" and z = sv "z" in
  let n = Term.mk_var (Ident.Tvar "n") int in
  let k = Term.mk_var (Ident.Tvar "k") int in
  let eq = Formula.eq in
  check "sequence equality: x = y" (C.is_sequence_equality (eq x y));
  check "sequence equality: x = seq.extract y n k"
    (C.is_sequence_equality (eq x (T_seq.mk_extract int y n k)));
  check "sequence equality: x = seq.store y n k"
    (C.is_sequence_equality (eq x (T_seq.mk_store int y n k)));
  check "sequence equality: x = y ++ z" (C.is_sequence_equality (eq x (cat y z)));
  check "sequence equality: the store case is the special one it subsumes"
    (C.is_seq_store_equality (eq x (T_seq.mk_store int y n k)));
  check "sequence equality: not x = x" (not (C.is_sequence_equality (eq x x)));
  check "sequence equality: not with a read inside, x = seq.unit (seq.nth y n)"
    (not (C.is_sequence_equality (eq x (unit_ (T_seq.mk_nth int y n)))));
  check "sequence equality: not between integers, n = k" (not (C.is_sequence_equality (eq n k)));
  check "sequence equality: not a length comparison, n = seq.len x"
    (not (C.is_sequence_equality (eq n (T_seq.mk_len int x))));
  check "sequence equality: not under a negation"
    (not (C.is_sequence_equality (Formula.mk_neg (eq x y))));
  (* the premise that replaces a vacuous universal *)
  let s = Term.mk_var (Ident.Tvar "s") (seq int) in
  let j = Term.mk_var (Ident.Tvar "j") int in
  let senv =
    Map.Poly.of_alist_exn
      [ (Ident.Tvar "s", Logic.ExtTerm.of_old_sort (seq int)); (Ident.Tvar "j", Logic.IntTerm.SInt) ]
  in
  let valid phi =
    match
      Z3Smt.Z3interface.check_sat ~timeout:(Some 5000) ~id:None Map.Poly.empty
        [ Formula.mk_neg phi ]
    with
    | `Unsat -> true
    | _ -> false
  in
  let exists_guard ~sentinel =
    match A.cell_read_guard ~sentinel ~path:seq_path (of_old s) [ of_old j ] with
    | Some g ->
        Formula.exists [ (Ident.Tvar "j", int) ] (Logic.ExtTerm.to_old_fml none senv g)
    | None -> Formula.mk_true ()
  in
  let premise ~sentinel =
    match A.cell_read_guard_satisfiable ~sentinel ~path:seq_path (of_old s) with
    | Some p -> Logic.ExtTerm.to_old_fml none senv p
    | None -> Formula.mk_true ()
  in
  check "vacuous universal, no sentinel: the premise is exactly [exists j. 0 <= j < seq.len s]"
    (valid (Formula.mk_iff (premise ~sentinel:false) (exists_guard ~sentinel:false)));
  check "vacuous universal, no sentinel: the premise is not [true] (the empty sequence has no position)"
    (not (valid (premise ~sentinel:false)));
  check "vacuous universal, sentinel: the premise is [true], and so is the guard's satisfiability"
    (Option.is_none (A.cell_read_guard_satisfiable ~sentinel:true ~path:seq_path (of_old s))
    && valid (exists_guard ~sentinel:true));
  match C.array_paths [ arr int int ] with
  | [ ap ] ->
      check "vacuous universal, array: no premise"
        (Option.is_none
           (A.cell_read_guard_satisfiable ~path:ap
              (of_old (Term.mk_var (Ident.Tvar "a") (arr int int)))))
  | _ -> check "array path" false

let () =
  printf "seq cells: %d ok, %d violations\n" !ok !bad;
  exit (if !bad = 0 then 0 else 1)
