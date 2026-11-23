(* The exact step encoding of the cell route, against the example it encodes.

   A candidate [phi] over cell columns is read back as
   [P(x..) := forall k. phi(x.., k, a[k])], so a step example
   [N(x1, t1) => P(x2, t2)] with concrete arrays means
     EXACT:  (forall k. phi(x1, k, t1[k]))  =>  forall j. phi(x2, j, t2[j]).
   [CellArray.exact_step_cells] keeps the head's universal and instantiates the
   body's at K(j) -- the head's own index variables (the frame instance) and a
   list of literal indices standing in for what the step clause reads:
     ENC:    forall j. (/\ over k in K(j) of phi(x1, k, t1[k])) => phi(x2, j, t2[j]).

   Pinned here, with Z3 deciding each formula (free variables read
   universally):
   - ENC implies EXACT for every candidate tried, the looped and the
     value-only ones among them: meeting the encoding means meeting the
     example.  The ordinary expansion samples the body's indices apart from
     the head's and does not have this property.
   - the intended slice invariant [0 <= j_a < n /\ j_b = j_a + i => v_a = v_b]
     is accepted on two instances of the step clause of a slice walk, one of
     them an instance whose premise is false at an index the head also
     reads;
   - drop the frame instances (keep only the literal tuples) and that
     invariant is REJECTED on that instance although it is a solution: the
     frame instance is what an untouched cell's fact crosses the step by;
   - on a one-array clause [N(a, n) /\ a[0] = 7 => N(a, n + 1)], a solution
     that is false exactly where the clause reads is accepted with the atoms'
     integer arguments as literals and rejected without them: the literals are
     what stands in for the clause's reads;
   - the helper declines a product above its bound, a sequence path and an
     array read through a parameter.
   Built directly; no input states the constraint the synthesizer builds.
     dune build test/celled_step_exact.exe && ./_build/default/test/celled_step_exact.exe *)
open Core
open Ast
open Ast.LogicOld
module A = PCSatCommon.CellArray
module Q = PCSatCommon.CellQual

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr bad;
    print_endline ("VIOLATION " ^ name))

let int = T_int.SInt
let arr = T_array.mk_array_sort int int
let i n = T_int.mk_int (Z.of_int n)
let valid phi = Z3Smt.Z3interface.is_valid ~id:None Map.Poly.empty phi

let const v = T_array.mk_const_array int int (i v)
let store a k v = T_array.mk_store int int a (i k) (i v)
let cells t = A.eval_array_expr ~params:Map.Poly.empty (Logic.ExtTerm.of_old_term t)

(* --- the slice walk: I(a, b, i, n), one cell per array --------------------- *)
let paths2 = Q.array_paths [ arr; arr; int; int ]
let pa = List.nth_exn paths2 0
let pb = List.nth_exn paths2 1

(* candidates as functions of (i, n) and the cells (j_a, v_a, j_b, v_b) *)
let intended ~i ~n = function
  | [ ja; va; jb; vb ] ->
      Formula.mk_imply
        (Formula.and_of
           [ Formula.leq (T_int.zero ()) ja; Formula.lt ja n; Formula.eq jb (T_int.mk_add ja i) ])
        (Formula.eq va vb)
  | _ -> assert false

let looped ~i:_ ~n = function
  | [ ja; _; jb; _ ] -> Formula.or_of [ Formula.leq ja n; Formula.neq jb ja ]
  | _ -> assert false

let value_rel ~i:_ ~n:_ = function
  | [ _; va; _; vb ] -> Formula.eq va vb
  | _ -> assert false

let zero_prefix ~i:_ ~n = function
  | [ ja; va; _; _ ] ->
      Formula.mk_imply
        (Formula.and_of [ Formula.leq (T_int.zero ()) ja; Formula.lt ja n ])
        (Formula.eq va (T_int.zero ()))
  | _ -> assert false

let index_bound ~i:_ ~n = function
  | [ ja; _; _; _ ] -> Formula.lt ja n
  | _ -> assert false

(* a step example I(ta, tb, iv, n) => I(ta, tb, iv, n + 1) *)
type step = { ta : Term.t; tb : Term.t; iv : int; n : int }

let enc ?(frame = true) ?(bound = 1000) st cand =
  match
    A.exact_step_cells
      ~body:[ (pa, cells st.ta); (pb, cells st.tb) ]
      ~qpa_body:1
      ~head:[ (pa, cells st.ta); (pb, cells st.tb) ]
      ~qpa_head:1
      ~literals:(List.map ~f:Z.of_int [ st.iv; st.n; st.n + 1; st.iv + st.n; st.iv + st.n + 1 ])
      ~bound
  with
  | None -> None
  | Some (js, head, tuples) ->
      let jset = Set.Poly.of_list (List.map js ~f:fst) in
      let tuples =
        if frame then tuples
        else
          List.filter tuples ~f:(fun t ->
              Set.are_disjoint jset
                (Set.Poly.map ~f:fst @@ Set.Poly.union_list
                @@ List.map t ~f:Term.term_sort_env_of))
      in
      Some
        (Formula.mk_imply
           (Formula.and_of (List.map tuples ~f:(cand ~i:(i st.iv) ~n:(i st.n))))
           (cand ~i:(i st.iv) ~n:(i (st.n + 1)) head))

let exact st cand =
  let ka = Ident.Tvar "ka" and kb = Ident.Tvar "kb" in
  let ja = Ident.Tvar "ja" and jb = Ident.Tvar "jb" in
  let read p t k = A.read_at_symbolic ~path:p (cells t) [ Term.mk_var k int ] in
  let at n (xa, xb) =
    cand ~i:(i st.iv) ~n:(i n)
      [ Term.mk_var xa int; read pa st.ta xa; Term.mk_var xb int; read pb st.tb xb ]
  in
  Formula.mk_imply
    (Formula.forall [ (ka, int); (kb, int) ] (at st.n (ka, kb)))
    (at (st.n + 1) (ja, jb))

(* E1: the premise is false at a_0 = 9 against b_3 = 0, and the head asks the
   same cells; a[n] = b[i+n] holds (a[2] = b[5] = 0), so this is an instance of
   the step clause *)
let e1 = { ta = store (const 0) 0 9; tb = const 0; iv = 3; n = 2 }

(* E2: the step makes a_2 = b_5 = 7 part of the prefix *)
let e2 = { ta = store (const 0) 2 7; tb = store (const 0) 5 7; iv = 3; n = 2 }

let enc_exn ?frame st cand = Option.value_exn (enc ?frame st cand)

let () =
  List.iter [ ("e1", e1); ("e2", e2) ] ~f:(fun (tag, st) ->
      (* soundness, per candidate: ENC valid implies EXACT valid *)
      List.iter
        [
          ("intended", intended);
          ("looped", looped);
          ("value relation", value_rel);
          ("zero prefix", zero_prefix);
          ("index bound", index_bound);
        ]
        ~f:(fun (name, cand) ->
          let e = valid (enc_exn st cand) in
          check (sprintf "%s/%s: encoding implies the example" tag name)
            ((not e) || valid (exact st cand)));
      check (tag ^ ": intended invariant accepted") (valid (enc_exn st intended)));
  (* the candidates the example rules out are rejected *)
  check "e2: zero prefix violates the example" (not (valid (exact e2 zero_prefix)));
  check "e2: zero prefix rejected" (not (valid (enc_exn e2 zero_prefix)));
  (* [j_a < n] holds of the example only vacuously -- its premise fails past
     the prefix -- so it is accepted by both *)
  check "e2: index bound meets the example vacuously" (valid (exact e2 index_bound));
  (* the frame instance is what accepts the invariant on e1 *)
  check "e1: without frame instances the invariant is rejected"
    (not (valid (enc_exn ~frame:false e1 intended)));
  (* shape: the head's two indices are fresh and each literal tuple is there *)
  match
    A.exact_step_cells
      ~body:[ (pa, cells e2.ta); (pb, cells e2.tb) ]
      ~qpa_body:1
      ~head:[ (pa, cells e2.ta); (pb, cells e2.tb) ]
      ~qpa_head:1 ~literals:(List.map ~f:Z.of_int [ 2; 3; 3 ]) ~bound:1000
  with
  | Some (js, head, tuples) ->
      check "shape: two head indices" (List.length js = 2);
      check "shape: head appends index and value per array" (List.length head = 4);
      (* K = {j_a, j_b, 2, 3}, the literal 3 given twice counted once *)
      check "shape: 4 x 4 body instances" (List.length tuples = 16)
  | None -> check "shape: built" false

(* --- the one-array clause N(a, n) /\ a[0] = 7 => N(a, n + 1) ----------------
   phi(n, j, u) = (n = 0 /\ (j <> 0 \/ u <> 7)) solves it together with the
   fact [a[0] <> 7 => N(a, 0)]: the step's premise needs a[0] <> 7 and the
   clause asks a[0] = 7, so the step is never applicable.  Its instance at
   n = 0 with a = store (const 0) 0 7 is an example; the premise is false only
   at index 0, which the clause reads and which the atoms' arguments (0 and 1)
   supply. *)
let paths1 = Q.array_paths [ arr; int ]
let p1 = List.hd_exn paths1

let reads_solution ~n = function
  | [ j; u ] ->
      Formula.and_of
        [ Formula.eq n (T_int.zero ()); Formula.or_of [ Formula.neq j (T_int.zero ()); Formula.neq u (i 7) ] ]
  | _ -> assert false

let enc1 literals =
  let t = cells (store (const 0) 0 7) in
  match
    A.exact_step_cells ~body:[ (p1, t) ] ~qpa_body:1 ~head:[ (p1, t) ] ~qpa_head:1
      ~literals ~bound:1000
  with
  | Some (_, head, tuples) ->
      Formula.mk_imply
        (Formula.and_of (List.map tuples ~f:(reads_solution ~n:(i 0))))
        (reads_solution ~n:(i 1) head)
  | None -> Formula.mk_false ()

let () =
  check "reads: accepted with the arguments as literals" (valid (enc1 [ Z.zero; Z.one ]));
  check "reads: rejected without them" (not (valid (enc1 [])))

(* --- declined shapes --- *)
let () =
  check "decline: product above the bound" (Option.is_none (enc ~bound:3 e2 intended));
  let seq_paths = Q.array_paths ~sequences:true [ T_seq.SSeq int; int ] in
  (match seq_paths with
  | sp :: _ ->
      let s = T_seq.mk_empty int in
      let sc = A.eval_path ~params:Map.Poly.empty sp s in
      check "decline: sequence path"
        (Option.is_none
           (A.exact_step_cells ~body:[ (sp, sc) ] ~qpa_body:1 ~head:[ (sp, sc) ]
              ~qpa_head:1 ~literals:[] ~bound:1000))
  | [] -> check "decline: sequence path exists" false);
  let x = Ident.Tvar "$a" in
  let params = Map.Poly.singleton x (Logic.ExtTerm.of_old_sort arr) in
  let open_arr = A.eval_path ~params p1 (Term.mk_var x arr) in
  check "decline: an array read through a parameter"
    (Option.is_none
       (A.exact_step_cells ~body:[ (p1, open_arr) ] ~qpa_body:1 ~head:[ (p1, open_arr) ]
          ~qpa_head:1 ~literals:[ Z.zero ] ~bound:1000))

let () =
  printf "celled_step_exact: %d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
