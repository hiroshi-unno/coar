(* Does inlining a [define-fun] call with [SMT.Smtlib2.fold_inlined_selector_reads] on read an
 * equivalent problem, and keep a chain of definitions linear in size?
 *
 * With the switch on, a selector the definition's body applies to a formal whose actual argument
 * is an application of the selector's constructor is replaced by the field.  What is checked:
 *   - on a chain of definitions each reading its formal three times and passing a constructor
 *     application built from those reads to the next (the shape whose plain inlining triples per
 *     level), the readings with the switch off and on are equivalent (asked of Z3) and print the
 *     same at depths 1 to 5 (the reader's closing normalisation contracts the reads in the
 *     assertion either way), and the stored body of the first definition is smaller folded from
 *     depth 2 on;
 *   - at depth 40, where the plain stored body would have about 3^40 copies, the folded one has
 *     at most 3 (depth + 1)^2 nodes (the field passed down grows by one addition per level);
 *   - an actual that is not a constructor application (a variable) leaves the reading as it is,
 *     printed the same with the switch on and off;
 *   - a selector of another constructor ([hd nil]) is not folded, since its value is
 *     unspecified, and the reading stays equivalent;
 *   - a read of a read ([fst (snd v)] with [v] a nested constructor application) is folded
 *     through both levels.
 *
 * Run from the repository root:
 *   dune build test/inline_selector_fold.exe && ./_build/default/test/inline_selector_fold.exe
 *
 * With [--dump plain|fold FILE] it instead prints the constraint problem the PCSP reader makes of
 * FILE with the switch off or on, and on stderr the number of reads folded: two processes, one per
 * setting, print the same text exactly when the switch leaves that reading unchanged (each process
 * draws fresh names from the same start). *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let () =
  match Sys.get_argv () with
  | [| _; "--dump"; mode; file |] ->
      SMT.Smtlib2.fold_inlined_selector_reads := String.equal mode "fold";
      print_endline
        (PCSP.Problem.str_of
           (PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true
              ~skolem_pred:true file));
      eprintf "folds=%d\n" (Atomic.get SMT.Smtlib2.folded_reads);
      exit 0
  | _ -> ()

let initial_dtenv = get_dtenv ()
let initial_fenv = get_fenv ()

(* the conjunction of the assertions of [text], read with the switch set to [fold] *)
let read ~fold text =
  set_dtenv initial_dtenv;
  set_fenv initial_fenv;
  SMT.Smtlib2.fold_inlined_selector_reads := fold;
  let phis, _ =
    SMT.Smtlib2.from_string ~print:(fun _ -> ()) ~inline:true
      ~decl_reading:SMT.Problem.Uninterpreted text
  in
  SMT.Smtlib2.fold_inlined_selector_reads := false;
  Typeinf.typeinf_formula ~print:(fun _ -> ()) ~default:(Some T_int.SInt)
  @@ Formula.and_of phis

let equivalent phi phi' =
  match
    Z3Smt.Z3interface.is_valid ~id:None (get_fenv ()) (Formula.mk_iff phi phi')
  with
  | b -> b
  | exception e ->
      printf "     Z3: %s\n" (Exn.to_string e);
      false

let header = "(declare-datatypes ((P 0)) (((mk (cur Int) (fin Int)))))\n"

(* c_0 .. c_n: c_j reads its formal three times and passes [mk (cur v + 1) (fin v)] to c_{j+1} *)
let chain n =
  let defs =
    List.init (n + 1) ~f:(fun i ->
        let j = n - i in
        if j = n then
          sprintf "(define-fun c%d ((v P)) Bool (>= (cur v) (fin v)))\n" j
        else
          sprintf
            "(define-fun c%d ((v P)) Bool (and (>= (cur v) 0) (<= (cur v) (fin v)) (c%d (mk (+ (cur v) 1) (fin v)))))\n"
            j (j + 1))
  in
  header ^ String.concat defs
  ^ "(declare-fun x () P)\n(assert (=> (c0 x) (>= (fin x) (cur x))))\n"

(* the size of the stored (inlined) body of the definition [c0] after the last reading *)
let c0_size () =
  match Map.Poly.find (get_inlined_defs ()) (Ident.Tvar "c0") with
  | Some (_, _, body, _, _) -> Term.ast_size body
  | None -> -1

let () =
  for n = 1 to 5 do
    let text = chain n in
    let plain = read ~fold:false text in
    let dp = c0_size () in
    let folded = read ~fold:true text in
    let df = c0_size () in
    printf "     depth %d: assertion %d nodes plain, %d folded; c0 body %d plain, %d folded\n" n
      (Formula.ast_size plain) (Formula.ast_size folded) dp df;
    check (sprintf "depth %d: equivalent" n) (equivalent plain folded);
    (* the reader's closing normalisation contracts the same reads in the assertion, so the
       assertions come out the same; the stored definition is where the copies stay *)
    check (sprintf "depth %d: assertion printed the same" n)
      (String.equal (Formula.str_of plain) (Formula.str_of folded));
    if n >= 2 then check (sprintf "depth %d: c0 body smaller folded" n) (0 < df && df < dp)
  done;
  let n = 40 in
  let folded = read ~fold:true (chain n) in
  let df = c0_size () in
  printf "     depth %d: assertion %d nodes, c0 body %d nodes folded\n" n
    (Formula.ast_size folded) df;
  (* quadratic, not geometric: the field passed down grows by one addition per level *)
  check (sprintf "depth %d: c0 body at most 3 (depth + 1)^2 nodes" n)
    (0 < df && df <= 3 * (n + 1) * (n + 1))

(* an actual that is a variable: nothing to fold, the same reading *)
let () =
  let text =
    header
    ^ "(define-fun d ((v P)) Bool (= (cur v) (fin v)))\n\
       (declare-fun y () P)\n\
       (assert (d y))\n"
  in
  check "variable actual: reading unchanged"
    (String.equal
       (Formula.str_of (read ~fold:false text))
       (Formula.str_of (read ~fold:true text)))

(* a selector of another constructor: left as it is *)
let () =
  let text =
    "(declare-datatypes ((L 0)) (((nil) (cons (hd Int) (tl L)))))\n\
     (define-fun h ((l L)) Int (hd l))\n\
     (declare-fun k () Int)\n\
     (assert (and (= (h nil) k) (= (h (cons 3 nil)) 3)))\n"
  in
  let plain = read ~fold:false text and folded = read ~fold:true text in
  printf "     other constructor: %s\n" (Formula.str_of folded);
  check "other constructor: [hd nil] kept"
    (String.is_substring (Formula.str_of folded) ~substring:"hd");
  check "other constructor: equivalent" (equivalent plain folded)

(* a read of a read *)
let () =
  let text =
    "(declare-datatypes ((Q 0) (R 0)) (((pair (fst Int) (snd R))) ((box (val Int)))))\n\
     (define-fun e ((v Q)) Bool (= (val (snd v)) (fst v)))\n\
     (declare-fun a () Int)\n\
     (declare-fun b () Int)\n\
     (assert (e (pair a (box b))))\n"
  in
  let plain = read ~fold:false text and folded = read ~fold:true text in
  printf "     nested: %s\n" (Formula.str_of folded);
  check "nested: no selector left"
    (not
       (List.exists [ "val"; "snd"; "fst" ] ~f:(fun s ->
            String.is_substring (Formula.str_of folded) ~substring:s)));
  check "nested: equivalent" (equivalent plain folded)

(* Stand-ins must avoid predicate names too, including when a Boolean
   definition is read as a term rather than directly as a formula. *)
let () =
  List.iter [ "#inline_read0"; "#inline_read1"; "independent_flag" ] ~f:(fun name ->
      let predicate =
        read ~fold:false
          (sprintf
             "(set-logic HORN)\n(declare-fun |%s| () Bool)\n(assert |%s|)\n"
             name name)
      in
      check (name ^ ": HORN declaration occupies the predicate namespace")
        (Set.mem (Formula.pvs_of predicate) (Ident.Pvar name));
      List.iter [ false; true ] ~f:(fun term_context ->
          let call =
            if term_context then "(= (f (C true)) true)" else "(f (C true))"
          in
          let text =
            sprintf
              "(set-logic HORN)\n\
               (declare-datatypes ((D 0)) (((C (sel Bool)))))\n\
               (declare-fun |%s| () Bool)\n\
               (define-fun f ((v D)) Bool (and (sel v) |%s|))\n\
               (assert (not |%s|))\n\
               (assert %s)\n"
              name name name call
          in
          let plain = read ~fold:false text in
          let before = Atomic.get SMT.Smtlib2.folded_reads in
          let folded = read ~fold:true text in
          let label =
            sprintf "predicate %s in %s context" name
              (if term_context then "term" else "formula")
          in
          check (label ^ ": both readings are contradictory")
            (equivalent plain (Formula.mk_false ())
            && equivalent folded (Formula.mk_false ()));
          check (label ^ ": equivalent") (equivalent plain folded);
          check (label ^ ": selector folding still acts")
            (Atomic.get SMT.Smtlib2.folded_reads > before)))

let () =
  ignore (read ~fold:true (chain 2));
  let parent_defs = get_inlined_defs () in
  let child =
    Domain.spawn (fun () ->
        let inherited = Map.Poly.mem (get_inlined_defs ()) (Ident.Tvar "c0") in
        set_inlined_defs Map.Poly.empty;
        (inherited, Map.Poly.is_empty (get_inlined_defs ())))
  in
  set_inlined_defs Map.Poly.empty;
  let inherited, isolated = Domain.join child in
  check "inlined definitions: child inherits the complete parsed environment"
    inherited;
  check "inlined definitions: child update stays in the child" isolated;
  check "inlined definitions: parent update stays in the parent"
    (Map.Poly.is_empty (get_inlined_defs ()));
  set_inlined_defs parent_defs;
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
