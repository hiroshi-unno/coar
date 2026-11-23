(* With [zero_unknown.external.cvc5_spelling.unindex_recursive_functions], is Z3's indexed spelling of a
 * recursive function's application, [((_ len 0) x)], rewritten to [(len x)]
 * before the text goes to cvc5, so that cvc5 reads the question instead of
 * refusing it at parse ("Unknown indexed function")?
 *
 * Checks: the indexed text is refused by cvc5 and the rewritten one proved;
 * the rewrite replaces exactly the indexed spans (quoting kept) and nothing
 * else; a text without a recursive definition, or with one but no indexed
 * application, is returned byte-identical; a name spelled with both indices
 * or also bound elsewhere declines the question; another index is left as it
 * is; with the switch on, a text defining a recursive function is asked
 * with [--enum-inst] and no other text gains an option, and a recursive
 * question cvc5's defaults do not prove in seconds is asked with it (cvc5
 * 1.4.2 proves it; 1.0.4 does not, which the test reports only).
 * And the solver interface's question dumps: a check made under
 * [Z3interface.with_query_dump] on a solver holding a recursive definition
 * is written with [(len n)], not Z3's [((_ len 0) n)], and the file is read
 * back by Z3 (which answers it), by cvc5 (which proves it) and by this
 * tool's SMT-LIB reader.
 * Needs [./cvc5] (or cvc5 on PATH), as the retries do.
 *
 * Build and run with
 *   dune build test/cvc5_recursive_functions.exe && ./_build/default/test/cvc5_recursive_functions.exe *)

open Core
module C = PCSatCommon.Cvc5Proof

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

(* Z3's printing of a question about a recursive length: [x0] is [nil] and
   has length 1, which no model satisfies *)
let defs =
  "(set-logic ALL)\n\
   (declare-datatypes ((L 0)) (((cons (hd Int) (tl L)) (nil))))\n\
   (declare-fun x0 () L)\n\
   (define-funs-rec ((len ((x!1 L)) Int)) ((ite ((_ is nil) x!1) 0 (+ 1 ((_ \
   len 0) (tl x!1))))))\n"

let text = defs ^ "(assert (and ((_ is nil) x0) (= ((_ len 0) x0) 1)))\n"

let expected =
  "(set-logic ALL)\n\
   (declare-datatypes ((L 0)) (((cons (hd Int) (tl L)) (nil))))\n\
   (declare-fun x0 () L)\n\
   (define-funs-rec ((len ((x!1 L)) Int)) ((ite ((_ is nil) x!1) 0 (+ 1 (len \
   (tl x!1))))))\n\
   (assert (and ((_ is nil) x0) (= (len x0) 1)))\n"

let asked t = Option.bind t ~f:C.cvc5_text

let count_question =
  "(set-logic ALL)\n\
   (declare-fun x0 () (Array Int Int))\n\
   (declare-fun x2 () Int)\n\
   (declare-fun x1 () Int)\n\
   (declare-fun x3 () Int)\n\
   (define-funs-rec ( ( cnt ((x!1 Int) (x!2 Int) (x!3 (Array Int Int))) Int))\n\
  \                 ( (let ((a!1 (ite (= (select x!3 (- x!2 1)) x!1) 1 0)))\n\
  \                     (ite (<= x!2 0) 0 (+ (cnt x!1 (- x!2 1) x!3) a!1)))))\n\
   (assert (let ((a!1 (not (<= 0 (- (- 1) (select x0 2)))))\n\
  \      (a!2 (not (<= 0 (- (- 1) (select x0 1)))))\n\
  \      (a!3 (not (<= 0 (- (- 1) (select x0 0)))))\n\
  \      (a!4 (not (<= 0 (+ (- 1 x1) x3))))\n\
  \      (a!5 (not (= (- (select x0 0) x3) 0)))\n\
  \      (a!11 (forall ((|#tvar0| Int))\n\
  \              (not (>= (- (- 1) (select x0 |#tvar0|)) 0))))\n\
  \      (a!12 (not (<= 0 (+ (- (- 1) x2) x1))))\n\
  \      (a!13 (not (<= 0 (+ (- 2) (cnt x2 x2 x0))))))\n\
   (let ((a!6 (ite (= (- (select x0 1) x3) 0) a!5 true))\n\
  \      (a!7 (ite (= (- (select x0 1) x3) 0) false a!5)))\n\
   (let ((a!8 (ite (= (- (select x0 2) x3) 0) a!7 a!6)))\n\
   (let ((a!9 (ite (= (+ (- 1) x2) 0) true (ite (= (+ (- 2) x2) 0) a!6 a!8))))\n\
   (let ((a!10 (not (= true (ite (= x2 0) true a!9)))))\n\
  \  (and a!1\n\
  \       a!2\n\
  \       a!3\n\
  \       (not (<= 0 (- (- 1) x2)))\n\
  \       a!4\n\
  \       (not (<= 0 (+ (- 4) x2)))\n\
  \       (not (<= 0 (- x1)))\n\
  \       a!10\n\
  \       (forall ((|#tvar1| Int))\n\
  \         (let ((a!1 (not (<= 0 (+ (- (- 1) |#tvar1|) x1))))\n\
  \               (a!2 (not (<= 0 (+ (- 2) (cnt |#tvar1| x2 x0))))))\n\
  \           (or a!1 a!2)))\n\
  \       a!11\n\
  \       (or a!12 a!13))))))))\n"

(* A question over a recursive length [len n = if n <= 0 then 0 else 1 +
   len (n - 1)], [len 3 = 7], which has no model, asked through
   [Z3interface.z3_check] under [with_query_dump]; the file it writes must
   spell the applications [(len ...)] and be read by Z3, cvc5 and this tool's
   SMT-LIB reader alike. *)
let dump_section () =
  let module Z = Z3Smt.Z3interface in
  let ctx = Z3.mk_context [] in
  let int = Z3.Arithmetic.Integer.mk_sort ctx in
  let len = Z3.FuncDecl.mk_rec_func_decl_s ctx "len" [ int ] int in
  let n = Z3.Arithmetic.Integer.mk_const_s ctx "n" in
  let num k = Z3.Arithmetic.Integer.mk_numeral_i ctx k in
  Z3.FuncDecl.add_rec_def ctx len [ n ]
    (Z3.Boolean.mk_ite ctx
       (Z3.Arithmetic.mk_le ctx n (num 0))
       (num 0)
       (Z3.Arithmetic.mk_add ctx
          [
            num 1;
            Z3.FuncDecl.apply len [ Z3.Arithmetic.mk_sub ctx [ n; num 1 ] ];
          ]));
  let solver = Z3.Solver.mk_solver ctx None in
  Z3.Solver.add solver
    [ Z3.Boolean.mk_eq ctx (Z3.FuncDecl.apply len [ num 3 ]) (num 7) ];
  check "Z3's own printing spells the application indexed"
    (String.is_substring (Z3.Solver.to_string solver) ~substring:"(_ len 0)");
  let dir = Filename_unix.temp_dir "recfun_dump" "" in
  let prefix = Filename.concat dir "q" in
  let status = Z.with_query_dump prefix (fun () -> Z.z3_check solver []) in
  check "the asked question is unsat"
    (match status with Z3.Solver.UNSATISFIABLE -> true | _ -> false);
  let file = prefix ^ "_0.smt2" in
  let text = In_channel.read_all file in
  printf "     dumped: %s\n"
    (String.concat ~sep:" | " (String.split_lines text));
  check "the dump spells the application plainly"
    ((not (String.is_substring text ~substring:"(_ len"))
    && String.is_substring text ~substring:"(len ");
  check "the dump defines len by define-funs-rec"
    (String.is_substring text ~substring:"define-funs-rec");
  (* Z3 reads it in a fresh context and answers it *)
  let body =
    match String.substr_index text ~pattern:"(check-sat)" with
    | Some i -> String.prefix text i
    | None -> text
  in
  let ctx2 = Z3.mk_context [] in
  let z3_answer =
    try
      let exprs =
        Z3.AST.ASTVector.to_expr_list
        @@ Z3.SMT.parse_smtlib2_string ctx2 body [] [] [] []
      in
      let s2 = Z3.Solver.mk_solver ctx2 None in
      Z3.Solver.add s2 exprs;
      Z3.Solver.string_of_status (Z3.Solver.check s2 [])
    with e -> "error " ^ Exn.to_string e
  in
  printf "     z3 on the dump: %s\n" z3_answer;
  check "Z3 reads the dump and answers unsat"
    (String.equal z3_answer "unsatisfiable");
  check "cvc5 reads the dump and proves it"
    (* the dump ends with its own [(check-sat)], and [unsat_within] adds
       one; cvc5 refuses a second query without [--incremental] *)
    (match C.cvc5_text body with
    | Some t ->
        C.unsat_within ~trace:(fun l -> printf "     cvc5: %s\n" l) ~ms:10000 t
    | None -> false);
  let read =
    try
      ignore
        (SMT.Smtlib2.from_smt2_file ~print:(fun _ -> ()) ~inline:true file
          : Ast.LogicOld.Formula.t);
      "read"
    with e -> "error " ^ Exn.to_string e
  in
  printf "     this tool's SMT-LIB reader on the dump: %s\n" read;
  check "this tool's SMT-LIB reader reads the dump" (String.equal read "read");
  ignore (Sys_unix.command (sprintf "rm -rf %s" (Filename.quote dir)) : int)

let () =
  let first = ref "" in
  let off =
    C.unsat_within
      ~trace:(fun l -> first := l)
      ~ms:5000
      (Option.value_exn (C.cvc5_text text))
  in
  printf "     cvc5 without the rewrite: %s\n" !first;
  check "without the rewrite cvc5 refuses the indexed text"
    ((not off) && String.is_substring !first ~substring:"Unknown indexed");
  let rewritten = C.unindex_recursive_text text in
  check "the rewrite replaces exactly the indexed spans"
    (Option.equal String.equal rewritten (Some expected));
  check "with the rewrite cvc5 proves it"
    (C.unsat_within
       ~trace:(fun l -> printf "     cvc5: %s\n" l)
       ~ms:10000
       (Option.value_exn (asked rewritten)));
  let plain =
    "(set-logic ALL)\n(declare-fun x () Int)\n(assert (and (> x 0) (< x 0)))\n"
  in
  check "a text without a recursive definition is byte-identical"
    (Option.equal String.equal (C.unindex_recursive_text plain) (Some plain));
  let unapplied = defs ^ "(assert ((_ is nil) x0))\n" in
  let unapplied_body =
    "(set-logic ALL)\n\
     (declare-fun x0 () Int)\n\
     (define-fun-rec f ((n Int)) Int (ite (<= n 0) 0 (f (- n 1))))\n\
     (assert (= x0 1))\n"
  in
  check "a recursive definition with no indexed application is byte-identical"
    (Option.equal String.equal
       (C.unindex_recursive_text unapplied_body)
       (Some unapplied_body)
    && Option.is_some (C.unindex_recursive_text unapplied));
  check "a name spelled with both indices declines"
    (Option.is_none
       (C.unindex_recursive_text
          (defs ^ "(assert (= ((_ len 1) x0) ((_ len 0) x0)))\n")));
  check "a name also bound by a quantifier declines"
    (Option.is_none
       (C.unindex_recursive_text
          (defs ^ "(assert (forall ((len Int)) (= ((_ len 0) x0) len)))\n")));
  check "a name also declared declines"
    (Option.is_none
       (C.unindex_recursive_text
          ("(declare-fun len () Int)\n" ^ defs
         ^ "(assert (= ((_ len 0) x0) 1))\n")));
  let quoted =
    "(set-logic ALL)\n\
     (define-funs-rec ((|g!1| ((n Int)) Int)) ((ite (<= n 0) 0 ((_ |g!1| 0) (- \
     n 1)))))\n\
     (assert (= ((_ g!1 0) 3) 1))\n"
  in
  check "quoting is kept and either spelling of the name matches"
    (Option.equal String.equal
       (C.unindex_recursive_text quoted)
       (Some
          "(set-logic ALL)\n\
           (define-funs-rec ((|g!1| ((n Int)) Int)) ((ite (<= n 0) 0 (|g!1| (- \
           n 1)))))\n\
           (assert (= (g!1 3) 1))\n"));
  let other = defs ^ "(assert (= ((_ len 2) x0) 1))\n" in
  check "another index is left as it is"
    (Option.equal String.equal
       (C.unindex_recursive_text other)
       (Some
          (Option.value_exn (C.unindex_recursive_text defs)
          ^ "(assert (= ((_ len 2) x0) 1))\n")));
  (* the switch's options: [--enum-inst] for a text defining a recursive
     function, only with the switch on, nothing for any other text *)
  C.unindex_recursive := false;
  check "off: no added option" (List.is_empty (C.recursive_options text));
  C.unindex_recursive := true;
  check "on: --enum-inst for a recursive text, nothing for another"
    (List.equal String.equal (C.recursive_options text) [ "--enum-inst" ]
    && List.is_empty (C.recursive_options plain));
  (* a ladder question of a recursive count under a universal (the negation
     of a valid clause, which Z3 answers [sat]): cvc5's default
     instantiation does not prove it within seconds, [--enum-inst] does *)
  let hard =
    Option.value_exn (asked (C.unindex_recursive_text count_question))
  in
  C.unindex_recursive := false;
  let without = C.unsat_within ~ms:3000 hard in
  C.unindex_recursive := true;
  let with_ =
    C.unsat_within ~trace:(fun l -> printf "     cvc5: %s\n" l) ~ms:10000 hard
  in
  printf "     the count question: %s without --enum-inst (3 s), %s with it\n"
    (if without then "proved" else "not proved")
    (if with_ then "proved" else "not proved");
  (* cvc5 1.4.2 proves it with the option in 0.2 s; 1.0.4 proves it with
     neither within 20 s, so what is asserted is the tree's side: the option
     is passed, and it never loses a proof the defaults found *)
  check "on: proved with the option whenever proved without it"
    (with_ || not without);
  C.unindex_recursive := false;
  dump_section ();
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
