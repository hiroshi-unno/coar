(* Does a query dump print Z3's internal halves of [seq.nth] as SMT-LIB that
   means the same?

   Z3's rewriter turns [(seq.nth s i)] into [(ite (and (>= i 0) (< i (seq.len
   s))) (seq.nth_i s i) (seq.nth_u s i))]: [seq.nth_i] is the element in range
   and unconstrained out of range, [seq.nth_u] is an uninterpreted function of
   the sequence and the index, and Z3's own [seq.nth] is [seq.nth_u] out of
   range.  Neither half is SMT-LIB, so cvc5 refuses a dump that prints them;
   and printing both as a plain [seq.nth] (the element in range, an
   unspecified function out of range) changes the answer of a question that
   tells the halves apart.  [Z3interface.dump_question] replaces each half by
   a defined function: [seq.nth] on the side Z3 defines, a fresh
   uninterpreted function on the other.

   Each case below is a small question over the halves, asked of Z3 directly;
   its dump text must
   - contain no [seq.nth_i]/[seq.nth_u] application outside a comment;
   - read back by Z3 (a fresh context) to the same answer;
   - be read by cvc5 when [./cvc5] is present (run from the repository root;
     "cvc5 not run" otherwise, not a failure) and not answered otherwise
     ([unknown] is allowed: cvc5 gives it on the quantified case).
   The control: Z3's printing with each half replaced by [seq.nth] textually
   is read back as well, and on the cases marked [tells] (questions that tell
   the halves apart) it must answer differently, or the cases do not test the
   guard; cvc5's refusal of Z3's own printing is counted.

   Exit 0 when every case passes, 1 otherwise; 2 when this Z3 no longer
   rewrites [seq.nth] into the halves (the test then says nothing).

   [--redump OUTDIR FILE...] instead reads each FILE (an SMT-LIB question
   Z3 accepts, such as an earlier dump with its [(check-sat)] and answer lines
   removed) into a solver and writes the dump text of that solver to
   OUTDIR/FILE's base name: how a dump made before this printing is brought
   forward without rerunning the solver that asked it.

   Build and run with
     dune build test/dump_seq_nth_halves.exe && ./_build/default/test/dump_seq_nth_halves.exe *)

open Core

let ctx = Z3.mk_context []
let int_sort = Z3.Arithmetic.Integer.mk_sort ctx
let num n = Z3.Arithmetic.Integer.mk_numeral_i ctx n
let seq_sort e = Z3.Seq.mk_seq_sort ctx e
let len s = Z3.Seq.mk_seq_length ctx s
let nth s i = Z3.Seq.mk_seq_nth ctx s i
let eq = Z3.Boolean.mk_eq ctx
let neq a b = Z3.Boolean.mk_not ctx (eq a b)

(* the halves' declarations over element sort [e], read off Z3's rewriting of
   [seq.nth] *)
let halves e =
  let s = Z3.Expr.mk_const_s ctx "probe_s" (seq_sort e) in
  let k = Z3.Arithmetic.Integer.mk_const_s ctx "probe_k" in
  let found = ref [] in
  let rec walk t =
    if Z3.Expr.is_const t || Z3.AST.is_var (Z3.Expr.ast_of_expr t) then ()
    else if Z3.AST.is_quantifier (Z3.Expr.ast_of_expr t) then ()
    else
      let d = Z3.Expr.get_func_decl t in
      let n = Z3.Symbol.to_string (Z3.FuncDecl.get_name d) in
      if String.equal n "seq.nth_i" || String.equal n "seq.nth_u" then
        found := (n, d) :: !found;
      List.iter (Z3.Expr.get_args t) ~f:walk
  in
  walk (Z3.Expr.simplify (nth s k) None);
  match
    ( List.Assoc.find !found ~equal:String.equal "seq.nth_i",
      List.Assoc.find !found ~equal:String.equal "seq.nth_u" )
  with
  | Some di, Some du ->
      ( (fun a b -> Z3.FuncDecl.apply di [ a; b ]),
        fun a b -> Z3.FuncDecl.apply du [ a; b ] )
  | _ ->
      printf "Z3 no longer rewrites seq.nth into seq.nth_i/seq.nth_u: nothing tested\n";
      exit 2

let answer_of_status = function
  | Z3.Solver.SATISFIABLE -> "sat"
  | UNSATISFIABLE -> "unsat"
  | UNKNOWN -> "unknown"

let z3_answer asserts =
  let s = Z3.Solver.mk_simple_solver ctx in
  Z3.Solver.add s asserts;
  (s, answer_of_status (Z3.Solver.check s []))

let reread text =
  let c = Z3.mk_context [] in
  match Z3.SMT.parse_smtlib2_string c text [] [] [] [] with
  | v ->
      let s = Z3.Solver.mk_simple_solver c in
      Z3.Solver.add s (Z3.AST.ASTVector.to_expr_list v);
      answer_of_status (Z3.Solver.check s [])
  | exception Z3.Error m -> "error: " ^ String.prefix m 120

let cvc5 = if Stdlib.Sys.file_exists "./cvc5" then Some "./cvc5" else None

let cvc5_answer text =
  match cvc5 with
  | None -> None
  | Some bin ->
      let file = Stdlib.Filename.temp_file "dump_seq_nth" ".smt2" in
      let out_file = file ^ ".out" in
      Out_channel.write_all file
        ~data:("(set-logic ALL)\n" ^ text ^ "\n(check-sat)\n");
      ignore
        (Stdlib.Sys.command
           (sprintf "timeout 60 %s --lang smt2 %s > %s 2>&1" bin
              (Stdlib.Filename.quote file) (Stdlib.Filename.quote out_file))
          : int);
      let out = In_channel.read_all out_file in
      Stdlib.Sys.remove file;
      Stdlib.Sys.remove out_file;
      Some
        (match String.split_lines out with
        | l :: _ when List.mem [ "sat"; "unsat"; "unknown" ] l ~equal:String.equal -> l
        | _ ->
            "error: "
            ^ String.prefix (String.substr_replace_all out ~pattern:"\n" ~with_:" ") 120)

(* an application of a half outside a comment line *)
let prints_a_half text =
  List.exists (String.split_lines text) ~f:(fun l ->
      (not (String.is_prefix (String.lstrip l) ~prefix:";"))
      && (String.is_substring l ~substring:"(seq.nth_i "
         || String.is_substring l ~substring:"(seq.nth_u "))

let redump out files =
  List.iter files ~f:(fun file ->
      let v =
        Z3.SMT.parse_smtlib2_string ctx (In_channel.read_all file) [] [] [] []
      in
      let s = Z3.Solver.mk_simple_solver ctx in
      Z3.Solver.add s (Z3.AST.ASTVector.to_expr_list v);
      let text = fst (Z3Smt.Z3interface.dump_question s []) in
      Out_channel.write_all
        (Stdlib.Filename.concat out (Stdlib.Filename.basename file))
        ~data:text;
      printf "%s: %s\n" file
        (if prints_a_half text then "STILL PRINTS A HALF" else "redumped"));
  exit 0

let () =
  (match Array.to_list (Sys.get_argv ()) with
  | _ :: "--redump" :: out :: files -> redump out files
  | _ -> ());
  let ith, uth = halves int_sort in
  let esort = Z3.Sort.mk_uninterpreted_s ctx "E" in
  let ith_e, uth_e = halves esort in
  let s = Z3.Expr.mk_const_s ctx "s" (seq_sort int_sort) in
  let t = Z3.Expr.mk_const_s ctx "t" (seq_sort int_sort) in
  let se = Z3.Expr.mk_const_s ctx "se" (seq_sort esort) in
  let k = Z3.Arithmetic.Integer.mk_const_s ctx "k" in
  let j = Z3.Arithmetic.Integer.mk_const_s ctx "j" in
  let zero = num 0 and one = num 1 in
  (* name, assertions, expected Z3 answer, whether a plain seq.nth printing
     must answer differently *)
  let cases =
    [
      ("nth_u in range is not the element",
       [ eq (len s) one; neq (uth s zero) (nth s zero) ], "sat", true);
      ("nth_i and nth_u differ out of range",
       [ eq (len s) zero; neq (ith s zero) (uth s zero) ], "sat", true);
      ("nth_i in range is the element",
       [ eq (len s) one; neq (ith s zero) (nth s zero) ], "unsat", false);
      ("seq.nth out of range is nth_u",
       [ eq (len s) zero; neq (uth s zero) (nth s zero) ], "unsat", false);
      ("nth_u is a function of the sequence's value",
       [ eq s t; eq (len s) zero; neq (uth s zero) (uth t zero) ], "unsat", false);
      ("nth_i under a quantifier",
       [ Z3.Quantifier.expr_of_quantifier
           (Z3.Quantifier.mk_forall_const ctx [ j ]
              (Z3.Boolean.mk_implies ctx
                 (Z3.Boolean.mk_and ctx
                    [ Z3.Arithmetic.mk_le ctx zero j;
                      Z3.Arithmetic.mk_lt ctx j (len s) ])
                 (eq (ith s j) zero))
              None [] [] None None);
         eq (len s) (num 2); neq (nth s one) zero ], "unsat", false);
      ("Z3's rewriting of seq.nth, out of range",
       [ eq (Z3.Expr.simplify (nth s k) None) (num 5); eq (len s) zero; eq k zero;
         neq (nth s zero) (num 5) ], "unsat", false);
      ("two element sorts, nth_u in range",
       [ eq (len s) one; neq (uth s zero) (nth s zero);
         eq (len se) one; neq (uth_e se zero) (nth se zero);
         eq (ith_e se zero) (ith_e se zero) ], "sat", true);
    ]
  in
  let failures = ref 0 and refused_before = ref 0 and cvc5_agree = ref 0 in
  List.iter cases ~f:(fun (name, asserts, expected, tells) ->
      let solver, a = z3_answer asserts in
      let text = fst (Z3Smt.Z3interface.dump_question solver []) in
      let z3_text = Z3.Solver.to_string solver in
      let naive =
        String.substr_replace_all
          (String.substr_replace_all z3_text ~pattern:"(seq.nth_i " ~with_:"(seq.nth ")
          ~pattern:"(seq.nth_u " ~with_:"(seq.nth "
      in
      let back = reread text and naive_back = reread naive in
      let c_before = cvc5_answer z3_text and c_after = cvc5_answer text in
      let problems =
        List.filter_opt
          [
            Option.some_if (not (String.equal a expected))
              (sprintf "Z3 answered %s, expected %s" a expected);
            Option.some_if (prints_a_half text) "the dump prints a half";
            Option.some_if (not (String.equal back a))
              (sprintf "the dump read back answered %s" back);
            Option.some_if (tells && String.equal naive_back a)
              "the plain seq.nth printing kept the answer (the case does not test the guard)";
            (* cvc5's [unknown] is its incompleteness (a quantifier over
               sequences), not a different question *)
            (match c_after with
            | Some c when not (String.equal c a || String.equal c "unknown") ->
                Some (sprintf "cvc5 answered %s on the dump" c)
            | _ -> None);
          ]
      in
      (match c_before with
      | Some c when String.is_prefix c ~prefix:"error" -> incr refused_before
      | _ -> ());
      (match c_after with Some c when String.equal c a -> incr cvc5_agree | _ -> ());
      if not (List.is_empty problems) then incr failures;
      printf "%s %s: z3 %s, dump read back %s, plain seq.nth %s, cvc5 before %s, after %s%s\n"
        (if List.is_empty problems then "ok  " else "FAIL")
        name a back naive_back
        (Option.value c_before ~default:"not run")
        (Option.value c_after ~default:"not run")
        (if List.is_empty problems then ""
         else " -- " ^ String.concat ~sep:"; " problems));
  let n = List.length cases in
  printf "%d of %d cases pass; cvc5 %s\n" (n - !failures) n
    (match cvc5 with
    | None -> "not run (no ./cvc5)"
    | Some _ ->
        sprintf "refused Z3's printing on %d of %d, agrees with Z3 on %d of %d dumps"
          !refused_before n !cvc5_agree n);
  exit (if !failures = 0 then 0 else 1)
