(* The sequence-axiom fallback of the validity checks, held to what makes it
   sound: it proves only what is valid on native sequences, it never turns a
   decided answer into another one, it hands back nothing but [`Valid], and it
   declines rather than guess.

   Two parts.
   - Built formulas (no argument): laws the axioms must prove, formulas the
     fallback must NOT prove because they are false on native sequences (an
     out-of-range read, a wrong length, a wrong element), the answer-preserving
     contract of [with_seq_axiom_fallback], and the association rewrite.  A
     formula that is false natively and is proved here is a VIOLATION: it is
     exactly the unsoundness the fallback must not have.
   - SMT-LIB files (each argument): the file's assertions are read as a
     satisfiability problem; the validity question is their negation, and the
     line printed is what the fallback answers on it, beside the native
     answer under the same budget.  A file whose name or first line says
     "expect sat" (the assertions are satisfiable, so the question is NOT
     valid) and is proved is a VIOLATION.

   - Defined functions over sequences, last (the switch is process-wide):
     declined while [seq_axiom_defined_functions] is off; with it on, facts
     following from the definitions are proved and facts false natively
     under the same definitions are never proved (a proof is a VIOLATION).
   - Extensionality, after that (also process-wide): not proved while
     [seq_axiom_extensionality] is off; with it on, equalities that follow
     from lengths and reads are proved and false ones never are.

   Build and run with
     dune build --root . test/seq_axiom_fallback.exe
     ./_build/default/test/seq_axiom_fallback.exe [file.smt2 ...]
   Expected output: "N ok, 0 violations, M undecided" after any file lines;
   the exit status is 1 when there is a violation. *)
open Core
open Ast
open Ast.LogicOld
module Z3i = Z3Smt.Z3interface

let ok = ref 0
let bad = ref 0
let undecided = ref 0

let violation fmt =
  Printf.ksprintf
    (fun s ->
      incr bad;
      printf "VIOLATION: %s\n" s)
    fmt

let fenv = Map.Poly.empty
let budget = 10000

let prove ?(fenv = fenv) phi =
  Z3i.prove_valid_by_seq_axioms ~timeout:budget ~id:None fenv phi

let str_of_outcome = function
  | Z3i.SeqAxProved -> "proved"
  | Z3i.SeqAxNotProved r -> "not-proved (" ^ r ^ ")"
  | Z3i.SeqAxDeclined r -> "declined (" ^ r ^ ")"

(* valid natively: the fallback should prove it *)
let proves ?fenv what phi =
  match prove ?fenv phi with
  | Z3i.SeqAxProved -> incr ok
  | o ->
      incr undecided;
      printf "UNDECIDED (%s): %s: %s\n" what (str_of_outcome o)
        (Formula.str_of phi)

(* false natively (checked by the native theory below): never proved *)
let refuses ?(fenv = fenv) what phi =
  (match
     Z3i.check_sat ~timeout:(Some 5000) ~id:None fenv [ Formula.negate phi ]
   with
  | `Sat _ -> ()
  | _ ->
      incr undecided;
      printf "UNDECIDED (%s): the native theory did not refute it\n" what);
  match prove ~fenv phi with
  | Z3i.SeqAxProved ->
      violation "%s: proved, but it is false on native sequences: %s" what
        (Formula.str_of phi)
  | _ -> incr ok

let es = T_int.SInt
let sq = T_seq.SSeq es
let v name = Term.mk_var (Ident.Tvar name) es
let sv name = Term.mk_var (Ident.Tvar name) sq
let i n = T_int.mk_int (Z.of_int n)
let cat = T_seq.mk_concat es
let unit_ = T_seq.mk_unit es
let nth = T_seq.mk_nth es
let len = T_seq.mk_len es
let store = T_seq.mk_store es
let extract = T_seq.mk_extract es
let empty = T_seq.mk_empty es
let s = sv "s"
let s1 = sv "s1"
let a = sv "a"
let b = sv "b"
let c = sv "c"
let x = v "x"
let y = v "y"
let k = v "k"
let o = v "o"
let n = v "n"
let range lo t hi = Formula.and_of [ Formula.leq lo t; Formula.lt t hi ]
let fa bounds phi = Formula.mk_forall bounds phi
let kb = [ (Ident.Tvar "k", es) ]

let laws () =
  proves "length of a concatenation"
    (Formula.eq (len (cat a b)) (T_int.mk_add (len a) (len b)));
  proves "left read of a concatenation"
    (Formula.mk_imply (range (i 0) k (len a))
       (Formula.eq (nth (cat a b) k) (nth a k)));
  proves "right read of a concatenation"
    (Formula.mk_imply
       (range (len a) k (T_int.mk_add (len a) (len b)))
       (Formula.eq (nth (cat a b) k) (nth b (T_int.mk_sub k (len a)))));
  proves "the element of a unit" (Formula.eq (nth (unit_ x) (i 0)) x);
  proves "the length of a unit and of empty"
    (Formula.and_of
       [ Formula.eq (len (unit_ x)) (i 1); Formula.eq (len empty) (i 0) ]);
  proves "associativity, by the rewrite"
    (Formula.eq (cat (cat a b) c) (cat a (cat b c)));
  proves "empty operands, by the rewrite"
    (Formula.eq (cat empty (cat a empty)) a);
  proves "read of an in-range extract"
    (Formula.mk_imply
       (Formula.and_of
          [
            Formula.leq (i 0) o;
            Formula.leq (i 0) n;
            Formula.leq (T_int.mk_add o n) (len s);
            range (i 0) k n;
          ])
       (Formula.eq (nth (extract s o n) k) (nth s (T_int.mk_add o k))));
  proves "read of a store elsewhere"
    (Formula.mk_imply
       (Formula.and_of [ range (i 0) k (len s); Formula.neq k o ])
       (Formula.eq (nth (store s o x) k) (nth s k)));
  proves "the pointwise shape native sequences do not decide"
    (Formula.mk_imply
       (Formula.and_of
          [
            Formula.eq (len s1) (len s);
            fa kb
              (Formula.mk_imply (range (i 0) k (len s))
                 (Formula.leq (nth s1 k) (nth s k)));
            Formula.leq x y;
          ])
       (fa kb
          (Formula.mk_imply
             (range (i 0) k (T_int.mk_add (len s) (i 1)))
             (Formula.leq (nth (cat s1 (unit_ x)) k) (nth (cat s (unit_ y)) k)))))

let non_laws () =
  refuses "a read below the range (no lower guard)"
    (Formula.eq (nth (cat a b) (i (-1))) (nth a (i (-1))));
  refuses "a read above the range (no upper guard)"
    (Formula.mk_imply
       (Formula.leq (len a) k)
       (Formula.eq (nth (cat a b) k) (nth b (T_int.mk_sub k (len a)))));
  refuses "a wrong length" (Formula.eq (len (cat a (unit_ x))) (len a));
  refuses "a wrong element"
    (Formula.eq (nth (cat a (unit_ x)) (len a)) (nth a (i 0)));
  refuses "commutativity" (Formula.eq (cat a b) (cat b a));
  refuses "a pointwise claim one step too far"
    (Formula.mk_imply
       (fa kb
          (Formula.mk_imply (range (i 0) k (len s))
             (Formula.leq (nth s1 k) (nth s k))))
       (fa kb
          (Formula.mk_imply
             (range (i 0) k (T_int.mk_add (len s) (i 1)))
             (Formula.leq (nth (cat s1 (unit_ x)) k) (nth (cat s (unit_ y)) k)))))

(* the answer a validity check had is kept unless the fallback proves *)
let contract () =
  let law = Formula.eq (len (cat a b)) (T_int.mk_add (len a) (len b)) in
  let wrong = Formula.eq (len (cat a (unit_ x))) (len a) in
  let no_seq = Formula.eq x x in
  let keep what phi answer =
    let got =
      Z3i.with_seq_axiom_fallback ~caller_timeout:(Some budget) ~id:None fenv
        phi answer
    in
    if Stdlib.( = ) got answer then incr ok
    else violation "%s: the answer changed" what
  in
  (* off: nothing changes, not even on a law *)
  keep "off, law, timeout" law `Timeout;
  Z3i.set_seq_axiom_fallback budget;
  keep "a decided Invalid" law (`Invalid []);
  keep "a decided Valid" wrong `Valid;
  keep "no sequence" no_seq `Timeout;
  keep "false natively, undecided" wrong (`Unknown "x");
  (match
     Z3i.with_seq_axiom_fallback ~caller_timeout:(Some budget) ~id:None fenv
       law `Timeout
   with
  | `Valid -> incr ok
  | _ -> violation "on, law, timeout: not turned into Valid");
  (* the whole entry point, on the shape: Valid with the fallback *)
  match
    Z3i.check_valid ~timeout:(Some 2000) ~id:None fenv
      (Formula.mk_imply
         (Formula.and_of
            [
              Formula.eq (len s1) (len s);
              fa kb
                (Formula.mk_imply (range (i 0) k (len s))
                   (Formula.leq (nth s1 k) (nth s k)));
            ])
         (fa kb
            (Formula.mk_imply (range (i 0) k (len s))
               (Formula.leq (nth (cat s1 (unit_ x)) k)
                  (nth (cat s (unit_ y)) k)))))
  with
  | `Valid -> incr ok
  | _ ->
      incr undecided;
      printf "UNDECIDED (check_valid with the fallback on the shape)\n"

let expects_sat file =
  let head = In_channel.with_file file ~f:In_channel.input_line in
  String.is_substring (Filename.basename file) ~substring:"_fail"
  || (match head with
     | Some l -> String.is_substring l ~substring:"expect sat"
     | None -> false)

let run_file file =
  let phi =
    SMT.Smtlib2.from_smt2_file ~print:(fun _ -> ()) ~inline:true file
  in
  let question = Formula.negate phi in
  let fenv = get_fenv () in
  let t0 = Time_float.now () in
  (* the native question is not asked on a shape the solver may not return
     on (a quantifier binding a sequence), where no budget holds *)
  let native =
    if Z3i.may_not_return phi then "not asked (may not return)"
    else
      match
        Z3i.check_sat ~timeout:(Some budget) ~fresh_solver:true ~id:None fenv
          [ phi ]
      with
      | `Unsat -> "valid"
      | `Sat _ -> "invalid"
      | `Timeout -> "timeout"
      | `Unknown r -> "unknown (" ^ r ^ ")"
  in
  let t1 = Time_float.now () in
  let outcome =
    Z3i.prove_valid_by_seq_axioms ~timeout:budget ~id:None fenv question
  in
  let t2 = Time_float.now () in
  let secs a b = Time_float.Span.to_sec (Time_float.diff b a) in
  printf "FILE %s native=%s (%.2f s) fallback=%s (%.2f s)\n"
    (Filename.basename file) native (secs t0 t1) (str_of_outcome outcome)
    (secs t1 t2);
  Out_channel.flush stdout;
  match outcome with
  | Z3i.SeqAxProved when expects_sat file ->
      violation "%s: proved, but its assertions are satisfiable" file
  | _ -> ()

(* Defined functions over sequences ([Z3interface.seq_axiom_defined_functions],
   process-wide and only ever switched on, so this part runs last).  With the
   switch off a question reaching such a function is declined; with it on,
   the definitions are translated with the question and facts that follow
   from them are proved, while facts false on native sequences under the
   same definitions (an out-of-range read through a definition, a wrong
   length, a wrong value, a claim about an inner sequence that may be empty)
   are never proved: a proof of one would mean a translated definition says
   more than its original. *)
let defined_functions () =
  let def name params ret ~is_rec body =
    (Ident.Tvar name, (params, ret, body, is_rec, Formula.mk_true ()))
  in
  let sp = (Ident.Tvar "dfs_s", sq) and np = (Ident.Tvar "dfs_n", es) in
  let xp = (Ident.Tvar "dfs_x", es) in
  let var (x, srt) = Term.mk_var x srt in
  let call name params ret args =
    Term.mk_fvar_app (Ident.Tvar name) (List.map params ~f:snd) ret args
  in
  (* sum_first s n = if n <= 0 then 0 else sum_first s (n - 1) + s[n - 1] *)
  let sum_params = [ sp; np ] in
  let sum s' n' = call "dfs_sum_first" sum_params es [ s'; n' ] in
  let sum_def =
    def "dfs_sum_first" sum_params es ~is_rec:true
      (T_bool.ifte
         (Formula.leq (var np) (i 0))
         (i 0)
         (T_int.mk_add
            (sum (var sp) (T_int.mk_sub (var np) (i 1)))
            (nth (var sp) (T_int.mk_sub (var np) (i 1)))))
  in
  (* head s = s[0]; snoc s x = s ++ [x] (a sequence-valued result) *)
  let head s' = call "dfs_head" [ sp ] es [ s' ] in
  let head_def = def "dfs_head" [ sp ] es ~is_rec:false (nth (var sp) (i 0)) in
  let snoc s' x' = call "dfs_snoc" [ sp; xp ] sq [ s'; x' ] in
  let snoc_def =
    def "dfs_snoc" [ sp; xp ] sq ~is_rec:false (cat (var sp) (unit_ (var xp)))
  in
  (* over sequences of sequences: inner_len t j = len t[j] *)
  let ssq = T_seq.SSeq sq in
  let tp = (Ident.Tvar "dfs_t", ssq) and jp = (Ident.Tvar "dfs_j", es) in
  let inner_len t' j' = call "dfs_inner_len" [ tp; jp ] es [ t'; j' ] in
  let inner_def =
    def "dfs_inner_len" [ tp; jp ] es ~is_rec:false
      (len (T_seq.mk_nth sq (var tp) (var jp)))
  in
  let t = Term.mk_var (Ident.Tvar "t") ssq in
  let u = Term.mk_var (Ident.Tvar "u") sq in
  let j = v "j" in
  let dfenv =
    Map.Poly.of_alist_exn [ sum_def; head_def; snoc_def; inner_def ]
  in
  let one_step =
    Formula.mk_imply
      (Formula.geq n (i 1))
      (Formula.eq (sum s n)
         (T_int.mk_add (sum s (T_int.mk_sub n (i 1)))
            (nth s (T_int.mk_sub n (i 1)))))
  in
  (match prove ~fenv:dfenv one_step with
  | Z3i.SeqAxDeclined _ -> incr ok
  | o ->
      violation "switch off: a definition over sequences was not declined (%s)"
        (str_of_outcome o));
  Z3i.set_seq_axiom_defined_functions true;
  let fenv = dfenv in
  proves ~fenv "one unfolding of a recursive sum" one_step;
  proves ~fenv "the base of a recursive sum" (Formula.eq (sum s (i 0)) (i 0));
  proves ~fenv "a recursive sum over an extended sequence"
    (Formula.mk_imply
       (Formula.geq (len s) (i 1))
       (Formula.eq (sum (cat s (unit_ x)) (i 1)) (sum s (i 1))));
  proves ~fenv "the length of a sequence-valued definition"
    (Formula.eq (len (snoc s x)) (T_int.mk_add (len s) (i 1)));
  proves ~fenv "a non-recursive read through a definition"
    (Formula.mk_imply
       (Formula.geq (len s) (i 1))
       (Formula.eq (head (cat s (unit_ x))) (head s)));
  proves ~fenv "a definition over sequences of sequences"
    (Formula.mk_imply (range (i 0) j (T_seq.mk_len sq t))
       (Formula.eq (inner_len (T_seq.mk_concat sq t (T_seq.mk_unit sq u)) j)
          (inner_len t j)));
  refuses ~fenv "a recursive sum's wrong value"
    (Formula.eq (sum s (i 1)) (i 0));
  refuses ~fenv "an out-of-range read through a definition"
    (Formula.mk_imply (Formula.eq (len s) (i 0)) (Formula.eq (head s) (i 0)));
  refuses ~fenv "a sequence-valued definition's wrong length"
    (Formula.eq (len (snoc s x)) (len s));
  refuses ~fenv "an inner sequence that may be empty"
    (Formula.geq (inner_len t (i 0)) (i 1))

let name_scope_checks () =
  let check label holds =
    if holds then incr ok else violation "%s" label
  in
  let encode ?context ?sorts phi =
    match SeqAxiomEncoding.encode ?context ?sorts phi with
    | Ok result -> Some result
    | Error reason -> violation "name-scope encoding declined: %s" reason; None
  in
  let family0 phi =
    match encode phi with
    | Some (_, [ family ], _) -> Some family
    | _ -> violation "name-scope expected one sequence family"; None
  in
  let empty0 = empty in
  let law = Formula.eq (len empty0) (i 0) in
  (match family0 law with
   | Some family ->
       check "ordinary family retains its spelling"
         (Ident.tvar_equal family.len (Ident.Tvar "seqax!len!int#0"))
   | None -> ());
  let named = Ident.Tvar "seqax!len!int#0" in
  let free_call = Term.mk_fvar_app named [ sq ] es [ empty0 ] in
  let question = Formula.eq free_call (i 0) in
  check "native free function may disagree with sequence length"
    (match Z3i.check_sat ~timeout:(Some 2000) ~fresh_solver:true ~id:None
             fenv [ Formula.eq free_call (i 1) ] with
     | `Sat _ -> true | _ -> false);
  (match family0 question with
   | Some family -> check "generated length avoids input callable"
       (not (Ident.tvar_equal family.len named))
   | None -> ());
  check "sequence axioms do not prove an arbitrary function's value"
    (match Z3i.prove_valid_by_seq_axioms ~timeout:2000 ~id:None fenv question with
     | Z3i.SeqAxProved -> false | _ -> true);
  let hidden_sort = T_dt.SUS ("seqax!int#0", []) in
  let hidden_empty =
    Term.mk_fvar_app (Ident.Tvar "seqax!empty!int#0") [] hidden_sort []
  in
  let hidden_body = Term.mk_fvar_app named [ hidden_sort ] es [ hidden_empty ] in
  let defined = Ident.Tvar "seq_scope_defined" in
  let context = Map.Poly.singleton defined
      ([ (Ident.Tvar "seq_scope_argument", es) ], es, hidden_body, false,
       Formula.mk_true ()) in
  let application = Term.mk_fvar_app defined [ es ] es [ i 0 ] in
  let context_question = Formula.mk_and law (Formula.eq application (i 0)) in
  check "native defining body may disagree with the generated length"
    (match Z3i.check_sat ~timeout:(Some 2000) ~fresh_solver:true ~id:None
             context [ law; Formula.eq application (i 1) ] with
     | `Sat _ -> true | _ -> false);
  check "sequence axioms reserve names hidden in a defining body"
    (match Z3i.prove_valid_by_seq_axioms ~timeout:2000 ~id:None context
             context_question with
     | Z3i.SeqAxProved -> false | _ -> true);
  List.iter [ "len"; "nth"; "concat"; "unit"; "empty"; "extract"; "store" ]
    ~f:(fun op ->
      let name = Ident.Tvar ("seqax!" ^ op ^ "!int#0") in
      let reserved = Formula.eq (Term.mk_var name es) (i 1) in
      match encode ~context:[ reserved ] law with
      | Some (_, [ family ], _) ->
          check ("family avoids context name for " ^ op)
            (not (Ident.tvar_equal family.len named))
      | _ -> violation "context name %s did not produce one family" op);
  let occupied_sort = T_dt.SUS ("seqax!int#0", []) in
  let user = Term.mk_var (Ident.Tvar "user_seqax_sort") occupied_sort in
  (match encode (Formula.mk_and law (Formula.eq user user)) with
   | Some (_, [ family ], _) ->
       check "generated sequence sort avoids input sort"
         (not (Poly.equal family.seq_sort occupied_sort))
   | _ -> violation "sort collision did not produce one family");
  (match encode ~sorts:[ occupied_sort ] law with
   | Some (_, [ family ], _) ->
       check "generated sequence sort avoids context-only sort"
         (not (Poly.equal family.seq_sort occupied_sort))
   | _ -> violation "context sort collision did not produce one family");
  let record name field_sort =
    Datatype.add_cons
      (Datatype.make name [ Datatype.mk_dt name [] ] Datatype.FDt)
      (Datatype.mk_cons ("make_" ^ name)
         ~sels:[ Datatype.mk_sel ("field_" ^ name) field_sort ])
  in
  let source = record "SeqScope" sq in
  let occupied = record "SeqScope#seqax" es in
  let source_value = Term.mk_var (Ident.Tvar "source_record") (T_dt.SDT source) in
  let occupied_value = Term.mk_var (Ident.Tvar "occupied_record") (T_dt.SDT occupied) in
  let dt_question = Formula.mk_and (Formula.eq source_value source_value)
      (Formula.eq occupied_value occupied_value) in
  (match encode dt_question with
   | Some (_, _, [ copy ]) ->
       check "copied datatype avoids input datatype"
         (not (String.equal (Datatype.name_of copy) (Datatype.name_of occupied)))
   | _ -> violation "datatype collision did not produce one copy");
  (match encode ~sorts:[ T_dt.SDT occupied ] (Formula.eq source_value source_value) with
   | Some (_, _, [ copy ]) ->
       check "copied datatype avoids context-only datatype"
         (not (String.equal (Datatype.name_of copy) (Datatype.name_of occupied)))
   | _ -> violation "context datatype collision did not produce one copy");
  (match encode (Formula.eq source_value source_value) with
   | Some (_, _, [ copy ]) ->
       check "ordinary copied datatype retains its spelling"
         (String.equal (Datatype.name_of copy) "SeqScope#seqax")
   | _ -> violation "ordinary datatype did not produce one copy");
  let a_name = "SeqScopeA" and b_name = "SeqScopeB" in
  let a_group : Datatype.dt =
    { name = a_name; params = [];
      conses = [ Datatype.mk_cons "scope_mkA"
          ~sels:[ Datatype.mk_sel "scope_contents" sq;
                  Datatype.mk_insel "scope_tail" b_name [] ] ] }
  in
  let b_group : Datatype.dt =
    { name = b_name; params = [];
      conses = [ Datatype.mk_cons "scope_nilB";
                 Datatype.mk_cons "scope_mkB"
                   ~sels:[ Datatype.mk_insel "scope_parent" a_name [] ] ] }
  in
  let group = [ a_group; b_group ] in
  let a_type = Datatype.make a_name group Datatype.FDt in
  let b_type = Datatype.make b_name group Datatype.FDt in
  let constructor = T_dt.mk_cons a_type "scope_mkA"
      [ empty0; T_dt.mk_cons b_type "scope_nilB" [] ] in
  let group_law = Formula.eq (len (T_dt.mk_sel a_type "scope_contents" constructor)) (i 0) in
  (match encode group_law with
   | Some (translated, _, copies) ->
       check "mutual datatype root views share one copied group"
         (match copies with
          | [] -> false
          | first :: rest -> List.for_all rest ~f:(fun copy ->
              Poly.equal (Datatype.dts_of copy) (Datatype.dts_of first)));
       let constructor_terms =
         Set.Poly.union_list (List.map (Set.to_list (Formula.terms_of translated))
           ~f:(Term.filtered_terms_of ~f:T_dt.is_cons))
       in
       check "mutual datatype constructor arguments keep copied field sorts"
         (not (Set.is_empty constructor_terms)
          && Set.for_all constructor_terms ~f:(function
              | Term.FunApp (T_dt.DTCons (name, _, dt), args, _) ->
                  Poly.equal (List.map args ~f:Term.sort_of)
                    (Datatype.sorts_of_cons_name dt name)
              | _ -> false))
   | None -> ());
  check "native mutual datatype sequence-field law is valid"
    (match Z3i.check_sat ~timeout:(Some 2000) ~fresh_solver:true ~id:None
             fenv [ Formula.negate group_law ] with
     | `Unsat -> true | _ -> false);
  check "sequence axioms retain mutual datatype root identity"
    (match Z3i.prove_valid_by_seq_axioms ~timeout:2000 ~id:None fenv group_law with
     | Z3i.SeqAxProved -> true | _ -> false);
  let partial_a = "SeqPartialA" and partial_b = "SeqPartialB" in
  let group : Datatype.dt list =
    [ { name = partial_a; params = [];
        conses = [ Datatype.mk_cons "partial_mkA"
            ~sels:[ Datatype.mk_sel "partial_contents" sq;
                    Datatype.mk_insel "partial_tail" partial_b [] ] ] };
      { name = partial_b; params = [];
        conses = [ Datatype.mk_cons "partial_nilB" ] } ]
  in
  let a_type = Datatype.make partial_a group Datatype.FDt in
  let b_type = Datatype.make partial_b group Datatype.FDt in
  let b_sort = T_dt.SDT b_type in
  List.iter
    [ ("sibling", b_sort); ("array sibling", T_array.SArray (es, b_sort));
      ("tuple sibling", T_tuple.STuple [ b_sort; es ]) ]
    ~f:(fun (label, s) -> check ("sequence-bearing group reaches " ^ label)
        (SeqAxiomEncoding.mentions_seq_sort s));
  let constructor = T_dt.mk_cons a_type "partial_mkA"
      [ empty0; T_dt.mk_cons b_type "partial_nilB" [] ] in
  let partial_law = Formula.eq
      (len (T_dt.mk_sel a_type "partial_contents" constructor)) (i 0) in
  (match encode partial_law with
   | Some (translated, _, _) ->
       let constructors = Set.Poly.union_list
           (List.map (Set.to_list (Formula.terms_of translated))
             ~f:(Term.filtered_terms_of ~f:T_dt.is_cons)) in
       check "one-way datatype group retains constructor field sorts"
         (not (Set.is_empty constructors)
          && Set.for_all constructors ~f:(function
              | Term.FunApp (T_dt.DTCons (name, _, dt), args, _) ->
                  Poly.equal (List.map args ~f:Term.sort_of)
                    (Datatype.sorts_of_cons_name dt name)
              | _ -> false))
   | None -> ());
  check "native one-way datatype sequence-field law is valid"
    (match Z3i.check_sat ~timeout:(Some 2000) ~fresh_solver:true ~id:None
             fenv [ Formula.negate partial_law ] with
     | `Unsat -> true | _ -> false);
  check "sequence axioms retain one-way datatype group identity"
    (match Z3i.prove_valid_by_seq_axioms ~timeout:2000 ~id:None fenv partial_law with
     | Z3i.SeqAxProved -> true | _ -> false)

(* Extensionality ([Z3interface.seq_axiom_extensionality], process-wide and
   only ever switched on, so this part runs after everything that reads the
   axioms without it).  Off, the copy cannot conclude that two sequences are
   equal from their lengths and reads; on, it can, and equalities false on
   native sequences (equal length alone, agreement on a prefix only, a
   one-element difference) are still never proved. *)
let extensionality () =
  let pointwise_eq a' b' =
    Formula.and_of
      [
        Formula.eq (len a') (len b');
        fa kb (Formula.mk_imply (range (i 0) k (len a')) (Formula.eq (nth a' k) (nth b' k)));
      ]
  in
  let ext_law = Formula.mk_imply (pointwise_eq a b) (Formula.eq a b) in
  let prefix_of_cat = Formula.eq (extract (cat a b) (i 0) (len a)) a in
  (match prove ext_law with
  | Z3i.SeqAxProved ->
      violation "switch off: extensionality was proved without its axiom"
  | _ -> incr ok);
  Z3i.set_seq_axiom_extensionality true;
  proves "extensionality from lengths and reads" ext_law;
  proves "the prefix extracted from a concatenation is its left operand"
    prefix_of_cat;
  proves "a store of the element already there changes nothing"
    (Formula.mk_imply (range (i 0) o (len s)) (Formula.eq (store s o (nth s o)) s));
  refuses "equal length alone" (Formula.mk_imply (Formula.eq (len a) (len b)) (Formula.eq a b));
  refuses "agreement on the first element only"
    (Formula.mk_imply
       (Formula.and_of
          [ Formula.eq (len a) (len b); Formula.geq (len a) (i 1); Formula.eq (nth a (i 0)) (nth b (i 0)) ])
       (Formula.eq a b));
  refuses "a store of another element"
    (Formula.mk_imply
       (Formula.and_of [ range (i 0) o (len s); Formula.neq x (nth s o) ])
       (Formula.eq (store s o x) s))

let () =
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--extensionality-only")
  then (
    extensionality ();
    printf "%d ok, %d violations, %d undecided\n" !ok !bad !undecided;
    exit (if !bad > 0 then 1 else 0))

let () =
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--defined-functions-only")
  then (
    defined_functions ();
    printf "%d ok, %d violations, %d undecided\n" !ok !bad !undecided;
    exit (if !bad > 0 then 1 else 0))

let () =
  if Array.exists (Sys.get_argv ()) ~f:(String.equal "--name-scope-only") then (
    name_scope_checks ();
    printf "%d ok, %d violations, %d undecided\n" !ok !bad !undecided;
    exit (if !bad > 0 then 1 else 0))

let () =
  match List.tl_exn (Array.to_list (Sys.get_argv ())) with
  | [] ->
      name_scope_checks ();
      laws ();
      non_laws ();
      contract ();
      defined_functions ();
      extensionality ();
      printf "%d ok, %d violations, %d undecided\n" !ok !bad !undecided;
      if !bad > 0 then exit 1
  | files ->
      List.iter files ~f:(fun f ->
          try run_file f
          with exn_ when not (Common.Timer.is_async exn_) ->
            printf "FILE %s error: %s\n" (Filename.basename f)
              (Exn.to_string exn_));
      printf "%d ok, %d violations, %d undecided\nDONE\n" !ok !bad !undecided;
      if !bad > 0 then exit 1
