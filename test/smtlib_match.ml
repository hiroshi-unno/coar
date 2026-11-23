(* The SMT-LIB2 reader reads a [match] term (SMT-LIB 2.6, section 3.6.1) as
   the testers and selectors it abbreviates, with first-match semantics.

   Random matches over two small datatypes -- in term position with an integer
   result and in formula position with a Boolean one, over a variable or a
   compound scrutinee, with constructor, variable and wildcard patterns,
   repeated and unreachable cases, pattern variables that shadow an outer one
   and matches nested in a case body -- are each compared with a reference
   written by this test with [ite], testers and selectors, following the
   standard's rule independently of the reader.  Each file states that the
   two differ; it must be [unsat] both as the z3 binary reads the file and as
   this tree reads it (the formula handed to Z3 through the solver interface).
   A mutant reference that applies the LAST matching case instead of the first
   must get the same verdict from both, and must be [sat] for some instances,
   so the comparison can fail.

   Then every malformed or non-exhaustive form is refused with
   [Common.Refusal.Refused], never another exception, and z3 or cvc5 rejects
   it too.  Needs [z3] on PATH and [./cvc5]; run from the repository root. *)
open Core
open Ast.LogicOld

let ok = ref 0
let bad = ref 0

let check label cond =
  if cond then incr ok
  else (
    incr bad;
    printf "FAIL %s\n%!" label)

let initial_dtenv = get_dtenv ()
let initial_fenv = get_fenv ()

module Solver = Z3Smt.Solver.Make (struct
  let config = Z3Smt.Config.{ verbose = false }
end)

let header =
  "(set-logic ALL)\n\
   (declare-datatypes ((Lst 0) (Sh 0)) (((nil) (cons (hd Int) (tl Lst)))\n\
  \  ((pt) (circ (rad Int)) (rect (wd Int) (ht Int)))))\n\
   (declare-const s Lst)\n\
   (declare-const u Lst)\n\
   (declare-const g Sh)\n\
   (declare-const x Int)\n\
   (declare-const b Bool)\n"

(* the tree's reading of a file: its assertions, solved together *)
let tree_verdict text =
  set_dtenv initial_dtenv;
  set_fenv initial_fenv;
  let phis, _ =
    SMT.Smtlib2.from_string ~print:(fun _ -> ()) ~inline:true
      ~decl_reading:SMT.Problem.Uninterpreted text
  in
  match Solver.solve (Formula.and_of phis) with
  | Ok (SMT.Problem.Sat _) -> `Sat
  | Ok SMT.Problem.Unsat -> `Unsat
  | _ -> `Unknown

let scratch = Filename_unix.temp_file "smtlib_match" ".smt2"

let z3_verdict text =
  Out_channel.write_all scratch ~data:text;
  let ic = Core_unix.open_process_in ("z3 -T:20 " ^ Filename.quote scratch) in
  let out = In_channel.input_all ic in
  ignore (Core_unix.close_process_in ic);
  match String.strip out with
  | "sat" -> `Sat
  | "unsat" -> `Unsat
  | _ -> `Unknown

let str_of = function `Sat -> "sat" | `Unsat -> "unsat" | `Unknown -> "unknown"

(* --- a random match ----------------------------------------------------- *)

type pattern =
  | Cons of string * string list  (** constructor, fields ("_" binds nothing) *)
  | Var of string
  | Wild

type dt = { conses : (string * string list * string list) list }
(* constructor, its selectors, the sort of each field ("Int" or a datatype) *)

let lst =
  { conses = [ ("nil", [], []); ("cons", [ "hd"; "tl" ], [ "Int"; "Lst" ]) ] }

let sh =
  {
    conses =
      [
        ("pt", [], []);
        ("circ", [ "rad" ], [ "Int" ]);
        ("rect", [ "wd"; "ht" ], [ "Int"; "Int" ]);
      ];
  }

let pick l = List.nth_exn l (Random.int (List.length l))

(* field names: fresh ones, the outer [x] (shadowing) and the wildcard *)
let field_name i = pick [ sprintf "f%d" i; sprintf "f%d" i; "x"; "_" ]

let random_pattern dt i =
  match Random.int 10 with
  | 0 -> Wild
  | 1 -> Var (pick [ "v"; "x" ])
  | _ ->
      let c, sels, _ = pick dt.conses in
      (* the shadowing name at most once: a repeated pattern variable is
         refused, which the hand cases check *)
      let fs = List.mapi sels ~f:(fun j _ -> field_name ((10 * i) + j)) in
      let fs =
        List.mapi fs ~f:(fun j f ->
            if String.equal f "x" && j > 0
               && List.mem (List.take fs j) "x" ~equal:String.equal
            then sprintf "f%d" ((10 * i) + j)
            else f)
      in
      Cons (c, fs)

let pattern_text = function
  | Wild -> "_"
  | Var v -> v
  | Cons (c, []) -> c
  | Cons (c, fs) -> sprintf "(%s %s)" c (String.concat ~sep:" " fs)

(* the integer-sorted names a body may read under a pattern, and the list-sorted
   ones it may match on *)
let names_in dt = function
  | Wild -> ([ "x" ], [])
  | Var v ->
      (* a variable named [x] shadows the outer integer [x] with the scrutinee *)
      ( (if String.equal v "x" then [ "1" ] else [ "x" ]),
        if phys_equal dt lst then [ v ] else [] )
  | Cons (c, fs) ->
      let _, _, sorts = List.find_exn dt.conses ~f:(fun (c', _, _) -> String.equal c c') in
      let named sort =
        List.filter_map (List.zip_exn fs sorts) ~f:(fun (f, s) ->
            if String.equal s sort && not (String.equal f "_") then Some f else None)
      in
      let ints = named "Int" and lists = named "Lst" in
      let ints =
        if List.mem fs "x" ~equal:String.equal then ints else "x" :: ints
      in
      let ints = List.dedup_and_sort ints ~compare:String.compare in
      ((if List.is_empty ints then [ "1" ] else ints), lists)

let rec int_body depth (ints, lists) =
  match Random.int (if depth > 0 && not (List.is_empty lists) then 5 else 4) with
  | 0 -> string_of_int (Random.int 7 - 3)
  | 1 -> pick ints
  | 2 -> sprintf "(+ %s %d)" (pick ints) (Random.int 5)
  | 3 -> sprintf "(* 2 %s)" (pick ints)
  | _ ->
      (* a match nested in the body, on a list-sorted pattern variable *)
      let l = pick lists in
      sprintf "(match %s ((nil %s) ((cons hh tt) (+ hh %s))))" l
        (int_body 0 (ints, []))
        (int_body 0 (ints, []))

(* the reference for a nested body is the body itself: both readers already
   agree on it once the outer match is right, and the generator's own nested
   match is also checked by the outer comparison *)

let random_cases dt =
  let n = 1 + Random.int 4 in
  let pats = List.init n ~f:(random_pattern dt) in
  (* exhaustive: append a default when the constructors are not all covered
     before the first catch-all *)
  let rec covered seen = function
    | [] -> List.for_all dt.conses ~f:(fun (c, _, _) -> List.mem seen c ~equal:String.equal)
    | (Wild | Var _) :: _ -> true
    | Cons (c, _) :: rest -> covered (c :: seen) rest
  in
  if covered [] pats then pats
  else pats @ [ pick [ Wild; Var "v"; Var "w" ] ]

(* the reference: the standard's first-match rule, written as an [ite] chain
   over the scrutinee text [st]; [order] is [List.rev] for the mutant *)
let reference dt ~order ~bool_result cases st =
  let selectors c = let _, sels, _ = List.find_exn dt.conses ~f:(fun (c', _, _) -> String.equal c c') in sels in
  let bind pattern body =
    match pattern with
    | Wild -> body
    | Var v -> sprintf "(let ((%s %s)) %s)" v st body
    | Cons (_, []) -> body
    | Cons (c, fs) ->
        let bs =
          List.filter_map (List.zip_exn fs (selectors c)) ~f:(fun (f, sel) ->
              if String.equal f "_" then None else Some (sprintf "(%s (%s %s))" f sel st))
        in
        if List.is_empty bs then body
        else sprintf "(let (%s) %s)" (String.concat ~sep:" " bs) body
  in
  let test = function
    | Wild | Var _ -> None
    | Cons (c, _) -> Some (sprintf "((_ is %s) %s)" c st)
  in
  (* the chain's last else is never reached: the cases are exhaustive *)
  let default = if bool_result then "false" else "0" in
  List.fold_right (order cases) ~init:default ~f:(fun (p, body) acc ->
      match test p with
      | None -> bind p body
      | Some t -> sprintf "(ite %s %s %s)" t (bind p body) acc)

let random_instance i =
  let dt = if Random.bool () then lst else sh in
  let bool_result = Random.bool () in
  let pats = random_cases dt in
  let cases =
    List.map pats ~f:(fun p ->
        let body = int_body 1 (names_in dt p) in
        let body = if bool_result then sprintf "(> %s %d)" body (Random.int 3) else body in
        (p, body))
  in
  let st =
    if phys_equal dt lst then pick [ "s"; "s"; "(cons x s)"; "(ite b s u)"; "(tl s)" ]
    else pick [ "g"; "g"; "(ite b g (circ x))"; "(rect x 1)" ]
  in
  let m =
    sprintf "(match %s (%s))" st
      (String.concat ~sep:" "
         (List.map cases ~f:(fun (p, body) -> sprintf "(%s %s)" (pattern_text p) body)))
  in
  let file r =
    header
    ^ (if bool_result then sprintf "(assert (xor %s %s))\n" m r
       else sprintf "(assert (not (= %s %s)))\n" m r)
    ^ "(check-sat)\n"
  in
  let label = sprintf "random %d: %s" i m in
  let good = file (reference dt ~order:Fn.id ~bool_result cases st) in
  let z = z3_verdict good and t = tree_verdict good in
  check (label ^ sprintf " z3=%s" (str_of z)) Poly.(z = `Unsat);
  check (label ^ sprintf " tree=%s" (str_of t)) Poly.(t = `Unsat);
  let mutant = file (reference dt ~order:List.rev ~bool_result cases st) in
  let zm = z3_verdict mutant and tm = tree_verdict mutant in
  check
    (label ^ sprintf " mutant z3=%s tree=%s" (str_of zm) (str_of tm))
    (Poly.(zm = tm) && Poly.(zm <> `Unknown));
  Poly.(zm = `Sat)

(* --- hand cases --------------------------------------------------------- *)

let hand label text expected =
  let z = z3_verdict text and t = tree_verdict text in
  check
    (sprintf "%s: expected %s, z3=%s tree=%s" label (str_of expected) (str_of z) (str_of t))
    Poly.(z = expected && t = expected)

let solver_out solver text =
  Out_channel.write_all scratch ~data:text;
  let ic =
    Core_unix.open_process_in
      (solver ^ " " ^ Filename.quote scratch ^ " 2>&1")
  in
  let out = In_channel.input_all ic in
  ignore (Core_unix.close_process_in ic);
  out

let z3_out = solver_out "z3 -T:20"

let refused label body =
  let text = header ^ body ^ "(check-sat)\n" in
  let outcome =
    match tree_verdict text with
    | exception Common.Refusal.Refused msg -> `Refused msg
    | exception exn -> `Raised (Exn.to_string exn)
    | _ -> `Read
  in
  (match outcome with
  | `Refused msg -> printf "REFUSED %s: %s\n" label msg
  | `Raised e -> printf "RAISED %s: %s\n" label e
  | `Read -> printf "READ %s\n" label);
  check (label ^ " is refused") (match outcome with `Refused _ -> true | _ -> false);
  (* each is rejected by z3 or by cvc5: the constructor named alone is read
     by z3 as a variable pattern that shadows it, which cvc5 refuses, so the
     reader refuses the ambiguity rather than pick one *)
  let z3_error = String.is_substring (z3_out text) ~substring:"error" in
  let cvc5_error =
    String.is_substring (solver_out "./cvc5" text) ~substring:"error"
  in
  printf "  z3 %s, cvc5 %s\n" (if z3_error then "error" else "accepts")
    (if cvc5_error then "error" else "accepts");
  check (label ^ " is an error to z3 or cvc5") (z3_error || cvc5_error)


let () =
  Random.init 4242;
  let n = 240 in
  let caught = ref 0 in
  for i = 1 to n do
    if random_instance i then incr caught
  done;
  printf "random instances: %d, mutants refuted by both readers: %d\n" n !caught;
  check "some last-match mutant differs" (!caught > 0);
  (* a recursive definition by match, and a parametric datatype *)
  hand "define-fun-rec over a match"
    "(set-logic ALL)\n\
     (declare-datatypes ((Lst 0)) (((nil) (cons (hd Int) (tl Lst)))))\n\
     (define-fun-rec len ((l Lst)) Int (match l ((nil 0) ((cons h t) (+ 1 (len t))))))\n\
     (assert (not (= (len (cons 4 (cons 5 nil))) 2)))\n\
     (check-sat)\n"
    `Unsat;
  hand "parametric datatype"
    "(set-logic ALL)\n\
     (declare-datatypes ((L 1)) ((par (T) ((n) (c (h T) (t (L T)))))))\n\
     (declare-const l (L Int))\n\
     (assert (= l (c 3 (as n (L Int)))))\n\
     (assert (not (= (match l ((n 0) ((c a r) a))) 3)))\n\
     (check-sat)\n"
    `Unsat;
  hand "variable pattern before a constructor"
    (header ^ "(assert (match s ((y (= y nil)) ((cons a r) false))))\n(assert (not (= s nil)))\n(check-sat)\n")
    `Unsat;
  hand "match shadowing a bound variable"
    (header
   ^ "(assert (forall ((h Int)) (= (match (cons h nil) (((cons h t) (+ h 1)) (nil 0))) (+ h 1))))\n\
      (assert (not (= x x)))\n(check-sat)\n")
    `Unsat;
  (* a recursive definition by match reaches the totality certificate of the
     known-function context as the testers and selectors it abbreviates *)
  let total label defs expected =
    let text =
      "(set-logic HORN)\n(declare-sort X 0)\n\
       (declare-datatypes ((List 1)) ((par (T) ((nil) (cons (hd T) (tl (List T)))))))\n"
      ^ defs
      ^ "(declare-fun p ((List X)) Bool)\n\
         (assert (forall ((l (List X))) (p l)))\n(check-sat)\n"
    in
    Out_channel.write_all scratch ~data:text;
    set_dtenv initial_dtenv;
    set_fenv initial_fenv;
    let fenv =
      PCSP.Problem.fenv_of
        (PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true scratch)
    in
    let answer = Z3Smt.Z3interface.has_total_defining_context ~id:None fenv in
    check
      (sprintf "%s: expected %b, got %b" label expected answer)
      (Bool.equal answer expected)
  in
  total "structural length by match admitted"
    "(define-fun-rec len ((x (List X))) Int (match x ((nil 0) ((cons h t) (+ 1 (len t))))))\n"
    true;
  total "two deep by nested match admitted"
    "(define-fun-rec half ((x (List X))) Int (match x ((nil 0) ((cons h t) (match t ((nil 0) ((cons h2 t2) (+ 1 (half t2)))))))))\n"
    true;
  total "recursion on the whole list by match refused"
    "(define-fun-rec len ((x (List X))) Int (match x ((nil 0) ((cons h t) (+ 1 (len x))))))\n"
    false;
  let atom_scope_header =
    "(set-logic ALL)\n\
     (declare-datatypes ((D 0) (E 0)) (((c)) ((e))))\n\
     (declare-const d D)\n"
  in
  hand "nullary constructor does not bind the case body"
    (atom_scope_header
   ^ "(assert (let ((c 2)) (let ((c 7)) (= (match d ((c c))) 7))))\n\
      (check-sat)\n")
    `Sat;
  hand "nullary constructor keeps the inner Boolean binding"
    (atom_scope_header
   ^ "(assert (let ((c false)) (let ((c true)) (match d ((c c))))))\n\
      (check-sat)\n")
    `Sat;
  hand "renamed outer binding remains distinct from a nullary constructor"
    (atom_scope_header
   ^ "(assert (let ((c 2)) (let ((c 7)) (not (= (match d ((c c))) 7)))))\n\
      (check-sat)\n")
    `Unsat;
  hand "constructor of another datatype remains a variable pattern"
    (atom_scope_header
   ^ "(assert (let ((e 2)) (let ((e 7)) (= (match d ((e e))) d))))\n\
      (check-sat)\n")
    `Sat;
  hand "quantifier shadowing keeps constructor-case free occurrences"
    (atom_scope_header
   ^ "(assert (forall ((c Int)) (forall ((c Int)) (= (match d ((c c))) c))))\n\
      (check-sat)\n")
    `Sat;
  hand "lambda shadowing keeps constructor-case free occurrences"
    (atom_scope_header
   ^ "(assert (= (select (lambda ((c Int)) (let ((c 7)) (match d ((c c))))) 0) \
      7))\n\
      (check-sat)\n")
    `Sat;
  hand "pattern-bound scrutinee keeps its fresh datatype rank"
    (atom_scope_header
   ^ "(declare-datatypes ((Outer 0)) (((wrap (inside D)))))\n\
      (assert (= (match (wrap d) (((wrap d) (let ((c 2)) (let ((c 7)) (match d \
      ((c c)))))))) 7))\n\
      (check-sat)\n")
    `Sat;
  let unresolved_scope =
    atom_scope_header
    ^ "(define-fun identity ((a D)) D a)\n\
       (assert (let ((c 2)) (let ((c 7)) (= (match (identity d) ((c c))) 7))))\n\
       (check-sat)\n"
  in
  check "unknown source rank collision is a valid input to z3"
    Poly.(z3_verdict unresolved_scope = `Sat);
  (match tree_verdict unresolved_scope with
  | exception Common.Refusal.Refused msg ->
      check "unknown source rank collision has a named scope refusal"
        (String.is_substring msg
           ~substring:"cannot resolve a shadowed atom pattern's datatype")
  | _ -> check "unknown source rank collision is refused" false);
  hand "compound scrutinee keeps its inferred datatype rank"
    (header
   ^ "(assert (= g (rect 3 7)))\n\
      (assert (not (= (match (ite b (rect 3 7) g) (((rect a z) (- a z)) (other \
      0))) (- 3 7))))\n\
      (check-sat)\n")
    `Unsat;
  hand "sole constructor without selectors keeps its datatype rank"
    "(set-logic ALL)\n\
     (declare-datatypes ((Only 1)) ((par (T) ((only)))))\n\
     (declare-const o (Only Int))\n\
     (assert (not (= (match o ((only 7))) 7)))\n\
     (check-sat)\n"
    `Unsat;
  refused "Boolean scrutinee with a sole constructor"
    "(declare-datatypes ((One 0)) (((one))))\n\
     (assert (= (match true ((one 1))) 1))\n";
  refused "numeric scrutinee with a sole constructor"
    "(declare-datatypes ((One 0)) (((one))))\n\
     (assert (= (match 1 ((one 1))) 1))\n";
  refused "non-datatype default-only term"
    "(assert (= (match 1 ((value value))) 1))\n";
  refused "non-datatype default-only formula"
    "(assert (match true ((value value))))\n";
  refused "non-exhaustive" "(assert (match s (((cons a r) (> a 0)))))\n";
  refused "nested pattern" "(assert (match s ((nil true) ((cons a (cons c r)) true))))\n";
  refused "repeated variable" "(assert (match s ((nil true) ((cons a a) true))))\n";
  refused "wrong field count" "(assert (match s ((nil true) ((cons a) true))))\n";
  refused "constructor of another datatype"
    "(assert (match s ((nil true) ((circ a) true) (y true))))\n";
  refused "constructor with fields as an atom" "(assert (match s ((nil true) (cons true))))\n";
  Sys_unix.remove scratch;
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
