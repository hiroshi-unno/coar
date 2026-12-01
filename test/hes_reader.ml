(* Two contracts of the [.hes] reader.

   Integer division.  [/], [div], [%] and [mod] are SMT-LIB's Euclidean pair:
   the remainder is never negative and [a = b * (a div b) + a mod b].  The
   other rounding modes have spellings of their own ([tdiv]/[rem] truncated,
   [fdiv]/[frem] flooring, [cdiv]/[crem] ceiling, [ediv]/[erem] Euclidean),
   and the term printer writes each mode in its own spelling, so a printed
   division reads back as the same operation.  Checked: the mode each spelling
   reads as; the printed form of every mode reads back as that mode; and, by
   Z3, that what [/] and [%] read as satisfies the Euclidean equations at
   negative operands.

   Bare nullary application.  A predicate declared without parameters may be
   applied as [P ()], as the bare [P] or as [(P )], and the three give the
   same problem; a parenthesised term [(x) > 0] still reads; an identifier
   bound as a variable is a variable even where a nullary predicate has its
   name, and in formula position it is refused rather than read as the
   predicate; a bare name that is no nullary predicate, a term in formula
   position and a formula in term position are refused.

   Names.  A predicate defined twice, two parameters of one name and a
   binder named like a datatype constructor are refused.

   Arrays.  [D ->> E] is the array sort, right-associative; [a[i]],
   [store a i v] and [const v] read as the array read, write and constant;
   a read of a Boolean array in formula position is that read equal to
   [true]; the printed form of each reads back as the same problem; and an
   array of integers in formula position or a write with two arguments is
   refused.  A function declared by [declare-forall-fun] gives the problem
   with it passed to every predicate and closed by [forall] in the query,
   and a declared name used twice is refused.  A law written after the
   declared functions ([:law phi]) is a premise of the query and of every
   body, the laws of several declarations conjoined in file order; a law
   that applies a predicate or has a free variable other than a declared
   function, and a keyword other than [:law], are refused.

   Bit-vectors.  Every [T_bv] symbol the term printer writes, with its width
   and signedness, reads back as itself, means what it says (by Z3), and a
   width mismatch is refused (see [bitvectors]).

   Exit status 1 on any violation. *)

open Core
open Ast
open Ast.LogicOld

let failures = ref 0
let checks = ref 0

let check name ok detail =
  incr checks;
  if ok then printf "ok    %s\n" name
  else (
    incr failures;
    printf "FAIL  %s: %s\n" name detail)

let quiet _ = ()
let read s = MuCLP.Util.from_string ~print:quiet s
let printed p = MuCLP.Problem.str_of p

(* every integer division and remainder symbol of a formula, in order *)
let div_modes phi =
  let acc = ref [] in
  let rec term t =
    match t with
    | Term.Var _ -> ()
    | Term.FunApp (sym, args, _) ->
        (match sym with
        | T_int.Div m -> acc := (`Div, m) :: !acc
        | T_int.Rem m -> acc := (`Rem, m) :: !acc
        | T_num.NDiv (_, m) -> acc := (`Div, m) :: !acc
        | T_num.NRem (_, m) -> acc := (`Rem, m) :: !acc
        | _ -> ());
        List.iter args ~f:term
    | _ -> ()
  in
  Formula.iter_atom phi ~f:(function
    | Atom.App (_, args, _) -> List.iter args ~f:term
    | _ -> ());
  List.rev !acc

let str_mode = function
  | Value.Euclidean -> "Euclidean"
  | Value.Truncated -> "Truncated"
  | Value.Flooring -> "Flooring"
  | Value.Ceiling -> "Ceiling"

let modes_of_problem (p : MuCLP.Problem.t) =
  List.concat_map p.preds ~f:(fun pred -> div_modes pred.body)

let one_mode src =
  match read src with
  | Error e -> Error (Error.to_string_hum e)
  | Ok p -> (
      match modes_of_problem p with
      | [ (_, m) ] -> Ok (m, p)
      | l -> Error (sprintf "%d division symbols" (List.length l)))

let spelling_cases =
  [
    ("/", `Div, Value.Euclidean);
    ("div", `Div, Value.Euclidean);
    ("ediv", `Div, Value.Euclidean);
    ("%", `Rem, Value.Euclidean);
    ("mod", `Rem, Value.Euclidean);
    ("erem", `Rem, Value.Euclidean);
    ("tdiv", `Div, Value.Truncated);
    ("rem", `Rem, Value.Truncated);
    ("trem", `Rem, Value.Truncated);
    ("fdiv", `Div, Value.Flooring);
    ("frem", `Rem, Value.Flooring);
    ("cdiv", `Div, Value.Ceiling);
    ("crem", `Rem, Value.Ceiling);
  ]

let division () =
  List.iter spelling_cases ~f:(fun (op, kind, mode) ->
      let src = sprintf "P 0 where P (x:int): bool =mu x %s 2 = 1;" op in
      match read src with
      | Error e -> check (sprintf "reads %s" op) false (Error.to_string_hum e)
      | Ok p -> (
          match modes_of_problem p with
          | [ (k, m) ] ->
              check
                (sprintf "%s reads as %s" op (str_mode mode))
                (Poly.equal k kind && Poly.equal m mode)
                (str_mode m);
              (* the printed form names the mode, and reads back as it *)
              let s = printed p in
              (match read s with
              | Error e ->
                  check (sprintf "%s printed reads back" op) false
                    (Error.to_string_hum e)
              | Ok p' ->
                  check
                    (sprintf "%s printed as %S reads back as %s" op s
                       (str_mode mode))
                    (match modes_of_problem p' with
                    | [ (k', m') ] -> Poly.equal k' kind && Poly.equal m' mode
                    | _ -> false)
                    s)
          | l ->
              check (sprintf "reads %s" op) false
                (sprintf "%d division symbols" (List.length l))));
  (* every mode a frontend may build, printed and read back *)
  List.iter Value.[ Euclidean; Truncated; Flooring; Ceiling ] ~f:(fun mode ->
      List.iter [ `Div; `Rem ] ~f:(fun kind ->
          let x = Term.mk_var (Ident.Tvar "x") T_int.SInt in
          let t =
            match kind with
            | `Div -> T_int.mk_div mode x (T_int.from_int 2)
            | `Rem -> T_int.mk_rem mode x (T_int.from_int 2)
          in
          let body = Formula.eq t (T_int.from_int 1) in
          let p =
            MuCLP.Problem.make
              [ MuCLP.Pred.make Predicate.Mu (Ident.Pvar "P")
                  [ (Ident.Tvar "x", T_int.SInt) ] body ]
              (Formula.mk_atom
                 (Atom.mk_pvar_app (Ident.Pvar "P") [ T_int.SInt ]
                    [ T_int.from_int 0 ]))
          in
          let s = printed p in
          let name =
            sprintf "%s %s printed as %S reads back as itself"
              (match kind with `Div -> "div" | `Rem -> "rem")
              (str_mode mode) s
          in
          match one_mode s with
          | Error e -> check name false e
          | Ok (m, _) -> check name (Poly.equal m mode) (str_mode m)));
  (* what [/] and [%] read as, asked of Z3 at negative operands: the
     Euclidean values (-7 div 2 = -4, -7 mod 2 = 1, 7 div -2 = -3,
     7 mod -2 = 1), and not the truncated ones *)
  let z3_valid name src expect =
    match read src with
    | Error e -> check name false (Error.to_string_hum e)
    | Ok p -> (
        match p.preds with
        | [ pred ] ->
            let phi = Formula.mk_forall pred.args pred.body in
            let valid =
              match
                Z3Smt.Z3interface.check_valid ~id:None ~timeout:(Some 5000)
                  Map.Poly.empty phi
              with
              | `Valid -> Some true
              | `Invalid _ -> Some false
              | _ -> None
            in
            check name
              (Option.equal Bool.equal valid (Some expect))
              (match valid with
              | Some b -> sprintf "Z3 answers %b" b
              | None -> "Z3 left it undecided")
        | _ -> check name false "not one predicate")
  in
  z3_valid "-7 / 2 = -4 and -7 % 2 = 1 (Euclidean)"
    "P 0 where P (x:int): bool =mu (0 - 7) / 2 = 0 - 4 /\\ (0 - 7) % 2 = 1;"
    true;
  z3_valid "7 / -2 = -3 and 7 % -2 = 1 (Euclidean)"
    "P 0 where P (x:int): bool =mu 7 / (0 - 2) = 0 - 3 /\\ 7 % (0 - 2) = 1;"
    true;
  z3_valid "-7 / 2 = -3 is false (not truncated)"
    "P 0 where P (x:int): bool =mu (0 - 7) / 2 = 0 - 3;" false;
  z3_valid "x = 2 * (x / 2) + x % 2 and 0 <= x % 2 < 2, all x"
    "P 0 where P (x:int): bool =mu x = 2 * (x / 2) + x % 2 /\\ 0 <= x % 2 /\\ \
     x % 2 < 2;"
    true;
  z3_valid "x % 2 = 0 \\/ x % 2 = 1 for every x (both residues covered)"
    "P 0 where P (x:int): bool =mu x % 2 = 0 \\/ x % 2 = 1;" true;
  z3_valid "x rem 2 = 0 \\/ x rem 2 = 1 is not valid (truncated, x = -1)"
    "P 0 where P (x:int): bool =mu x rem 2 = 0 \\/ x rem 2 = 1;" false

let nullary () =
  let decl = "reach_0 : bool =mu reach_1 (); reach_1 : bool =nu true;" in
  let forms =
    [
      ("P ()", sprintf "reach_0 () where %s" decl);
      ("bare", sprintf "reach_0 where %s" decl);
      ("(P )", sprintf "(reach_0 ) where %s" decl);
      ("((P))", sprintf "((reach_0)) where %s" decl);
    ]
  in
  let results =
    List.map forms ~f:(fun (name, src) ->
        match read src with
        | Error e ->
            check (sprintf "nullary %s reads" name) false (Error.to_string_hum e);
            None
        | Ok p -> Some (name, printed p))
  in
  (match results with
  | Some (_, ref_s) :: rest ->
      List.iter rest ~f:(function
        | Some (name, s) ->
            check (sprintf "nullary %s is the problem P () gives" name)
              (String.equal s ref_s) (sprintf "%S against %S" s ref_s)
        | None -> ())
  | _ -> ());
  (* the bare form inside a body, beside connectives, negation, a binder *)
  let mixed =
    "forall (x:int). x > 0 => (go x) where go (x:int): bool =mu (x > 0 /\\ \
     reach_0) \\/ !(reach_0) \\/ (exists (y:int). reach_0 /\\ y = x); \
     reach_0 : bool =mu reach_0 \\/ true;"
  in
  let mixed_unit =
    "forall (x:int). x > 0 => (go x) where go (x:int): bool =mu (x > 0 /\\ \
     reach_0 ()) \\/ !(reach_0 ()) \\/ (exists (y:int). reach_0 () /\\ y = \
     x); reach_0 : bool =mu reach_0 () \\/ true;"
  in
  (match (read mixed, read mixed_unit) with
  | Ok p, Ok q ->
      check "bare form among connectives is the P () problem"
        (String.equal (printed p) (printed q))
        (printed p)
  | Error e, _ | _, Error e ->
      check "bare form among connectives reads" false (Error.to_string_hum e));
  (* a parenthesised term in a comparison still reads, nested too *)
  List.iter
    [
      "P 1 where P (x:int): bool =mu (x) > 0;";
      "P 1 where P (x:int): bool =mu ((x)) > 0 /\\ (x + 1) * 2 > (x);";
      "P 1 where P (x:int): bool =mu ((x) > 0);";
    ]
    ~f:(fun src ->
      check
        (sprintf "parenthesised term reads: %s" src)
        (Result.is_ok (read src))
        "refused");
  (* a bound variable spelled like the nullary predicate: a variable in term
     position, and refused (not read as the predicate) in formula position *)
  (match
     read
       "P 1 where P (reach_0:int): bool =mu reach_0 > 0 /\\ (reach_0) < 5; \
        reach_0 : bool =mu true;"
   with
  | Ok p ->
      let body =
        List.find_map_exn p.preds ~f:(fun (pr : MuCLP.Pred.t) ->
            if String.equal (Ident.name_of_pvar pr.name) "P" then Some pr.body
            else None)
      in
      check "a parameter spelled like a nullary predicate stays a variable"
        (Set.is_empty (Formula.pvs_of body)
        && Set.mem (Formula.tvs_of body) (Ident.Tvar "reach_0"))
        (Formula.str_of body)
  | Error e ->
      check "a parameter spelled like a nullary predicate reads" false
        (Error.to_string_hum e));
  List.iter
    [
      ( "a parameter in formula position is refused",
        "P 1 where P (reach_0:int): bool =mu reach_0; reach_0 : bool =mu true;"
      );
      ( "a quantified variable in formula position is refused",
        "P 1 where P (x:int): bool =mu exists (reach_0:int). reach_0; reach_0 \
         : bool =mu true;" );
      ( "a bare name that is no nullary predicate is refused",
        "P 1 where P (x:int): bool =mu q;" );
      ( "a bare name of a predicate with parameters is refused",
        "P 1 where P (x:int): bool =mu P;" );
      ("a term in formula position is refused", "P 1 where P (x:int): bool =mu x + 1;");
      ( "a formula in term position is refused",
        "P 1 where P (x:int): bool =mu (x > 0) + 1 > 0;" );
      ( "a formula as an argument is refused",
        "P 1 where P (x:int): bool =mu P (x > 0);" );
    ]
    ~f:(fun (name, src) -> check name (Result.is_error (read src)) "accepted");
  (* the query entry has no definitions, so a bare name is no predicate *)
  check "query without definitions refuses a bare name"
    (Result.is_error (MuCLP.Util.query_from_string ~print:quiet "q /\\ x > 0"))
    "accepted"

(* Names that would leave an occurrence meaning two things are refused: a
   predicate defined twice, two parameters of one name, and a binder named
   like a datatype constructor, which the reader takes as the constructor at
   every occurrence.  Run last: the datatype prelude registers [L] in the
   process-wide environment. *)
let names () =
  List.iter
    [
      ( "a predicate defined twice is refused",
        "P 0 where P (x:int): bool =mu x >= 0; P (x:int): bool =nu x < 0;" );
      ( "two parameters of one name are refused",
        "P 1 2 where P (x:int) (x:int): bool =mu x = 1;" );
      ( "a binder named like a datatype constructor is refused",
        "(declare-datatypes ((L 0)) (((nil) (cons (hd Int) (tl L)))))\n\
         forall (nil: L). is_nil nil where P (x:int): bool =mu true;" );
    ]
    ~f:(fun (name, src) -> check name (Result.is_error (read src)) "accepted")

(* every predicate's parameter sorts, printed, in order of definition *)
let param_sorts (p : MuCLP.Problem.t) =
  List.concat_map p.preds ~f:(fun (pr : MuCLP.Pred.t) ->
      List.map pr.args ~f:(fun (_, s) -> Term.str_of_sort s))

let arrays () =
  let round_trip name src =
    match read src with
    | Error e ->
        check (sprintf "arrays: %s reads" name) false (Error.to_string_hum e);
        None
    | Ok p -> (
        let s1 = printed p in
        match read s1 with
        | Error e ->
            check
              (sprintf "arrays: %s printed reads back" name)
              false
              (Error.to_string_hum e ^ " in " ^ s1);
            None
        | Ok q ->
            check
              (sprintf "arrays: %s printed reads back as itself" name)
              (String.equal s1 (printed q))
              (sprintf "%S against %S" s1 (printed q));
            Some p)
  in
  let sorts name src want =
    match round_trip name src with
    | Some p ->
        let got = param_sorts p in
        check
          (sprintf "arrays: %s parameter sorts" name)
          (List.equal String.equal got want)
          (String.concat ~sep:", " got)
    | None -> ()
  in
  sorts "store/select"
    "forall (a: int ->> int) (i: int). P (store a i 5) i where P (b: int ->> \
     int) (j: int): bool =mu b[j] = 5;"
    [ "int ->> int"; "int" ];
  sorts "const"
    "forall (x: int). P (const 0) x where P (b: int ->> int) (j: int): bool \
     =nu b[j] = 0 /\\ P (store b (j + 1) 0) (j + 1);"
    [ "int ->> int"; "int" ];
  sorts "right-associative arrow and nested reads"
    "forall (m: int ->> int ->> bool). P m where P (m: int ->> int ->> bool): \
     bool =mu m[1][2] \\/ !(m[2][1]);"
    [ "int ->> int ->> bool" ];
  sorts "array-sorted index, parenthesised"
    "forall (g: (int ->> int) ->> real). P g where P (g: (int ->> int) ->> \
     real): bool =mu g[const 0] >=. 0.0 \\/ g[const 0] <. 0.0;"
    [ "(int ->> int) ->> real" ];
  sorts "quantifier over arrays in a body"
    "P 3 where P (x: int): bool =mu exists (b: int ->> int). b[x] = 7 /\\ b = \
     store b x 7;"
    [ "int" ];
  (* a set as an array of Booleans: [s[x]] and [s[x] = tt] are one problem *)
  (match
     ( read
         "forall (s: int ->> bool) (x: int). M (store s x tt) x where M (s: \
          int ->> bool) (x: int): bool =mu s[x];",
       read
         "forall (s: int ->> bool) (x: int). M (store s x tt) x where M (s: \
          int ->> bool) (x: int): bool =mu s[x] = tt;" )
   with
  | Ok p, Ok q ->
      check "arrays: s[x] in formula position is s[x] = tt"
        (String.equal (printed p) (printed q))
        (sprintf "%S against %S" (printed p) (printed q));
      ignore
        (round_trip "Boolean array membership"
           "forall (s: int ->> bool) (x: int). M (store s x tt) x where M (s: \
            int ->> bool) (x: int): bool =mu s[x];")
  | Error e, _ | _, Error e ->
      check "arrays: Boolean array membership reads" false
        (Error.to_string_hum e));
  (* a declared function is a parameter of every predicate and closed by
     [forall] in the query: the problem written out that way by hand *)
  (match
     ( read
         "declare-forall-fun (p: int ->> bool);\nforall (x: int). p[x] => H x \
          where H (x: int): bool =mu p[x] \\/ H (x - 1);",
       read
         "forall (p: int ->> bool). forall (x: int). p[x] => H p x where H \
          (p: int ->> bool) (x: int): bool =mu p[x] \\/ H p (x - 1);" )
   with
  | Ok p, Ok q ->
      check "arrays: a declared function is threaded through every predicate"
        (String.equal (printed p) (printed q))
        (sprintf "%S against %S" (printed p) (printed q))
  | Error e, _ | _, Error e ->
      check "arrays: a declared function reads" false (Error.to_string_hum e));
  (* a law of a declared function is a premise of the query and of every
     body: the problem written out that way by hand *)
  (match
     ( read
         "declare-forall-fun (p: int ->> bool) :law forall (y: int). p[y];\n\
          forall (x: int). H x where H (x: int): bool =mu p[x] \\/ H (x - 1);",
       read
         "forall (p: int ->> bool). (forall (y: int). p[y]) => (forall (x: \
          int). H p x) where H (p: int ->> bool) (x: int): bool =mu (forall \
          (y: int). p[y]) => (p[x] \\/ H p (x - 1));" )
   with
  | Ok p, Ok q ->
      check "laws: a law is a premise of the query and of every body"
        (String.equal (printed p) (printed q))
        (sprintf "%S against %S" (printed p) (printed q))
  | Error e, _ | _, Error e ->
      check "laws: a declared function with a law reads" false
        (Error.to_string_hum e));
  (* the laws of two declarations are one premise, their conjunction, in
     file order *)
  (match
     ( read
         "declare-forall-fun (f: int ->> int) :law f[0] = 0;\n\
          declare-forall-fun (g: int ->> int) :law g[0] = 1;\n\
          P 0 where P (x: int): bool =nu f[x] < g[x];",
       read
         "forall (f: int ->> int) (g: int ->> int). f[0] = 0 /\\ g[0] = 1 => \
          P f g 0 where P (f: int ->> int) (g: int ->> int) (x: int): bool \
          =nu f[0] = 0 /\\ g[0] = 1 => f[x] < g[x];" )
   with
  | Ok p, Ok q ->
      check "laws: the laws of two declarations are conjoined in file order"
        (String.equal (printed p) (printed q))
        (sprintf "%S against %S" (printed p) (printed q))
  | Error e, _ | _, Error e ->
      check "laws: two declarations with laws read" false
        (Error.to_string_hum e));
  List.iter
    [
      ( "laws: a law that applies a predicate is refused",
        "declare-forall-fun (f: int ->> int) :law P 0;\nP 0 where P (x: int): \
         bool =mu f[x] = x;" );
      ( "laws: a law with a free variable other than a declared function is \
         refused",
        "declare-forall-fun (f: int ->> int) :law f[y] = 0;\nP 0 where P (x: \
         int): bool =mu f[x] = x;" );
      ( "laws: a keyword other than :law is refused",
        "declare-forall-fun (f: int ->> int) :lemma f[0] = 0;\nP 0 where P \
         (x: int): bool =mu f[x] = x;" );
    ]
    ~f:(fun (name, src) -> check name (Result.is_error (read src)) "accepted");
  List.iter
    [
      ( "arrays: a function declared twice is refused",
        "declare-forall-fun (f: int ->> int) (f: int ->> int);\nP 0 where P \
         (x: int): bool =mu f[x] = x;" );
      ( "arrays: a declared function named like a predicate is refused",
        "declare-forall-fun (P: int ->> int);\nP 0 where P (x: int): bool =mu \
         x = 0;" );
      ( "arrays: a parameter named like a declared function is refused",
        "declare-forall-fun (f: int ->> int);\nP 0 where P (f: int): bool =mu \
         f = 0;" );
      ( "arrays: a quantified variable named like a declared function is \
         refused",
        "declare-forall-fun (f: int ->> int);\nP 0 where P (x: int): bool =mu \
         exists (f: int). f = x;" );
    ]
    ~f:(fun (name, src) -> check name (Result.is_error (read src)) "accepted");
  List.iter
    [
      ( "arrays: an integer array read in formula position is refused",
        "forall (a: int ->> int). P a where P (a: int ->> int): bool =mu a[0];"
      );
      ( "arrays: a write with two arguments is refused",
        "forall (a: int ->> int). P a where P (a: int ->> int): bool =mu \
         (store a 0) = a;" );
      ( "arrays: a read of an integer is refused",
        "P 1 where P (x: int): bool =mu x[0] = 1;" );
    ]
    ~f:(fun (name, src) ->
      (* an ill-sorted problem is refused by type inference, which raises
         rather than returning an error *)
      check name
        (match read src with
        | Ok _ -> false
        | Error _ -> true
        | exception Failure _ -> true)
        "accepted")

(* Bit-vectors.  The reader takes exactly the spellings the term printer
   writes for [T_bv]'s symbols ([bv8], [0b0101], [add8], [sdiv8], [sle8],
   [extract8[3:0]], [sext8+8], [concat8,8], [int_to_bv8], [bv_to_sint8], and
   the [?] forms of a symbol without a width or a signedness).  Checked: a
   problem built with every symbol, in both signednesses and without one,
   prints with those spellings and reads back as itself; the reading means
   what the symbols mean (by Z3: signed and unsigned order differ, addition
   wraps at the width, a literal's width is its number of digits); a
   literal or an operator of another width than its operand is refused; and
   a name spelled like a sort ([bv32]) or a bare operator word ([add]) is
   still a variable. *)
let bitvectors () =
  let size = Some 8 in
  let var name sort = Term.mk_var (Ident.Tvar name) sort in
  let x = var "x" (T_bv.SBV size) and y = var "y" (T_bv.SBV size) in
  let n = var "n" T_int.SInt in
  let z = var "z" (T_bv.SBV None) in
  let lit ?(size = size) v = T_bv.mk_bvnum ~size (Z.of_int v) in
  let signs = [ Some true; Some false; None ] in
  let eqs =
    [
      (T_bv.mk_bvnot ~size x, y);
      (T_bv.mk_bvneg ~size x, lit 3);
      (T_bv.mk_bvand ~size x y, lit 1);
      (T_bv.mk_bvor ~size x y, lit 2);
      (T_bv.mk_bvxor ~size x y, lit 4);
      (T_bv.mk_bvnand ~size x y, lit 5);
      (T_bv.mk_bvnor ~size x y, lit 6);
      (T_bv.mk_bvxnor ~size x y, lit 7);
      (T_bv.mk_bvadd ~size x (lit 1), y);
      (T_bv.mk_bvsub ~size x (T_bv.mk_bvmul ~size y (lit 255)), y);
      (T_bv.mk_bvsmod ~size x y, lit 0);
      (T_bv.mk_bvshl ~size x (lit 1), y);
      (T_bv.mk_bvlshr ~size x (lit 1), y);
      (T_bv.mk_bvashr ~size x (lit 1), y);
      (T_bv.mk_bvextract ~size 3 0 x, lit ~size:(Some 4) 5);
      (T_bv.mk_bvsext ~size 8 x, lit ~size:(Some 16) 9);
      (T_bv.mk_bvzext ~size 8 x, lit ~size:(Some 16) 10);
      (T_bv.mk_bvconcat ~size1:size ~size2:size x y, lit ~size:(Some 16) 11);
      (T_irb.mk_int_to_bv ~size n, x);
      (T_bv.mk_bvadd ~size:None z (lit ~size:None 1), z);
    ]
    @ List.concat_map signs ~f:(fun signed ->
          [
            (T_bv.mk_bvdiv ~size ~signed x y, lit 1);
            (T_bv.mk_bvrem ~size ~signed x y, lit 0);
            (T_irb.mk_bv_to_int ~size ~signed x, n);
          ])
  in
  let atoms =
    List.concat_map signs ~f:(fun signed ->
        [
          T_bv.mk_bvleq ~size ~signed x y;
          T_bv.mk_bvgeq ~size ~signed x y;
          T_bv.mk_bvlt ~size ~signed x (lit 128);
          T_bv.mk_bvgt ~size ~signed x (lit 0);
        ])
    @ [ T_bv.mk_bvleq ~size:None ~signed:None z z ]
  in
  let body =
    Formula.or_of
      (List.map eqs ~f:(fun (t1, t2) -> Formula.eq t1 t2)
      @ List.map atoms ~f:Formula.mk_atom)
  in
  let params =
    [ (Ident.Tvar "x", T_bv.SBV size); (Ident.Tvar "y", T_bv.SBV size);
      (Ident.Tvar "n", T_int.SInt); (Ident.Tvar "z", T_bv.SBV None) ]
  in
  let p =
    MuCLP.Problem.make
      [ MuCLP.Pred.make Predicate.Mu (Ident.Pvar "P") params body ]
      (Formula.mk_forall params
         (Formula.mk_atom
            (Atom.mk_pvar_app (Ident.Pvar "P") (List.map params ~f:snd)
               (List.map params ~f:(fun (v, s) -> Term.mk_var v s)))))
  in
  let s = printed p in
  List.iter
    [ "bv8"; "bv?"; "0b00000001"; "?0b"; "not8 "; "neg8 "; "and8 "; "or8 ";
      "xor8 "; "nand8 "; "nor8 "; "xnor8 "; " add8 "; " sub8 "; " mul8 ";
      " sdiv8 "; " udiv8 "; " ?div8 "; " srem8 "; " urem8 "; " ?rem8 ";
      " smod8 "; "shl8 "; "lshr8 "; "ashr8 "; "extract8[3:0] "; "sext8+8 ";
      "zext8+8 "; "concat8,8 "; "int_to_bv8 "; "bv_to_sint8 ";
      "bv_to_uint8 "; "bv_to_?int8 "; " sle8 "; " uge8 "; " ?lt8 "; " sgt8 ";
      " add? "; " ?le? "; "0b0101" ]
    ~f:(fun spelling ->
      check
        (sprintf "bitvectors: the printer writes %S" spelling)
        (String.is_substring s ~substring:spelling)
        s);
  (match read s with
  | Error e ->
      check "bitvectors: every symbol printed reads back" false
        (Error.to_string_hum e ^ " in " ^ s)
  | exception e ->
      check "bitvectors: every symbol printed reads back" false
        (Exn.to_string e ^ " in " ^ s)
  | Ok q ->
      check "bitvectors: every symbol printed reads back as itself"
        (String.equal s (printed q))
        (sprintf "%S against %S" s (printed q)));
  (* what the spellings mean, asked of Z3 *)
  let z3_valid name src expect =
    match read src with
    | Error e -> check name false (Error.to_string_hum e)
    | exception e -> check name false (Exn.to_string e)
    | Ok p -> (
        match p.preds with
        | [ pred ] ->
            let phi = Formula.mk_forall pred.args pred.body in
            let valid =
              match
                Z3Smt.Z3interface.check_valid ~id:None ~timeout:(Some 5000)
                  Map.Poly.empty phi
              with
              | `Valid -> Some true
              | `Invalid _ -> Some false
              | _ -> None
            in
            check name
              (Option.equal Bool.equal valid (Some expect))
              (match valid with
              | Some b -> sprintf "Z3 answers %b" b
              | None -> "Z3 left it undecided")
        | _ -> check name false "not one predicate")
  in
  z3_valid "bitvectors: 0b11111111 is below 0 signed (slt8)"
    "P 0b0 where P (b: bv1): bool =mu 0b11111111 slt8 0b00000000;" true;
  z3_valid "bitvectors: 0b11111111 is above 0 unsigned (ugt8)"
    "P 0b0 where P (b: bv1): bool =mu 0b11111111 ugt8 0b00000000;" true;
  z3_valid "bitvectors: 0b11111111 is not below 0 unsigned (ult8)"
    "P 0b0 where P (b: bv1): bool =mu 0b11111111 ult8 0b00000000;" false;
  z3_valid "bitvectors: add4 wraps at the width"
    "P 0b0 where P (b: bv1): bool =mu 0b1111 add4 0b0001 = 0b0000;" true;
  z3_valid "bitvectors: x sdiv8 -1 and x udiv8 255 differ at some x"
    "P 0b00000000 where P (x: bv8): bool =mu x sdiv8 0b11111111 = x udiv8 \
     0b11111111;"
    false;
  z3_valid "bitvectors: extract and concat take a byte apart and back"
    "P 0b0000000000000000 where P (x: bv16): bool =mu concat8,8 \
     (extract16[15:8] x) (extract16[7:0] x) = x;"
    true;
  z3_valid "bitvectors: sext8+8 and zext8+8 of 0b10000000"
    "P 0b0 where P (b: bv1): bool =mu sext8+8 0b10000000 = 0b1111111110000000 \
     /\\ zext8+8 0b10000000 = 0b0000000010000000;"
    true;
  z3_valid "bitvectors: bv_to_sint8 and bv_to_uint8 of 0b11111111"
    "P 0b0 where P (b: bv1): bool =mu bv_to_sint8 0b11111111 = 0 - 1 /\\ \
     bv_to_uint8 0b11111111 = 255;"
    true;
  (* the width is checked: a literal or an operator of another width than
     its operand is refused (type inference raises rather than returning an
     error) *)
  List.iter
    [
      ( "bitvectors: a literal of another width than its variable is refused",
        "P 0b00000000 where P (x: bv8): bool =mu x = 0b0101;" );
      ( "bitvectors: an operator of another width than its operands is \
         refused",
        "P 0b00000000 where P (x: bv8): bool =mu x add4 x = x;" );
      ( "bitvectors: a comparison of another width than its operands is \
         refused",
        "P 0b00000000 where P (x: bv8): bool =mu x sle16 x;" );
      ( "bitvectors: an integer compared with a bit-vector is refused",
        "P 0b00000000 where P (x: bv8): bool =mu x = 1;" );
    ]
    ~f:(fun (name, src) ->
      check name
        (match read src with
        | Ok _ -> false
        | Error _ -> true
        | exception Failure _ -> true)
        "accepted");
  (* names: a sort's spelling and the bare operator words stay variables *)
  List.iter
    [
      ("bv32", "P 1 where P (bv32: int): bool =mu bv32 > 0;");
      ("add", "P 1 where P (add: int): bool =mu add > 0;");
      ("sle", "P 1 where P (sle: int): bool =mu sle > 0;");
      ("and as a connective", "P 1 where P (x: int): bool =mu x > 0 and x < 2;");
    ]
    ~f:(fun (name, src) ->
      check
        (sprintf "bitvectors: %s still reads as before" name)
        (Result.is_ok (read src))
        "refused")

(* [not] before any atom, a constant included: the printer writes a negated
   atom without parentheses ([T : bool =nu not true;] for a predicate whose
   body simplified to false), and its output must read back.  Each unparenthesised
   form reads as the problem its parenthesised form gives, the printed problem
   reads back as itself, and a term after [not] is still refused. *)
let negation () =
  let same name a b =
    match (read a, read b) with
    | Ok pa, Ok pb ->
        check name (String.equal (printed pa) (printed pb))
          (sprintf "%S against %S" (printed pa) (printed pb))
    | Error e, _ | _, Error e ->
        check name false (Error.to_string_hum e)
  in
  List.iter
    [
      ("not true", "P 1 where P (x:int): bool =nu not true;",
       "P 1 where P (x:int): bool =nu not (true);");
      ("not false", "P 1 where P (x:int): bool =mu not false;",
       "P 1 where P (x:int): bool =mu not (false);");
      ("! true", "P 1 where P (x:int): bool =nu !true;",
       "P 1 where P (x:int): bool =nu not (true);");
      ("not not true", "P 1 where P (x:int): bool =nu not not true;",
       "P 1 where P (x:int): bool =nu not (not (true));");
      ("not of a comparison", "P 1 where P (x:int): bool =nu not x = 0;",
       "P 1 where P (x:int): bool =nu not (x = 0);");
      ("not of an application", "P 1 where P (x:int): bool =nu not Q x /\\ x > 0; Q (y:int): bool =mu y = 1;",
       "P 1 where P (x:int): bool =nu (not (Q x)) /\\ x > 0; Q (y:int): bool =mu y = 1;");
    ]
    ~f:(fun (name, a, b) -> same (sprintf "negation: %s reads as its parenthesised form" name) a b);
  (* the shape the direct route printed: a nu predicate whose body is [not true] *)
  (match read "W 1 where W (x:int): bool =mu x <= 0 \\/ (T x /\\ W (x - 1)); T (x:int): bool =nu not true;" with
  | Error e -> check "negation: the printed shape reads" false (Error.to_string_hum e)
  | Ok p -> (
      let s = printed p in
      match read s with
      | Error e -> check "negation: printed problem reads back" false (Error.to_string_hum e)
      | Ok p' ->
          check "negation: printed problem reads back as itself"
            (String.equal s (printed p')) (sprintf "%S against %S" s (printed p'))));
  check "negation: a term after not is refused"
    (match read "P 1 where P (x:int): bool =mu not x + 1;" with
     | Ok _ -> false | Error _ -> true | exception Failure _ -> true)
    "accepted"

(* A Boolean term built from a formula, which the term printer writes [<phi>]
   (parenthesised as an argument or an operand, bare in an index): each form
   reads, a problem holding it prints as it was written and reads back as
   itself, [(<true>)] is the constant [tt], and a predicate application or a
   bare term inside the brackets is refused. *)
let boolean_terms () =
  let round name src =
    match read src with
    | Error e -> check (sprintf "boolean terms: %s reads" name) false (Error.to_string_hum e)
    | exception e -> check (sprintf "boolean terms: %s reads" name) false (Exn.to_string e)
    | Ok p -> (
        let s = printed p in
        match read s with
        | Error e ->
            check (sprintf "boolean terms: %s printed reads back" name) false
              (Error.to_string_hum e)
        | Ok p' ->
            check (sprintf "boolean terms: %s printed reads back as itself" name)
              (String.equal s (printed p')) (sprintf "%S against %S" s (printed p')))
  in
  List.iter
    [
      ("an argument",
       "P 0 where P (x:int): bool =mu Q x (<x = 0>); Q (x:int) (b:bool): bool =mu b = (<true>) \\/ x > 0;");
      ("comparisons with < and > inside",
       "P 0 where P (x:int): bool =mu Q (<x > 0 /\\ x < 5>) /\\ Q (<not (x >= 1)>); Q (b:bool): bool =mu b = (<false>);");
      ("a nested Boolean term",
       "P 0 where P (x:int): bool =mu Q (<(<x = 0>) = (<true>) \\/ x <= 2>); Q (b:bool): bool =mu b = (<true>);");
      ("the direct route's division shape",
       "W 4 where W (x1:int): bool =mu x1 < 0 => V x1 (<(x1 + 18446744073709551616) ediv 4611686018427387904 = 0>); \
        V (x1:int) (x4:bool): bool =mu (x4 = (<true>) => x1 > 0) /\\ (not (x4 = (<true>)) => true);");
      ("an index", "P 0 where P (x:int): bool =mu forall (a: bool ->> int). a[<x = 0>] >= 0 \\/ true;");
    ]
    ~f:(fun (name, src) -> round name src);
  (* the printer's own text for these terms: the bracket form, the formula inside *)
  (match read "P 0 where P (x:int): bool =mu Q (<x > 0>); Q (b:bool): bool =mu b = (<true>);" with
   | Ok p ->
       let s = printed p in
       check "boolean terms: printed as (<x > 0>)"
         (String.is_substring s ~substring:"(<x > 0>)") s
   | Error e -> check "boolean terms: printed form reads" false (Error.to_string_hum e));
  (* [(<true>)] lexes through the brackets now and is still the constant *)
  (match (read "P 0 where P (x:int): bool =mu Q (<true>); Q (b:bool): bool =mu b = tt;",
          read "P 0 where P (x:int): bool =mu Q tt; Q (b:bool): bool =mu b = tt;") with
   | Ok a, Ok b ->
       check "boolean terms: (<true>) is tt" (String.equal (printed a) (printed b))
         (sprintf "%S against %S" (printed a) (printed b))
   | Error e, _ | _, Error e -> check "boolean terms: (<true>) reads" false (Error.to_string_hum e));
  List.iter
    [
      ("a predicate application inside <...>",
       "P 0 where P (x:int): bool =mu Q (<R x>); Q (b:bool): bool =mu b = tt; R (y:int): bool =mu y = 0;");
      ("a bare term inside <...>", "P 0 where P (x:int): bool =mu Q (<x>); Q (b:bool): bool =mu b = tt;");
    ]
    ~f:(fun (name, src) ->
      check (sprintf "boolean terms: %s is refused" name)
        (match read src with Ok _ -> false | Error _ -> true | exception _ -> true)
        "accepted")

let () =
  division ();
  arrays ();
  negation ();
  boolean_terms ();
  bitvectors ();
  nullary ();
  names ();
  printf "%d checks, %d failed\n" !checks !failures;
  if !failures > 0 then exit 1
