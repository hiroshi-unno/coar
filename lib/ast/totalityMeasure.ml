(* The lexicographic measures a totality proof of a recursive definition
   searches, shared by every prover of totality in the tree (the definition
   reconstruction of a predicate as a function, and the certificate the Z3
   interface checks before it reports [sat] for a question that declares
   recursive functions), so that a definition one of them proves total is
   proved total by the other with the same measure.

   A measure is a tuple of one or two components over the formals of one
   function, ordered lexicographically.  A component is
   - [Struct i]: the value of the formal at position [i], whose sort is an
     inductive datatype reaching only inductive datatypes, ordered by the
     proper-subterm relation ([SubtermOrder]); or
   - [Nat e]: [max(e, 0)] for an integer term [e] over the formals, ordered
     by [<] on the naturals.  The terms offered are each integer formal [x],
     its negation [-x], the difference [b - a] of two distinct integer
     formals, and the length of each sequence formal.

   Well-foundedness (why a proof found here is a totality proof): both
   component orders are well-founded -- [<] on the naturals, and the
   proper-subterm order on finite trees, which is how the SMT-LIB theory
   interprets an inductive datatype.  A lexicographic step is strict on the
   first component, or non-strict on it and strict on the second, and no
   infinite chain of such steps exists: the first components never increase
   and are strictly lowered only finitely often, and between two such
   lowerings the second components descend strictly.  So when every
   recursive call, under the condition its value matters on, makes the
   measure decrease, the defining equations have exactly one solution in
   every model, built by well-founded induction on the measure.  Adding a
   candidate to the search can only turn a refusal into a proof; it never
   turns a proof into a refusal and never proves a non-terminating
   definition total, because each candidate is checked by its own validity
   question before it is accepted. *)

open Core
open Common.Ext
open LogicOld

type component =
  | Struct of int  (** the size of the datatype argument at this position *)
  | Nat of Term.t  (** [max(e, 0)] for an integer term over the formals *)

let str_of_component = function
  | Struct i -> sprintf "size(#%d)" i
  | Nat e -> sprintf "nat(%s)" (Term.str_of e)

(* The candidate components over [formals], in search order: the structural
   ones, sequence lengths, each integer formal and its negation, then the
   differences of two integer formals. *)
let components (formals : sort_env_list) =
  let vars = List.mapi formals ~f:(fun i (x, s) -> (i, Term.mk_var x s, s)) in
  let structs =
    List.filter_map vars ~f:(fun (i, _, s) ->
        (* the subterm order is well-founded on finite trees only: every
           datatype the argument's values can contain must be inductive *)
        if SubtermOrder.inductive_closure_sort s then Some (Struct i) else None)
  in
  let ints =
    List.filter_map vars ~f:(fun (_, v, s) ->
        if Term.is_int_sort s then Some v else None)
  in
  let lens =
    List.filter_map vars ~f:(fun (_, v, s) ->
        if T_seq.is_sseq s then
          Some (Nat (T_seq.mk_len (T_seq.elem_sort_of s) v))
        else None)
  in
  let diffs =
    List.concat_map ints ~f:(fun a ->
        List.filter_map ints ~f:(fun b ->
            if Stdlib.( = ) a b then None else Some (Nat (T_int.mk_sub b a))))
  in
  structs @ lens
  @ List.concat_map ints ~f:(fun v -> [ Nat v; Nat (T_int.mk_neg v) ])
  @ diffs

(* [max(t, 0)] *)
let nat t =
  T_bool.ifte
    (Formula.mk_atom (T_int.mk_geq t (T_int.zero ())))
    t (T_int.zero ())

(* [strict] and [non-strict] decrease of one component from the formals to
   [args], as formulas.  Precondition: [args] has the length of [formals]
   and [comp] is one of [components formals]. *)
let decrease (formals : sort_env_list) args comp =
  match comp with
  | Struct i ->
      let x, s = List.nth_exn formals i in
      let a = List.nth_exn args i in
      let strict = SubtermOrder.strict_decrease x a in
      (strict, Formula.or_of [ Formula.eq a (Term.mk_var x s); strict ])
  | Nat e ->
      let sub =
        Map.Poly.of_alist_exn
        @@ List.map2_exn formals args ~f:(fun (x, _) a -> (x, a))
      in
      let before = nat e and after = nat (Term.subst sub e) in
      ( Formula.mk_atom (T_int.mk_lt after before),
        Formula.mk_atom (T_int.mk_leq after before) )

(* the lexicographic decrease of an order of one or two components *)
let lex_decrease formals args = function
  | [ c ] -> fst (decrease formals args c)
  | [ c1; c2 ] ->
      let s1, n1 = decrease formals args c1 in
      let s2, _ = decrease formals args c2 in
      Formula.or_of [ s1; Formula.and_of [ n1; s2 ] ]
  | _ -> assert false

let max_orders = 48

(* The orders searched over [formals], in search order: each component
   alone, then each ordered pair of distinct components, the first
   [max_orders] of them. *)
let orders (formals : sort_env_list) =
  let comps = components formals in
  let singles = List.map comps ~f:(fun c -> [ c ]) in
  let pairs =
    List.concat_map comps ~f:(fun a ->
        List.filter_map comps ~f:(fun b ->
            if Stdlib.( = ) a b then None else Some [ a; b ]))
  in
  List.take (singles @ pairs) max_orders

(* [find ~valid formals calls]: a measure under which every call decreases,
   if one is found; [Some []] when there is no call.  [calls] are the
   recursive calls of one self-recursive function, each with the condition
   under which its value matters and its arguments; [valid] decides the
   validity of a formula (a [false] for "not decided" only loses the
   proof).  The order found is the first of [orders formals] whose every
   obligation [valid] accepts. *)
let find ~valid (formals : sort_env_list)
    (calls : (Formula.t * Term.t list) list) =
  if List.is_empty calls then Some []
  else
    List.find (orders formals) ~f:(fun order ->
        List.for_all calls ~f:(fun (path, args) ->
            valid (Formula.mk_imply path (lex_decrease formals args order))))
