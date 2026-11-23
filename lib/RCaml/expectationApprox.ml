(* Refuting an upper bound on an expectation by a finite unfolding.

   What it is for.  In the mode [[@@@mode "hfl_prop_as_expectation"]] a
   program is a term of the quantitative lambda-HFL of Satoshi Kura and
   Hiroshi Unno, "Automated Verification of Higher-Order Probabilistic
   Programs via a Dependent Refinement Type System", PACMPL 8 (ICFP 2024),
   doi:10.1145/3674662: [float] values are elements of [0, infinity], a recursive definition
   whose result is such a value is the *least* fixed point of its body, and
   an assertion [typeof(f) <: (x1:T1) -> ... -> {ret : prop | phi}] says that
   for every argument in the [Ti] the value of [f x1 ... xn] satisfies
   [phi].  A refutation of RCaml's constraints is not evidence against such
   an assertion (the type system is incomplete), so RCaml answers [unknown]
   there.  This module finds evidence another way.

   The fact it rests on.  Interpret every fixed point by its [n]-th Kleene
   approximant [F^n(bottom)] instead of [lfp F] (here: each [let rec]
   evaluation gets a budget of [n] unfoldings, and a call made with no
   unfolding left is [bottom], the function returning [0]).  When every
   operation is monotone, the value so computed lies below the true value
   (induction on the term; Kleene: [F^n(bottom) <= lfp F]).  So if the
   value computed at some [n] is [v] and every [w >= v] violates [phi], the
   true value violates [phi] and the assertion is false: an [invalid] with
   no completeness theorem.  Only an upper bound can be refuted this way: a
   lower bound [u <= ret] is never violated by every [w >= v].

   [refute ~program ~fname ~rty] reads the assertion [typeof(fname) <: rty].

   Contract.  It returns [Some lines] only when, for the inputs it names
   (each decided to satisfy its argument's refinement) and the depth [n] it
   names, the program evaluated here returns [v] and Z3 decides valid the
   formula [ret >= v => not phi] (componentwise for a tuple, the arguments'
   values substituted), and the evaluation met none of the conditions below
   under which it gives up.  Otherwise [None].  It never claims more than
   that, so it can only miss a refutation, never invent one, provided:
   - the evaluator is faithful to the approximant semantics (the program's
     own reading by RCaml: mathematical integers, [float] literals read as
     the decimal rationals they denote, as RCaml's constraint generator reads
     them, call-by-value);
   - the value computed is below the true value.  This module checks the
     monotonicity that needs at run time instead of assuming it: a number is
     *approximate* when it depends on the result of a call of a cut fixed
     point (one whose result is an expectation), and every operation applied
     to an approximate number must be monotone in it: [+.], [max], [min]
     always; [*.] when the other factor is non-negative; [-.] and [/.] only
     in the first argument, the divisor positive and exact; nothing else
     (no comparison, no branch, no pattern match, no conversion to an
     integer, no argument to a function argument of the assertion) may read
     one, and an attempt ends the search with no answer.  So no control
     decision depends on an approximate number, the run of the true
     semantics follows the same path, and the result is a monotone function
     of the approximate numbers along it.

   Excluded source of error: floating-point rounding.  All arithmetic is in
   exact rationals (Zarith's [Q]), integer arithmetic in [Z], and the final
   comparison is a question to Z3 over linear real arithmetic, which Z3
   decides exactly; the number printed is the exact rational.  Not excluded:
   the program's [float] literals are read as decimal rationals, not as the
   binary doubles an OCaml run would use.

   The function arguments of the assertion.  A specific function meeting the
   argument's type must be exhibited (the assertion quantifies over all of
   them).  At each call, with first-order arguments all decided to lie in
   their parameter types, the result is the first candidate decided to
   satisfy the result refinement: the values of the terms [t] in the
   refinement's atoms [r = t] (and [$proj(i, r) = t]), largest first, then
   zero.  A call outside the parameter types returns zero, which the type
   allows.  The choice depends only on the call's arguments, so this is a
   function of the argument's type; a call whose argument is approximate
   ends the search (a function of an approximate number must be monotone,
   which a pointwise choice need not be).

   What is refused: a structure without that mode, an assertion whose shape
   is not a curried function type ending in [prop] or a tuple of [prop]s
   (or [prop] itself), a name bound more than once at the top level, an
   external of unknown meaning ([unif] among them: a continuous sample needs
   a lower Riemann sum, not built), and any construct the evaluator does not
   interpret, including a failing [assert] (its meaning in this mode is not
   interpreted here).

   Bounds are shapes: depth [1, 2, ...] up to [max_depth], at most
   [max_inputs] inputs, [step_limit] evaluation steps over the whole search,
   [max_z3_questions] questions to Z3 (each under Z3's own 2 s budget). *)

open Core
open Typedtree
module LO = Ast.LogicOld
module AValue = Ast.Value
module Rtype = Ast.Rtype

exception Stuck of string
exception Out_of_steps

let stuck fmt = ksprintf (fun s -> raise (Stuck s)) fmt
let max_depth = 64
let max_inputs = 16
let step_limit = 4_000_000
let max_z3_questions = 32
let max_candidates = 64

type value =
  | VInt of Z.t
  | VBool of bool
  | VNum of Q.t * bool
      (** an element of [prop] or a real, and whether it is approximate (see the
          header) *)
  | VZero
      (** [bottom] of a cut fixed point whose result type is a type variable:
          zero at whatever expectation type it is used *)
  | VCon of string * value list
  | VTuple of value list
  | VClo of closure
  | VFix of fix * int  (** the [i]-th binding of a recursive group *)
  | VBot of int * value
      (** [bottom] of a function type: the parameters it still takes, then its
          result *)
  | VPrim of string * int * value list
  | VNative of int * value list * (value list -> value)

and closure = { cenv : env; params : function_param list; body : function_body }

and fix = {
  fenv : env;
  vbs : value_binding list;
  ids : Ident.t list;
  depth : int option;
      (** the unfoldings left; [None] for a group whose results are not
          expectations, which is evaluated as it is (not cut) *)
}

and env = value String.Map.t

type state = { mutable steps : int; mutable limit : int; mutable depth : int }

let tick st =
  st.steps <- st.steps + 1;
  if st.steps > st.limit then raise Out_of_steps

let key id = Ident.unique_name id
let bind env id v = Map.set env ~key:(key id) ~data:v

let type_is ty p =
  match Types.get_desc ty with
  | Types.Tconstr (q, _, _) -> Path.same q p
  | _ -> false

let rec arrow_arity ty =
  match Types.get_desc ty with
  | Types.Tarrow (_, _, t2, _) ->
      let n, res = arrow_arity t2 in
      (n + 1, res)
  | Types.Tpoly (t, _) -> arrow_arity t
  | _ -> (0, ty)

(* the zero of an expectation type: [float], a tuple of them, or a type
   variable; [None] for any other type *)
let rec zero_of_type ty =
  match Types.get_desc ty with
  | Types.Tconstr (p, _, _) when Path.same p Predef.path_float ->
      Some (VNum (Q.zero, true))
  | Types.Ttuple ts ->
      Option.all (List.map ts ~f:(fun (_, t) -> zero_of_type t))
      |> Option.map ~f:(fun vs -> VTuple vs)
  | Types.Tvar _ | Types.Tunivar _ -> Some VZero
  | _ -> None

(* [bottom] of the function type [ty] (whose result is an expectation) *)
let bottom_of_type ty =
  let n, res = arrow_arity ty in
  match zero_of_type res with
  | Some z -> if n = 0 then z else VBot (n, z)
  | None -> stuck "a recursive definition of a type that is not an expectation"

let is_expectation_fix (vbs : value_binding list) =
  let cut =
    List.map vbs ~f:(fun vb ->
        Option.is_some (zero_of_type (snd (arrow_arity vb.vb_expr.exp_type))))
  in
  if List.for_all cut ~f:Fn.id then true
  else if List.exists cut ~f:Fn.id then
    stuck "a recursive group mixing expectation and other results"
  else false

let stdlib_prims =
  String.Map.of_alist_exn
    [
      ("Stdlib.+", 2);
      ("Stdlib.-", 2);
      ("Stdlib.*", 2);
      ("Stdlib./", 2);
      ("Stdlib.mod", 2);
      ("Stdlib.~-", 1);
      ("Stdlib.abs", 1);
      ("Stdlib.succ", 1);
      ("Stdlib.pred", 1);
      ("Stdlib.+.", 2);
      ("Stdlib.-.", 2);
      ("Stdlib.*.", 2);
      ("Stdlib./.", 2);
      ("Stdlib.~-.", 1);
      ("Stdlib.float_of_int", 1);
      ("Stdlib.float", 1);
      ("Stdlib.min", 2);
      ("Stdlib.max", 2);
      ("Stdlib.=", 2);
      ("Stdlib.<>", 2);
      ("Stdlib.<", 2);
      ("Stdlib.>", 2);
      ("Stdlib.<=", 2);
      ("Stdlib.>=", 2);
      ("Stdlib.not", 1);
      ("Stdlib.fst", 1);
      ("Stdlib.snd", 1);
      ("Stdlib.ignore", 1);
    ]

let num = function
  | VNum (q, a) -> (q, a)
  | VZero -> (Q.zero, true)
  | _ -> stuck "a real operation on a value that is not a real"

let int_arg = function
  | VInt n -> n
  | _ -> stuck "an integer operation on a non-integer"

(* OCaml's structural comparison, on exact values only *)
let rec compare_values a b =
  match (a, b) with
  | VInt x, VInt y -> Z.compare x y
  | VBool x, VBool y -> Bool.compare x y
  | VNum (x, false), VNum (y, false) -> Q.compare x y
  | (VNum (_, true) | VZero), _ | _, (VNum (_, true) | VZero) ->
      stuck "a comparison that reads an approximate number"
  | VCon (c, xs), VCon (d, ys) ->
      if String.equal c d then compare_lists xs ys
      else if String.equal c "[]" then -1
      else if String.equal d "[]" then 1
      else stuck "the order of two different constructors"
  | VTuple xs, VTuple ys -> compare_lists xs ys
  | _ -> stuck "a comparison of functional or ill-typed values"

and compare_lists xs ys =
  match (xs, ys) with
  | [], [] -> 0
  | x :: xs, y :: ys ->
      let c = compare_values x y in
      if c <> 0 then c else compare_lists xs ys
  | _ -> stuck "a comparison of values of different shapes"

let rec equal_values a b =
  match (a, b) with
  | VCon (c, xs), VCon (d, ys) ->
      String.equal c d
      && List.length xs = List.length ys
      && List.for_all2_exn xs ys ~f:equal_values
  | VTuple xs, VTuple ys ->
      List.length xs = List.length ys && List.for_all2_exn xs ys ~f:equal_values
  | _ -> compare_values a b = 0

let real_mul (x, ax) (y, ay) =
  (* monotone in an approximate factor only when the other one is
     non-negative *)
  if (ax && Q.sign y < 0) || (ay && Q.sign x < 0) then
    stuck "a product of an approximate number with a negative one";
  VNum (Q.mul x y, ax || ay)

let exec_prim name args =
  let cmp f = function
    | [ a; b ] -> VBool (f (compare_values a b))
    | _ -> assert false
  in
  match (name, args) with
  | "Stdlib.+", [ a; b ] -> VInt Z.(int_arg a + int_arg b)
  | "Stdlib.-", [ a; b ] -> VInt Z.(int_arg a - int_arg b)
  | "Stdlib.*", [ a; b ] -> VInt Z.(int_arg a * int_arg b)
  | ("Stdlib./" | "Stdlib.mod"), [ a; b ] ->
      let b = int_arg b in
      if Z.equal b Z.zero then stuck "a division by zero";
      VInt
        (if String.equal name "Stdlib./" then Z.div (int_arg a) b
         else Z.rem (int_arg a) b)
  | "Stdlib.~-", [ a ] -> VInt (Z.neg (int_arg a))
  | "Stdlib.abs", [ a ] -> VInt (Z.abs (int_arg a))
  | "Stdlib.succ", [ a ] -> VInt (Z.succ (int_arg a))
  | "Stdlib.pred", [ a ] -> VInt (Z.pred (int_arg a))
  | "Stdlib.+.", [ a; b ] ->
      let x, ax = num a and y, ay = num b in
      VNum (Q.add x y, ax || ay)
  | "Stdlib.-.", [ a; b ] ->
      let x, ax = num a and y, ay = num b in
      if ay then stuck "an approximate number subtracted";
      VNum (Q.sub x y, ax)
  | "Stdlib.*.", [ a; b ] -> real_mul (num a) (num b)
  | "Stdlib./.", [ a; b ] ->
      let x, ax = num a and y, ay = num b in
      if ay then stuck "a division by an approximate number";
      if Q.sign y <= 0 then stuck "a division by a non-positive number";
      VNum (Q.div x y, ax)
  | "Stdlib.~-.", [ a ] ->
      let x, ax = num a in
      if ax then stuck "an approximate number negated";
      VNum (Q.neg x, false)
  | ("Stdlib.float_of_int" | "Stdlib.float"), [ a ] ->
      VNum (Q.of_bigint (int_arg a), false)
  | ("Stdlib.min" | "Stdlib.max"), [ a; b ] -> (
      let is_max = String.equal name "Stdlib.max" in
      match (a, b) with
      | (VNum _ | VZero), (VNum _ | VZero) ->
          (* monotone in both arguments *)
          let x, ax = num a and y, ay = num b in
          VNum ((if is_max then Q.max x y else Q.min x y), ax || ay)
      | _ ->
          let c = compare_values a b in
          if is_max then if c >= 0 then a else b else if c <= 0 then a else b)
  | "Stdlib.=", [ a; b ] -> VBool (equal_values a b)
  | "Stdlib.<>", [ a; b ] -> VBool (not (equal_values a b))
  | "Stdlib.<", _ -> cmp (fun c -> c < 0) args
  | "Stdlib.>", _ -> cmp (fun c -> c > 0) args
  | "Stdlib.<=", _ -> cmp (fun c -> c <= 0) args
  | "Stdlib.>=", _ -> cmp (fun c -> c >= 0) args
  | "Stdlib.not", [ VBool b ] -> VBool (not b)
  | "Stdlib.fst", [ VTuple [ a; _ ] ] -> a
  | "Stdlib.snd", [ VTuple [ _; b ] ] -> b
  | "Stdlib.ignore", [ _ ] -> VCon ("()", [])
  | _ -> stuck "the library value %s on these arguments" name

let const_value : Asttypes.constant -> value = function
  | Const_int n -> VInt (Z.of_int n)
  | Const_float s -> VNum (Q.of_string s, false)
  | _ -> stuck "a constant that is not an integer or a float"

let rec match_pat env (p : pattern) v =
  match (p.pat_desc, v) with
  | Tpat_any, _ -> Some env
  | Tpat_var (id, _, _), _ -> Some (bind env id v)
  | Tpat_alias (p', id, _, _, _), _ -> match_pat (bind env id v) p' v
  | Tpat_constant c, _ ->
      if equal_values (const_value c) v then Some env else None
  | Tpat_tuple ps, VZero ->
      match_list env (List.map ps ~f:snd) (List.map ps ~f:(fun _ -> VZero))
  | Tpat_tuple ps, VTuple vs -> match_list env (List.map ps ~f:snd) vs
  | Tpat_construct (_, cd, ps, _), VBool b ->
      if List.is_empty ps && String.equal cd.cstr_name (Bool.to_string b) then
        Some env
      else None
  | Tpat_construct (_, cd, ps, _), VCon (c, vs) ->
      if String.equal cd.cstr_name c then match_list env ps vs else None
  | Tpat_or (p1, p2, _), _ -> (
      match match_pat env p1 v with
      | Some env -> Some env
      | None -> match_pat env p2 v)
  | _ -> stuck "a pattern this evaluator does not interpret"

and match_list env ps vs =
  if List.length ps <> List.length vs then stuck "a pattern of another arity";
  List.fold2_exn ps vs ~init:(Some env) ~f:(fun acc p v ->
      match acc with None -> None | Some env -> match_pat env p v)

let construct (cd : Data_types.constructor_description) vs =
  if type_is cd.cstr_res Predef.path_bool then
    VBool (String.equal cd.cstr_name "true")
  else
    match cd.cstr_tag with
    | Cstr_extension _ -> stuck "an exception or extension constructor"
    | _ -> VCon (cd.cstr_name, vs)

let rec apply st f v =
  tick st;
  match f with
  | VClo c -> apply_closure st c v
  | VFix (fx, i) -> apply st (unfold st fx i) v
  | VBot (n, z) -> if n <= 1 then z else VBot (n - 1, z)
  | VPrim (name, arity, args) ->
      let args = args @ [ v ] in
      if List.length args < arity then VPrim (name, arity, args)
      else exec_prim name args
  | VNative (arity, args, f) ->
      let args = args @ [ v ] in
      if List.length args < arity then VNative (arity, args, f) else f args
  | _ -> stuck "an application of a value that is not a function"

(* the [i]-th function of the group [fx]: [bottom] when no unfolding is
   left, else its body with the group bound one unfolding lower *)
and unfold _st fx i =
  let vb = List.nth_exn fx.vbs i in
  match fx.depth with
  | Some 0 -> bottom_of_type vb.vb_expr.exp_type
  | _ -> (
      let inner = { fx with depth = Option.map fx.depth ~f:pred } in
      let env =
        List.foldi fx.ids ~init:fx.fenv ~f:(fun j env id ->
            bind env id (VFix (inner, j)))
      in
      match vb.vb_expr.exp_desc with
      | Texp_function (params, body) -> VClo { cenv = env; params; body }
      | _ -> stuck "a [let rec] of something other than a function")

and apply_closure st c v =
  match c.params with
  | p :: ps -> (
      let env = bind_param c.cenv p v in
      match (ps, c.body) with
      | [], Tfunction_body e -> eval st env e
      | _ -> VClo { cenv = env; params = ps; body = c.body })
  | [] -> (
      match c.body with
      | Tfunction_cases { cases; param; _ } ->
          let env = bind c.cenv param v in
          match_cases st env
            (List.map cases ~f:(fun c -> (c.c_lhs, c.c_guard, c.c_rhs)))
            v
      | Tfunction_body _ -> stuck "a function without parameters")

and bind_param env (p : function_param) v =
  (match p.fp_arg_label with
  | Nolabel -> ()
  | Labelled _ | Optional _ -> stuck "a labelled parameter");
  match p.fp_kind with
  | Tparam_pat pat -> (
      match match_pat (bind env p.fp_param v) pat v with
      | Some env -> env
      | None -> stuck "a match failure on a parameter")
  | Tparam_optional_default _ -> stuck "an optional parameter"

and match_cases st env cases v =
  match cases with
  | [] -> stuck "a match failure"
  | (p, guard, rhs) :: rest -> (
      match match_pat env p v with
      | None -> match_cases st env rest v
      | Some env' -> (
          match guard with
          | None -> eval st env' rhs
          | Some g -> (
              match eval st env' g with
              | VBool true -> eval st env' rhs
              | VBool false -> match_cases st env rest v
              | _ -> stuck "a guard that is not a boolean")))

and value_of_path env path =
  match path with
  | Path.Pident id -> (
      match Map.find env (key id) with
      | Some v -> v
      | None -> stuck "the unbound identifier %s" (Ident.name id))
  | _ -> (
      let name = Path.name path in
      match Map.find stdlib_prims name with
      | Some n -> VPrim (name, n, [])
      | None -> stuck "the library value %s" name)

and rec_bind ~depth env (vbs : value_binding list) =
  let ids =
    List.map vbs ~f:(fun vb ->
        match vb.vb_pat.pat_desc with
        | Tpat_var (id, _, _) -> id
        | _ -> stuck "a [let rec] binding a pattern")
  in
  let depth = if is_expectation_fix vbs then Some depth else None in
  let fx = { fenv = env; vbs; ids; depth } in
  List.foldi ids ~init:env ~f:(fun i env id -> bind env id (VFix (fx, i)))

and eval_list st env es =
  (* right to left, as native OCaml evaluates arguments *)
  List.rev (List.map (List.rev es) ~f:(eval st env))

and eval st env (e : expression) =
  tick st;
  match e.exp_desc with
  | Texp_ident (path, _, _) -> value_of_path env path
  | Texp_constant c -> const_value c
  | Texp_let (Nonrecursive, vbs, body) ->
      let vs = eval_list st env (List.map vbs ~f:(fun vb -> vb.vb_expr)) in
      let env' =
        List.fold2_exn vbs vs ~init:env ~f:(fun acc vb v ->
            match match_pat acc vb.vb_pat v with
            | Some acc -> acc
            | None -> stuck "a match failure in a [let]")
      in
      eval st env' body
  | Texp_let (Recursive, vbs, body) ->
      eval st (rec_bind ~depth:st.depth env vbs) body
  | Texp_function (params, body) -> VClo { cenv = env; params; body }
  | Texp_apply
      ( { exp_desc = Texp_ident (p, _, _); _ },
        [ (Nolabel, Arg a); (Nolabel, Arg b) ] )
    when String.equal (Path.name p) "Stdlib.&&"
         || String.equal (Path.name p) "Stdlib.||" -> (
      let is_and = String.equal (Path.name p) "Stdlib.&&" in
      match eval st env a with
      | VBool x -> if Bool.equal x is_and then eval st env b else VBool x
      | _ -> stuck "a boolean connective on a non-boolean")
  | Texp_apply (f, args) ->
      let args =
        List.map args ~f:(function
          | Nolabel, Arg a -> a
          | _ -> stuck "a labelled or omitted argument")
      in
      let vs = eval_list st env args in
      let fv = eval st env f in
      List.fold vs ~init:fv ~f:(apply st)
  | Texp_match (scrut, cases, [], _) ->
      let v = eval st env scrut in
      match_cases st env
        (List.map cases ~f:(fun c ->
             match split_pattern c.c_lhs with
             | Some p, None -> (p, c.c_guard, c.c_rhs)
             | _ -> stuck "an exception case in a match"))
        v
  | Texp_tuple es -> VTuple (eval_list st env (List.map es ~f:snd))
  | Texp_construct (_, cd, args) -> construct cd (eval_list st env args)
  | Texp_ifthenelse (c, t, eo) -> (
      match eval st env c with
      | VBool true -> eval st env t
      | VBool false -> (
          match eo with Some e -> eval st env e | None -> VCon ("()", []))
      | _ -> stuck "a condition that is not a boolean")
  | Texp_sequence (a, b) ->
      ignore (eval st env a : value);
      eval st env b
  | Texp_assert (cond, _) -> (
      match eval st env cond with
      | VBool true -> VCon ("()", [])
      | _ -> stuck "an assertion that does not hold")
  | _ -> stuck "an expression this evaluator does not interpret"

let eval_structure st (str : structure) =
  List.fold str.str_items ~init:String.Map.empty ~f:(fun env item ->
      match item.str_desc with
      | Tstr_value (Nonrecursive, vbs) ->
          let vs = List.map vbs ~f:(fun vb -> eval st env vb.vb_expr) in
          List.fold2_exn vbs vs ~init:env ~f:(fun acc vb v ->
              match match_pat acc vb.vb_pat v with
              | Some acc -> acc
              | None -> stuck "a match failure in a top-level [let]")
      | Tstr_value (Recursive, vbs) -> rec_bind ~depth:st.depth env vbs
      | Tstr_eval (e, _) ->
          ignore (eval st env e : value);
          env
      | Tstr_primitive _ | Tstr_type _ | Tstr_attribute _ ->
          (* an external stays unbound: a use of it is refused *)
          env
      | _ -> stuck "a structure item this evaluator does not interpret")

(** Values and refinements *)

let rec to_avalue = function
  | VInt n -> AValue.Int n
  | VBool b -> AValue.Bool b
  | VNum (q, false) -> AValue.Real q
  | VNum (_, true) | VZero ->
      stuck "an approximate number passed to a function argument"
  | VCon (c, vs) -> AValue.DTCons (c, [], List.map vs ~f:to_avalue)
  | VTuple vs -> AValue.TupleCons (List.map vs ~f:to_avalue)
  | _ -> stuck "a value that is not first order"

let rec of_avalue = function
  | AValue.Int n -> VInt n
  | AValue.Bool b -> VBool b
  | AValue.Real q -> VNum (q, false)
  | AValue.DTCons (c, _, vs) -> VCon (c, List.map vs ~f:of_avalue)
  | AValue.TupleCons vs -> VTuple (List.map vs ~f:of_avalue)
  | _ -> stuck "a value of a sort the evaluator does not represent"

let rec term_of_avalue sort v =
  match (sort, v) with
  | LO.T_int.SInt, AValue.Int n -> LO.T_int.mk_int n
  | LO.T_real.SReal, AValue.Real q -> LO.T_real.mk_real q
  | LO.T_bool.SBool, AValue.Bool b -> LO.T_bool.make b
  | LO.T_tuple.STuple sorts, AValue.TupleCons vs
    when List.length sorts = List.length vs ->
      LO.T_tuple.mk_tuple_cons sorts (List.map2_exn sorts vs ~f:term_of_avalue)
  | LO.T_dt.SDT dt, AValue.DTCons (c, _, vs) -> (
      match LO.Datatype.look_up_cons dt c with
      | Some cons ->
          let sorts = LO.Datatype.sorts_of_cons dt cons in
          if List.length sorts <> List.length vs then
            stuck "a constructor value of another arity";
          LO.T_dt.mk_cons dt c (List.map2_exn sorts vs ~f:term_of_avalue)
      | None -> stuck "a constructor of another datatype")
  | _ -> stuck "a value of a sort the evaluator does not represent as a term"

type ctx = { mutable z3_left : int }

(* the variables of [phi] bound by [env] to tuples replaced by their values
   as terms, and the projections so exposed reduced ([Evaluator.eval_term]
   does not evaluate a projection, while [Evaluator.simplify] reduces one of
   a tuple term) *)
let expose_tuples env phi =
  let sub =
    Set.fold (LO.Formula.term_sort_env_of phi) ~init:Map.Poly.empty
      ~f:(fun acc (x, sort) ->
        match (sort, Map.Poly.find env x) with
        | LO.T_tuple.STuple _, Some v -> (
            match term_of_avalue sort v with
            | t -> Map.Poly.set acc ~key:x ~data:t
            | exception Stuck _ -> acc)
        | _ -> acc)
  in
  if Map.Poly.is_empty sub then phi
  else Ast.Evaluator.simplify (LO.Formula.subst sub phi)

(* whether the closed (under [env]) formula [phi] holds: [Some b] when
   [Evaluator] decides it, [None] otherwise *)
let holds env phi =
  if not (Set.is_empty (LO.Formula.pvs_of phi)) then None
  else
    match Ast.Evaluator.eval ~env (expose_tuples env phi) with
    | b -> Some b
    | exception exn_ when not (Common.Timer.is_async exn_) -> None

(* whether [phi] is valid once the variables [env] binds are replaced by
   their values (the others universally quantified), decided by Z3; [false]
   when not decided *)
let valid ctx env phi =
  match
    Set.fold (LO.Formula.term_sort_env_of phi) ~init:Map.Poly.empty
      ~f:(fun acc (x, sort) ->
        match Map.Poly.find env x with
        | Some v -> Map.Poly.set acc ~key:x ~data:(term_of_avalue sort v)
        | None -> acc)
  with
  | exception Stuck _ -> false
  | sub ->
      let phi = LO.Formula.subst sub phi in
      if
        ctx.z3_left <= 0
        || (not (Set.is_empty (LO.Formula.pvs_of phi)))
        || Z3Smt.Z3interface.may_not_return phi
      then false
      else (
        ctx.z3_left <- ctx.z3_left - 1;
        match
          Z3Smt.Z3interface.decide_valid ~timeout:(Some 2000) ~id:None
            (LO.get_fenv ()) phi
        with
        | `Valid -> true
        | _ -> false
        | exception exn_ when not (Common.Timer.is_async exn_) -> false)

(* Whether every arithmetic term of [phi] that mentions one of the real
   variables [ws] is affine over the reals, each [w] in [ws] occurring only
   with a constant coefficient (no product of two variables, no [abs], no
   division by a variable, nothing the polynomial normal form does not
   read).  Why: the refutation asks Z3 whether every finite [w >= v]
   violates [phi], while the true value may be infinity; when the atoms are
   affine in [ws], each atom's truth value is constant once the components
   are large enough, so a violation by every large finite value is a
   violation at infinity under the limit reading of the model.  For other
   refinements the step from the finite question to the extended value is
   not argued, so they are refused. *)
let affine_in ws phi =
  let wset =
    Set.Poly.of_list
      (List.filter_map ws ~f:(function
        | LO.Term.Var (x, _, _) -> Some x
        | _ -> None))
  in
  let term_ok t =
    Set.is_empty (Set.inter (LO.Term.tvs_of t) wset)
    ||
    match LO.Term.sort_of t with
    | LO.T_real.SReal -> (
        match
          Ast.Normalizer.linear_real_monomials_of (AValue.Real Q.one) t
        with
        | affine ->
            Map.Poly.for_alli affine ~f:(fun ~key ~data:_ ->
                match key with
                | None | Some (LO.Term.Var _) -> true
                | Some _ -> false)
        | exception exn_ when not (Common.Timer.is_async exn_) -> false)
    | _ -> false
  in
  let pos, neg = LO.Formula.atoms_of phi in
  Set.for_all (Set.union pos neg) ~f:(function
    | LO.Atom.True _ | LO.Atom.False _ -> true
    | LO.Atom.App (LO.Predicate.Psym _, args, _) -> List.for_all args ~f:term_ok
    | atom -> Set.is_empty (Set.inter (LO.Atom.tvs_of atom) wset))

(* a value type's refinement, with its binder, as one formula over the
   binder (a tuple's components read through projections) *)
let rec refinement_of (t : Rtype.t) =
  match t with
  | Rtype.RGeneral (_, sort, (x, phi)) -> (x, sort, phi)
  | Rtype.RTuple (ts, (x, phi)) ->
      let parts = List.map ts ~f:refinement_of in
      let sorts = List.map parts ~f:(fun (_, s, _) -> s) in
      let xt = LO.Term.mk_var x (LO.T_tuple.STuple sorts) in
      let comps =
        List.mapi parts ~f:(fun i (xi, _, phi_i) ->
            LO.Formula.subst
              (Map.Poly.singleton xi (LO.T_tuple.mk_tuple_sel sorts xt i))
              phi_i)
      in
      (x, LO.T_tuple.STuple sorts, LO.Formula.and_of (phi :: comps))
  | _ -> stuck "a refinement of a value that is not first order"

let satisfies env (t : Rtype.t) av =
  let x, _, phi = refinement_of t in
  holds (Map.Poly.set env ~key:x ~data:av) phi

(* candidate values of [x : sort] read off [phi]: the values of the terms
   [t] of its atoms [x = t] (and [$proj(i, x) = t]), largest first, then
   zero *)
let candidates env x sort phi =
  let pos, neg = LO.Formula.atoms_of phi in
  let eqs =
    List.filter_map
      (Set.to_list (Set.union pos neg))
      ~f:(function
        | LO.Atom.App (LO.Predicate.Psym LO.T_bool.Eq, [ a; b ], _) ->
            Some (a, b)
        | _ -> None)
  in
  let value_of t =
    match Ast.Evaluator.eval_term ~env t with
    | v -> Some v
    | exception exn_ when not (Common.Timer.is_async exn_) -> None
  in
  let is_x = function
    | LO.Term.Var (y, _, _) -> Ast.Ident.tvar_equal x y
    | _ -> false
  in
  let sel_of = function
    | LO.Term.FunApp (LO.T_tuple.TupleSel (_, i), [ t ], _) when is_x t ->
        Some i
    | _ -> None
  in
  let whole =
    List.filter_map eqs ~f:(fun (a, b) ->
        if is_x a then value_of b else if is_x b then value_of a else None)
  in
  let desc vs =
    List.dedup_and_sort vs ~compare:(fun a b ->
        match (a, b) with
        | AValue.Real p, AValue.Real q -> Q.compare q p
        | AValue.Int p, AValue.Int q -> Z.compare q p
        | _ -> Stdlib.compare a b)
  in
  let rec zero = function
    | LO.T_real.SReal -> Some (AValue.Real Q.zero)
    | LO.T_int.SInt -> Some (AValue.Int Z.zero)
    | LO.T_bool.SBool -> Some (AValue.Bool false)
    | LO.T_tuple.STuple ss ->
        Option.map
          (Option.all (List.map ss ~f:zero))
          ~f:(fun vs -> AValue.TupleCons vs)
    | LO.T_dt.SDT dt when String.equal (LO.Datatype.name_of dt) "unit" ->
        Some (AValue.DTCons ("()", [], []))
    | _ -> None
  in
  let comps =
    match sort with
    | LO.T_tuple.STuple ss ->
        let per =
          List.mapi ss ~f:(fun i s ->
              desc
                (List.filter_map eqs ~f:(fun (a, b) ->
                     match (sel_of a, sel_of b) with
                     | Some j, _ when j = i -> value_of b
                     | _, Some j when j = i -> value_of a
                     | _ -> None)
                @ Option.to_list (zero s)))
        in
        let rec product = function
          | [] -> [ [] ]
          | vs :: rest ->
              let tails = product rest in
              List.concat_map vs ~f:(fun v ->
                  List.map tails ~f:(fun t -> v :: t))
        in
        List.map
          (List.take (product per) max_candidates)
          ~f:(fun vs -> AValue.TupleCons vs)
    | _ -> []
  in
  desc whole @ comps @ Option.to_list (zero sort)

(* the function argument of type [t] (curried, first-order parameters and
   result) as a value: at each call the first candidate decided to satisfy
   the result refinement (see the header) *)
let function_argument env (t : Rtype.t) =
  let rec params acc = function
    | Rtype.RArrow (y, t, c, _) -> (
        (match t with
        | Rtype.RGeneral _ | Rtype.RTuple _ -> ()
        | _ -> stuck "a function argument with a higher-order parameter");
        let acc = (y, t) :: acc in
        match c.Rtype.val_type with
        | Rtype.RArrow _ -> params acc c.val_type
        | r -> (List.rev acc, r))
    | _ -> stuck "an argument that is not first order"
  in
  let ps, res = params [] t in
  let rx, rsort, rphi = refinement_of res in
  let memo =
    Hashtbl.Poly.create ()
    (* global-ok: local to one function-argument value of one run, not module state *)
  in
  let call args =
    let avs = List.map args ~f:to_avalue in
    match Hashtbl.find memo avs with
    | Some v -> v
    | None ->
        let env', inside =
          List.fold2_exn ps avs ~init:(env, Some true)
            ~f:(fun (env, d) (y, t) av ->
              let d =
                match (d, satisfies env t av) with
                | Some true, r -> r
                | Some false, _ | _, Some false -> Some false
                | None, _ -> None
              in
              (Map.Poly.set env ~key:y ~data:av, d))
        in
        let cands = candidates env' rx rsort rphi in
        let v =
          match inside with
          | None ->
              stuck "a call of a function argument not decided in its domain"
          | Some false -> (
              match List.last cands with
              | Some z -> of_avalue z
              | None -> stuck "no value for a function argument's call")
          | Some true -> (
              match
                List.find cands ~f:(fun c ->
                    match satisfies env' res c with
                    | Some true -> true
                    | _ -> false)
              with
              | Some c -> of_avalue c
              | None ->
                  stuck
                    "no candidate value meets a function argument's result type"
              )
        in
        Hashtbl.set memo ~key:avs ~data:v;
        v
  in
  if List.is_empty ps then stuck "a function argument of no parameter";
  VNative (List.length ps, [], call)

(* candidate first-order inputs for [y : t], decided to satisfy [t] *)
let first_order_inputs env (t : Rtype.t) =
  let x, sort, phi = refinement_of t in
  let defaults =
    match sort with
    | LO.T_int.SInt ->
        List.map [ 0; 1; -1; 2; -2; 3; -3 ] ~f:(fun n ->
            AValue.Int (Z.of_int n))
    | LO.T_real.SReal -> [ AValue.Real Q.one; AValue.Real Q.zero ]
    | LO.T_bool.SBool -> [ AValue.Bool true; AValue.Bool false ]
    | _ -> []
  in
  candidates env x sort phi @ defaults
  |> List.dedup_and_sort ~compare:Stdlib.compare
  |> List.filter ~f:(fun v ->
      match satisfies (Map.Poly.set env ~key:x ~data:v) t v with
      | Some true -> true
      | _ -> false)

let has_expectation_mode (str : structure) =
  List.exists str.str_items ~f:(fun it ->
      match it.str_desc with
      | Tstr_attribute
          {
            attr_name = { txt = "mode"; _ };
            attr_payload =
              Parsetree.PStr
                [
                  {
                    pstr_desc =
                      Pstr_eval
                        ( {
                            pexp_desc =
                              Pexp_constant
                                { pconst_desc = Pconst_string (s, _, _); _ };
                            _;
                          },
                          _ );
                    _;
                  };
                ];
            _;
          } ->
          String.equal s "hfl_prop_as_expectation"
      | _ -> false)

let top_level_ids (str : structure) name =
  List.concat_map str.str_items ~f:(fun it ->
      match it.str_desc with
      | Tstr_value (_, vbs) ->
          List.concat_map vbs ~f:(fun vb ->
              List.filter (pat_bound_idents vb.vb_pat) ~f:(fun id ->
                  String.equal (Ident.name id) name))
      | _ -> [])

let rec str_of_av = function
  | AValue.DTCons ("()", _, []) -> "()"
  | AValue.DTCons ("[]", _, []) -> "[]"
  | AValue.DTCons ("::", _, [ x; xs ]) -> str_of_av x ^ " :: " ^ str_of_av xs
  | AValue.TupleCons vs ->
      "(" ^ String.concat ~sep:", " (List.map vs ~f:str_of_av) ^ ")"
  | v -> AValue.str_of v

let rec str_of_result = function
  | VNum (q, _) -> Q.to_string q
  | VZero -> "0"
  | VTuple vs ->
      "(" ^ String.concat ~sep:", " (List.map vs ~f:str_of_result) ^ ")"
  | _ -> "?"

(* the components of a result value against the result's sort, as real
   lower bounds; [None] when the result is not an expectation *)
let rec lower_bounds sort v =
  match (sort, v) with
  | LO.T_real.SReal, VNum (q, _) -> Some [ q ]
  | LO.T_real.SReal, VZero -> Some [ Q.zero ]
  | LO.T_tuple.STuple ss, VTuple vs when List.length ss = List.length vs ->
      Option.map
        (Option.all (List.map2_exn ss vs ~f:lower_bounds))
        ~f:List.concat
  | LO.T_tuple.STuple ss, VZero ->
      lower_bounds sort (VTuple (List.map ss ~f:(fun _ -> VZero)))
  | _ -> None

type outcome = {
  found : string list option;  (** the evidence lines, when refuted *)
  depth_reached : int;
  inputs : int;
  steps : int;
  why_not : string option;  (** why the search stopped without a refutation *)
}

let refute ~(program : structure) ~fname ~(rty : Rtype.t) =
  let fail why = Error why in
  if not (has_expectation_mode program) then
    fail "not in the mode hfl_prop_as_expectation"
  else
    match top_level_ids program fname with
    | [ fid ] -> (
        match
          let rec go acc = function
            | Rtype.RArrow (y, t, c, _) -> (
                if not (Rtype.is_pure_cont c.Rtype.cont_eff) then
                  stuck "a computation type with a control effect";
                let acc = (y, t) :: acc in
                match c.val_type with
                | Rtype.RArrow _ -> go acc c.val_type
                | r -> (List.rev acc, r))
            | (Rtype.RGeneral _ | Rtype.RTuple _) as r -> (List.rev acc, r)
            | _ -> stuck "an assertion of another shape"
          in
          go [] rty
        with
        | exception Stuck why -> fail why
        | args, result -> (
            match refinement_of result with
            | exception Stuck why -> fail why
            | rx, rsort, rphi -> (
                let ctx = { z3_left = max_z3_questions } in
                let st = { steps = 0; limit = step_limit; depth = 0 } in
                (* the inputs: first-order values decided to satisfy their
                   refinements, a function argument as a value built once its
                   earlier binders are known *)
                let rec inputs env = function
                  | [] -> [ (env, []) ]
                  | (y, (Rtype.RArrow _ as t)) :: rest ->
                      List.map (inputs env rest) ~f:(fun (env', vs) ->
                          (env', `Fun (y, t) :: vs))
                  | (y, t) :: rest ->
                      List.concat_map (first_order_inputs env t) ~f:(fun v ->
                          List.map
                            (inputs (Map.Poly.set env ~key:y ~data:v) rest)
                            ~f:(fun (env', vs) -> (env', `Val v :: vs)))
                in
                match inputs Map.Poly.empty args with
                | exception Stuck why -> fail why
                | ins -> (
                    let ins = List.take ins max_inputs in
                    let neg = LO.Formula.mk_neg rphi in
                    let refutes env v =
                      match lower_bounds rsort v with
                      | None -> false
                      | Some qs ->
                          (* a tuple result is read through fresh real
                             components, so that neither [Evaluator] nor Z3
                             meets a projection of a tuple variable *)
                          let comps, neg =
                            match rsort with
                            | LO.T_tuple.STuple ss ->
                                let ws =
                                  List.map ss ~f:(fun s ->
                                      LO.Term.mk_var
                                        (Ast.Ident.mk_fresh_tvar ())
                                        s)
                                in
                                ( ws,
                                  Ast.Evaluator.simplify
                                    (LO.Formula.subst
                                       (Map.Poly.singleton rx
                                          (LO.T_tuple.mk_tuple_cons ss ws))
                                       neg) )
                            | _ -> ([ LO.Term.mk_var rx rsort ], neg)
                          in
                          let at_v =
                            match rsort with
                            | LO.T_tuple.STuple _ ->
                                AValue.TupleCons
                                  (List.map qs ~f:(fun q -> AValue.Real q))
                            | _ -> AValue.Real (List.hd_exn qs)
                          in
                          if List.length comps <> List.length qs then false
                          else if not (affine_in comps neg) then false
                          else if
                            (* a refinement that holds at the approximant
                               itself is not refuted: no question to Z3 *)
                            not
                              (Poly.equal
                                 (holds
                                    (Map.Poly.set env ~key:rx ~data:at_v)
                                    rphi)
                                 (Some false))
                          then false
                          else
                            let lower =
                              LO.Formula.and_of
                              @@ List.map2_exn comps qs ~f:(fun c q ->
                                  LO.Formula.mk_atom
                                    (LO.T_real.mk_rgeq c (LO.T_real.mk_real q)))
                            in
                            valid ctx env (LO.Formula.mk_imply lower neg)
                    in
                    let why_not = ref None in
                    (* depth by depth, every input at each; a depth at which
                       no input returned a value ends the search, since what
                       stopped them (a construct refused) recurs deeper *)
                    let rec deepen n =
                      if n > max_depth then None
                      else
                        let returned = ref 0 in
                        let rec each = function
                          | [] -> if !returned = 0 then None else deepen (n + 1)
                          | (env, vs) :: rest -> (
                              st.depth <- n;
                              match
                                let genv = eval_structure st program in
                                let f = value_of_path genv (Path.Pident fid) in
                                let argv =
                                  List.map vs ~f:(function
                                    | `Val v -> of_avalue v
                                    | `Fun (_, t) -> function_argument env t)
                                in
                                List.fold argv ~init:f ~f:(apply st)
                              with
                              | exception Stuck why ->
                                  why_not := Some why;
                                  each rest
                              | exception Out_of_steps ->
                                  why_not := Some "the step bound";
                                  None
                              | v ->
                                  incr returned;
                                  if refutes env v then
                                    Some
                                      ( n,
                                        [
                                          sprintf
                                            "  approximant at unfolding depth \
                                             %d: %s %s = %s (exact rational, a \
                                             lower bound of the expectation)"
                                            n fname
                                            (String.concat ~sep:" "
                                               (List.map vs ~f:(function
                                                 | `Val v -> str_of_av v
                                                 | `Fun _ -> "<fun>")))
                                            (str_of_result v);
                                          sprintf
                                            "  every value at least that \
                                             violates the result refinement %s \
                                             (Z3: valid); each function \
                                             argument <fun> returns, at each \
                                             call, the first value read off \
                                             its result refinement that \
                                             satisfies it"
                                            (LO.Formula.str_of rphi);
                                        ] )
                                  else each rest)
                        in
                        each ins
                    in
                    match deepen 1 with
                    | Some (n, lines) ->
                        Ok
                          {
                            found = Some lines;
                            depth_reached = n;
                            inputs = List.length ins;
                            steps = st.steps;
                            why_not = None;
                          }
                    | None ->
                        Ok
                          {
                            found = None;
                            depth_reached = st.depth;
                            inputs = List.length ins;
                            steps = st.steps;
                            why_not = !why_not;
                          }))))
    | ids ->
        fail
          (sprintf "%s is bound %d times at the top level" fname
             (List.length ids))
