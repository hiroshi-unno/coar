(* Bounded concrete evaluation of an RCaml input program: the search for a run
   that violates a refinement-type assertion.

   What it is for.  A refutation of RCaml's constraints shows only that the
   program has no refinement typing; outside the fragment where the
   constraints are complete that is not evidence of a failing run (a safe
   higher-order program can be untypable).  This module looks for the run
   itself: it executes the program on small inputs and reports a run that
   fails.  A failing run so found is a violation whatever the type system's
   completeness, because it is an execution of the program (the check rests
   on the evaluator's faithfulness to OCaml's call-by-value semantics, not on
   the constraints).  Finding none says nothing: the search is bounded.

   [find_violation ~program ~fname ~rty] reads the assertion
   [type_of(fname) <: rty].  [rty] must be a curried function type
   [(x1:T1) -> C1], [C1 = (x2:T2) -> C2], ..., whose argument types [Ti] are
   first order (integers, booleans, tuples and algebraic datatypes over
   them) or first-order functions (below), whose computation types have no
   control effect ([cont_eff] is [Pure]) and whose final value type is the
   result type.  Inputs are the values of the [Ti] up to a size bound,
   enumerated by increasing total size and kept only when each satisfies its
   refinement, evaluated with [Evaluator] on the value read as a term under
   the earlier arguments' binders (an argument whose refinement cannot be
   decided is not used).  Integer constants of the solver's refutation, when
   given ([seeds]), and of the library's bounds out of the enumeration's
   reach ([library_seeds]), are tried first as the integer arguments' values;
   that changes only the order, since every input is checked and run alike.

   A function-typed argument [(y1:S1) -> ... -> (yk:Sk) -> T] with first-order
   [Si] and [T], no control effect and an unrefined function value ranges
   over a small grammar of candidates: constant functions, projections of a
   parameter of the result's base type, a parameter plus or minus a
   constant, and the program's own top-level functions of that OCaml type
   whose bodies are pure by syntax (no state, no operation, no library value
   outside the arithmetic and comparisons).  The argument's type is a
   contract, checked at every call of the candidate during the run: a call
   whose arguments are decided to lie in the parameter types must return a
   result decided to lie in [T], or the run is dropped ([Contract_broken]);
   a call outside the parameter types may return anything.  So a reported run
   calls the candidate only on inputs where it meets the contract, and the
   function that agrees with it on those calls and diverges elsewhere is a
   value of the argument's type (partial correctness admits divergence) on
   which the program runs the same way: the run is a run on an input of the
   argument types.  A refinement naming a function argument's binder is
   refused.

   For each input the whole structure is evaluated afresh (so a run never
   sees another run's store), [fname]'s top-level binding is applied to the
   inputs, and the outcome is classified.  A run *fails* when
   - an [assert] fails ([Assert_failure] escapes), [Division_by_zero]
     escapes, or the [Invalid_argument "Random.int"] of a [Random.int] call
     whose bound is outside [0 < n <= 2^30 - 1] escapes (the constraint
     generator encodes the three as failures: an assertion, a divisor's
     non-zeroness and the bound's range are obligations);
   - an operation of the program's own effect type is performed and not
     handled, or a value of the program's own [exn] variant is raised and not
     caught, and no computation type along [rty] lists that name in its
     operation signature (nor has an open one);
   - the result is decided to lie outside the result type's refinement
     (a function-typed result is never checked; a refinement the evaluator
     cannot decide on the value is not a failure, nor is one whose rendering
     as an OCaml predicate, printed with the run so that a native replay
     can evaluate it on the result it computes, is the constant [true]).
   Nothing else is a failure: another escaping exception ([Failure],
   [Not_found], a declared [exception]), an escaping [shift], a pattern-match
   failure, a construct this evaluator does not interpret, a run over its
   step bound, a top-level item that does not return.  Each of these ends the
   run without a verdict ([Stuck]).

   Semantics implemented (OCaml 5's, with RCaml's declared effect interface):
   integers are mathematical (RCaml's reading, under which [valid] is given
   too), [/] and [mod] truncate as OCaml's do; a run whose arithmetic leaves
   OCaml's native integer range, or an input outside it, is not reported, so
   that a reported run computes natively what it computes here; application, tuple, record and
   constructor arguments are evaluated right to left as native OCaml does;
   [&&] and [||] short-circuit; [ref], [!], [:=] act on a shared store, so a
   continuation resumed twice sees the store as the first resumption left it,
   as in OCaml.  The declared externals [perform], [continue], [try_with],
   [match_with], [raise] (and [Stdlib.raise]) have their OCaml 5 meaning with
   deep handlers: [continue k v] resumes the captured computation under the
   same handler, [effc] answering [None] forwards the operation to the next
   handler, [exnc] catches what the handled computation raises of the
   program's own [exn] variant (a predefined exception the evaluator raises,
   such as [Division_by_zero] of [/], passes it, as OCaml's does a handler
   of a different type), [retc] its value.  Continuations are multi-shot, as in the calculus RCaml implements
   (an OCaml run would raise [Continuation_already_resumed] on a second
   resumption; such a run is reported as a run of RCaml's language).  [shift]
   and [shift0] capture up to the nearest [reset]; for [shift] the body runs
   inside the delimiter, for [shift0] outside, and a captured continuation is
   a function that reinstates the delimiter.  An external with no known
   meaning and a result of type [int], [bool] or [unit] is a
   nondeterministic input, as RCaml's constraints read it (its result is
   unconstrained); [Random.int n] draws from [0, n) for [0 < n <= 2^30 - 1]
   and raises [Invalid_argument "Random.int"] otherwise, as OCaml's does.  Such choices are enumerated depth first within the run bound.
   The evaluator is implemented in continuation-passing style: an evaluation
   returns an [answer] to the nearest delimiter (a value, a raised exception,
   a performed operation or a [shift] with the continuation up to that
   delimiter), and handlers and [reset] interpret the answer.

   What is refused before any run: an assertion whose type is not of the
   shape above, a structure with a [[@@@mode]], [[@@@constraints]] or
   [[@@@smtlib2]] annotation (they change what the assertion means), an
   [[@@@rtype]] annotation in a program with an unknown external (it may
   assume a contract of that external, which an arbitrary choice would
   break), and a [fname] bound more than once at the top level.

   Bounds are shapes, not clocks: a run stops after [step_limit] evaluation
   steps, the search after [total_step_limit] steps, [max_inputs] accepted
   inputs, [max_runs_per_input] choice sequences per input and inputs of
   total size at most [max_size] (an integer [n] has size [|n|], a
   constructor application one more than its arguments; a constant
   candidate function its value's size, a projection 0, an offset [d] [|d|],
   a program function 1), before them at most [max_seeded_inputs] inputs
   from at most [max_seeds] seeds.  A refinement the
   evaluator of formulas cannot decide on concrete values goes to Z3 at most
   [max_z3_questions] times per search, only in a shape known to return
   ([may_not_return]), each question also under Z3's own 2 s budget. *)

open Core
open Typedtree
module LO = Ast.LogicOld
module AValue = Ast.Value
module Rtype = Ast.Rtype

exception Stuck of string
exception Out_of_steps

let stuck fmt = ksprintf (fun s -> raise (Stuck s)) fmt

(* the bounds of the search; see the header *)
let step_limit = 200_000
let total_step_limit = 4_000_000
let max_inputs = 400
let max_runs_per_input = 32
let max_size = 8
let max_handler_depth = 5_000
let max_z3_questions = 64

(* the integers a nondeterministic [int] choice ranges over, in order *)
let int_choices = List.map [ 0; 1; -1; 2; -2; 3; -3 ] ~f:Z.of_int

type prim =
  | Named of string
  | Nondet of string * [ `Int | `Bool | `Unit ] * bool
      (** an external with no known meaning, by name, result type and
          whether it is read as a pure function (see [exec_prim]) *)
  | Native of string * (value list -> (value -> answer) -> answer)
      (** a function given by its implementation here, by name: a candidate
          function argument of the asserted function (see [candidate_value]) *)

and value =
  | VInt of Z.t
  | VBool of bool
  | VStr of string
  | VChar of char
  | VCon of string * value list
      (** a constructor of a variant type, the unit value [()] included *)
  | VExt of string * value list * bool
      (** a constructor of an extensible type (an exception), and whether it is
          predefined *)
  | VTuple of value list
  | VRecord of (string * value ref) array
  | VClo of closure
  | VPrim of prim * int * value list
      (** a primitive of the given arity applied to fewer arguments *)
  | VCont of (value -> (value -> answer) -> answer)
      (** a captured continuation, which reinstates its delimiter *)

and closure = {
  mutable cenv : env;
  params : function_param list;
  body : function_body;
}

and env = value String.Map.t

(* what an evaluation returns to the nearest delimiter *)
and answer =
  | Done of value
  | Raise of value
  | Perform of value * (value -> answer)
  | Shift of bool (* [shift0] *) * value * (value -> answer)

(* An integer result of the program's arithmetic.  The evaluator's integers
   are mathematical, a native run's wrap at OCaml's [max_int]; a run whose
   arithmetic leaves the native range is not a run of the native program, so
   it is not reported (the run ends without a verdict).  Every reported run
   then computes the same integers natively, which a native replay checks *)
let native_int n =
  if Z.fits_int n then VInt n
  else stuck "an integer outside OCaml's native range (a native run wraps)"

let done_k v = Done v
let unit_v = VCon ("()", [])

(* The watch for a looping run (searched only for an assertion whose
   infinite-trace effect is [false], i.e. a termination specification).
   Each full application of a closure, once the asserted function has been
   applied, is recorded with the code it runs and the environment it runs
   in, while it has not returned.  [epoch] counts the steps after which the
   rest of a call's evaluation may depend on more than its code, its
   environment, the store's contents and the choices it makes: a write to
   the store, an exception raised, an operation performed, a [shift], a
   handler or delimiter installed, a continuation resumed.  A call of the
   same code in an equal environment, made while an earlier one is still
   running and with no such step since it began, is a loop: from the second
   call the evaluation can repeat the same steps, with the same choices,
   forever (the argument is under [Looping]). *)
type lasso_entry = {
  l_body : function_body;
  l_env : env;
  l_epoch : int;
  l_nchosen : int;
  l_steps : int;
  mutable l_live : bool;
}

type watch = {
  mutable epoch : int;
  mutable nchosen : int;
  mutable skip : int;
      (** recurrences still to pass over before one is reported (a witness
          check's second round passes over the first) *)
  calls : (string, lasso_entry list) Hashtbl.t;
      (** the calls not yet returned, by the printed first-order argument of
          their last application (empty for a higher-order one) *)
}

(* A looping run, found by the watch: a call of the code at [line] whose
   last argument is [arg] recurs within its own evaluation [loop_steps]
   evaluation steps later, having made [loop_choices] of the run's
   nondeterministic choices since; the first [stem_choices] choices lead
   from the asserted call to the first of the two calls.  Why it is a
   witness of an infinite run: the evaluation from a call depends only on
   its code, its environment, the store and the choices made, as long as no
   step counted by [epoch] is taken (no step looks at the context the call
   was made in or changes the store); the two calls agree on all four when
   the same choices are made again, so the steps from the second call to a
   third are those from the first to the second, and so on.  Each repetition
   takes at least one step, so the run is infinite. *)
exception
  Looping of {
    line : int;
    arg : string;
    stem_choices : int;
    loop_choices : int;
    loop_steps : int;
  }

(* the state of one run: the step count, the choices to replay ([prefix])
   and those made ([trail], newest first, with the number of alternatives) *)
type state = {
  mutable steps : int;
  prefix : int array;
  mutable pos : int;
  mutable trail : (int * int) list;
  mutable depth : int;
  mutable chosen : value list;  (** the values chosen, newest first *)
  mutable lasso : watch option;
      (** the looping-run watch, when one is searched for *)
  forced : value array option;
      (** under a witness check, the values the choices must take, in order
          (see [pick]) *)
  all_pure : bool;
      (** every external of unknown meaning is read as a pure function, as
          the constraint generator reads it under [external_determinism =
          Pure] (an external with [[@@pure]] is read so in any case) *)
  mutable pure_calls : (string * value list * value) list;
      (** the calls of pure externals made so far in this run: name,
          arguments, result (see [exec_prim]) *)
}

let tick st =
  st.steps <- st.steps + 1;
  if st.steps > step_limit then raise Out_of_steps

let choose st n =
  let i = if st.pos < Array.length st.prefix then st.prefix.(st.pos) else 0 in
  st.pos <- st.pos + 1;
  st.trail <- (i, n) :: st.trail;
  i

let chosen st v =
  st.chosen <- v :: st.chosen;
  Option.iter st.lasso ~f:(fun w -> w.nchosen <- w.nchosen + 1);
  v

(* a step after which a call's evaluation may depend on its context or the
   store may have changed (see [watch]) *)
let effect_point st = Option.iter st.lasso ~f:(fun w -> w.epoch <- w.epoch + 1)

(* [f ()] one handler level deeper (the non-tail calls of the evaluator) *)
let nested st f =
  st.depth <- st.depth + 1;
  if st.depth > max_handler_depth then stuck "handlers nested too deeply";
  let r = f () in
  st.depth <- st.depth - 1;
  r

(** Printing, in OCaml syntax where the value has one *)

let rec str_of_value = function
  | VInt n -> if Z.(lt n zero) then "(" ^ Z.to_string n ^ ")" else Z.to_string n
  | VBool b -> Bool.to_string b
  | VStr s -> sprintf "%S" s
  | VChar c -> sprintf "%C" c
  | VCon ("()", []) -> "()"
  | VCon ("[]", []) -> "[]"
  | VCon ("::", [ _; _ ]) as v -> (
      let rec elems acc = function
        | VCon ("::", [ x; tl ]) -> elems (x :: acc) tl
        | VCon ("[]", []) -> Some (List.rev acc)
        | _ -> None
      in
      match (v, elems [] v) with
      | _, Some xs ->
          "[" ^ String.concat ~sep:"; " (List.map xs ~f:str_of_value) ^ "]"
      | VCon (_, [ x; tl ]), None ->
          "(" ^ str_of_value x ^ " :: " ^ str_of_value tl ^ ")"
      | _ -> assert false)
  | VCon (c, []) | VExt (c, [], _) -> c
  | VCon (c, [ v ]) | VExt (c, [ v ], _) -> "(" ^ c ^ " " ^ str_of_value v ^ ")"
  | VCon (c, vs) | VExt (c, vs, _) ->
      "(" ^ c ^ " ("
      ^ String.concat ~sep:", " (List.map vs ~f:str_of_value)
      ^ "))"
  | VTuple vs ->
      "(" ^ String.concat ~sep:", " (List.map vs ~f:str_of_value) ^ ")"
  | VRecord fs ->
      "{ "
      ^ String.concat ~sep:"; "
          (Array.to_list
          @@ Array.map fs ~f:(fun (l, r) -> l ^ " = " ^ str_of_value !r))
      ^ " }"
  | VClo _ | VPrim _ | VCont _ -> "<fun>"

(** The interpreter *)

let key id = Ident.unique_name id
let bind env id v = Map.set env ~key:(key id) ~data:v
let path_is p q = Path.same p q

let type_is ty p =
  match Types.get_desc ty with
  | Types.Tconstr (q, _, _) -> path_is q p
  | _ -> false

(* the meaning of a value of [Stdlib], by name, with its arity *)
let stdlib_prims =
  String.Map.of_alist_exn
    [
      ("Stdlib.+", 2);
      ("Stdlib.-", 2);
      ("Stdlib.*", 2);
      ("Stdlib./", 2);
      ("Stdlib.mod", 2);
      ("Stdlib.~-", 1);
      ("Stdlib.~+", 1);
      ("Stdlib.abs", 1);
      ("Stdlib.succ", 1);
      ("Stdlib.pred", 1);
      ("Stdlib.min", 2);
      ("Stdlib.max", 2);
      ("Stdlib.=", 2);
      ("Stdlib.<>", 2);
      ("Stdlib.<", 2);
      ("Stdlib.>", 2);
      ("Stdlib.<=", 2);
      ("Stdlib.>=", 2);
      ("Stdlib.==", 2);
      ("Stdlib.!=", 2);
      ("Stdlib.compare", 2);
      ("Stdlib.not", 1);
      ("Stdlib.&&", 2);
      ("Stdlib.||", 2);
      ("Stdlib.ref", 1);
      ("Stdlib.!", 1);
      ("Stdlib.:=", 2);
      ("Stdlib.incr", 1);
      ("Stdlib.decr", 1);
      ("Stdlib.fst", 1);
      ("Stdlib.snd", 1);
      ("Stdlib.ignore", 1);
      ("Stdlib.raise", 1);
      ("Stdlib.raise_notrace", 1);
      ("Stdlib.failwith", 1);
      ("Stdlib.invalid_arg", 1);
      ("Stdlib.Random.int", 1);
    ]

(* the externals RCaml reads as its effect interface, with their arities *)
let keyword_arity = function
  | "perform" | "raise" | "shift" | "shift0" | "reset" -> Some 1
  | "continue" -> Some 2
  | "try_with" | "match_with" -> Some 3
  | _ -> None

let rec arrow_arity ty =
  match Types.get_desc ty with
  | Types.Tarrow (_, _, t2, _) ->
      let n, res = arrow_arity t2 in
      (n + 1, res)
  | Types.Tpoly (t, _) -> arrow_arity t
  | _ -> (0, ty)

(* whether the external [vd] carries the attribute [[@@pure]]: the
   constraint generator reads it as a pure total function *)
let has_pure_attribute (vd : value_description) =
  List.exists vd.val_attributes ~f:(fun a ->
      String.equal a.Parsetree.attr_name.txt "pure")

(* [pure]: the external is read as a pure function (see [exec_prim]) *)
let prim_of_external ~pure (vd : value_description) =
  let name = vd.val_name.txt in
  match keyword_arity name with
  | Some n -> VPrim (Named name, n, [])
  | None -> (
      let n, res = arrow_arity vd.val_val.val_type in
      let kind =
        if type_is res Predef.path_int then Some `Int
        else if type_is res Predef.path_bool then Some `Bool
        else if type_is res Predef.path_unit then Some `Unit
        else None
      in
      if n = 0 then stuck "the external value %s" name
      else
        match kind with
        | Some kind -> VPrim (Nondet (name, kind, pure), n, [])
        | None -> stuck "the external %s, whose result is not a base value" name
      )

(* the ghost instantiation [GhostParams] declares is not unknown: its value
   is never read by the program, so any integer is a faithful reading; nor
   are the choices the exception rewrite declares for an external that
   raises, whose meaning is exactly "any value of the type, at each call" *)
let is_unknown_external (vd : value_description) =
  Option.is_none (keyword_arity vd.val_name.txt)
  && (not (String.equal vd.val_name.txt GhostParams.inst_name))
  && not (ExnSyntax.is_choice_external vd.val_name.txt)

let exn_v name = VExt (name, [], true)

(* what OCaml's [Random.int n] raises for a bound outside [0 < n <= 2^30 - 1]
   (its check is [n > 0x3FFFFFFF || n <= 0]); [failure_of] and
   [toplevel_failure] match this value by its shape *)
let random_int_invalid = VExt ("Invalid_argument", [ VStr "Random.int" ], true)

let value_of_const : Asttypes.constant -> value = function
  | Const_int n -> VInt (Z.of_int n)
  | Const_char c -> VChar c
  | Const_string (s, _, _) -> VStr s
  | _ -> stuck "a constant that is not an integer, character or string"

let const_matches (c : Asttypes.constant) v =
  match (c, v) with
  | Const_int n, VInt m -> Z.equal (Z.of_int n) m
  | Const_char c, VChar d -> Char.equal c d
  | Const_string (s, _, _), VStr t -> String.equal s t
  | _ -> stuck "a constant pattern against a value of another kind"

(* OCaml's structural comparison on first-order values; [stuck] where OCaml
   raises (a functional value) or where the order between two constructors
   would need their declaration order *)
let rec compare_values a b =
  match (a, b) with
  | VInt x, VInt y -> Z.compare x y
  | VBool x, VBool y -> Bool.compare x y
  | VStr x, VStr y -> String.compare x y
  | VChar x, VChar y -> Char.compare x y
  | VCon (c, xs), VCon (d, ys) | VExt (c, xs, _), VExt (d, ys, _) ->
      if String.equal c d then compare_lists xs ys
      else stuck "the order of two different constructors"
  | VTuple xs, VTuple ys -> compare_lists xs ys
  | VRecord xs, VRecord ys ->
      compare_lists
        (Array.to_list @@ Array.map xs ~f:(fun (_, r) -> !r))
        (Array.to_list @@ Array.map ys ~f:(fun (_, r) -> !r))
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
  | VCon (c, xs), VCon (d, ys) | VExt (c, xs, _), VExt (d, ys, _) ->
      String.equal c d
      && List.length xs = List.length ys
      && List.for_all2_exn xs ys ~f:equal_values
  | VTuple xs, VTuple ys ->
      List.length xs = List.length ys && List.for_all2_exn xs ys ~f:equal_values
  | _ -> compare_values a b = 0

(* The equality of two values as parts of a configuration: equal values
   make the evaluation that reads them take the same steps, provided the
   store is not written (a record's or a reference's contents are compared,
   not its location, which only a write or physical equality could
   observe, and physical equality on a boxed value is not interpreted).
   Closures are equal when they are one closure or run the same code in
   equal environments; [d] bounds how many closures and records deep the
   comparison goes (a recursive closure's environment holds the closure
   itself), and answers [false] beyond it.  So [true] implies equality as
   configurations, and [false] says nothing. *)
let rec same_value d a b =
  phys_equal a b
  ||
  match (a, b) with
  | VInt x, VInt y -> Z.equal x y
  | VBool x, VBool y -> Bool.equal x y
  | VStr x, VStr y -> String.equal x y
  | VChar x, VChar y -> Char.equal x y
  | VCon (c, xs), VCon (c', ys) | VExt (c, xs, _), VExt (c', ys, _) ->
      String.equal c c' && same_values d xs ys
  | VTuple xs, VTuple ys -> same_values d xs ys
  | VRecord xs, VRecord ys ->
      d > 0
      && Array.length xs = Array.length ys
      && Array.for_all2_exn xs ys ~f:(fun (l, r) (l', r') ->
          String.equal l l' && same_value (d - 1) !r !r')
  | VClo c1, VClo c2 ->
      phys_equal c1 c2
      || d > 0 && phys_equal c1.body c2.body
         && phys_equal c1.params c2.params
         && same_env (d - 1) c1.cenv c2.cenv
  | VPrim (p, n, xs), VPrim (q, m, ys) ->
      n = m
      && (match (p, q) with
        | Named a, Named b | Nondet (a, _, _), Nondet (b, _, _) ->
            String.equal a b
        | Native _, Native _ -> phys_equal p q
        | _ -> false)
      && same_values d xs ys
  | _ -> false

and same_values d xs ys =
  List.length xs = List.length ys && List.for_all2_exn xs ys ~f:(same_value d)

and same_env d e1 e2 = phys_equal e1 e2 || Map.equal (same_value d) e1 e2

let max_closure_depth = 8

(* The next nondeterministic choice among [n] alternatives, the [i]th being
   [mk i].  Outside a witness check, [choose]'s.  Under a witness check
   ([forced]), the value the witness gives for this choice, which must be one
   of the [n] alternatives: a witness that names another value, or has no
   value left, makes the run stuck, so a checked run takes exactly the
   witness's choices and no default one. *)
let pick st n mk =
  match st.forced with
  | None -> mk (choose st n)
  | Some vs -> (
      if st.pos >= Array.length vs then
        stuck "the witness has no value left for choice %d" (st.pos + 1);
      let v = vs.(st.pos) in
      match
        List.find (List.init n ~f:Fn.id) ~f:(fun i ->
            compare_values (mk i) v = 0)
      with
      | None ->
          stuck "the witness's choice %d, %s, is not one of its %d alternatives"
            (st.pos + 1) (str_of_value v) n
      | Some i ->
          st.pos <- st.pos + 1;
          st.trail <- (i, n) :: st.trail;
          mk i)

let rec is_first_order = function
  | VInt _ | VBool _ | VStr _ | VChar _ -> true
  | VCon (_, vs) | VExt (_, vs, _) | VTuple vs ->
      List.for_all vs ~f:is_first_order
  | _ -> false

let line_of_body = function
  | Tfunction_body e -> e.exp_loc.loc_start.pos_lnum
  | Tfunction_cases { loc; _ } -> loc.loc_start.pos_lnum

let rec match_pat env (p : pattern) v =
  match (p.pat_desc, v) with
  | Tpat_any, _ -> Some env
  | Tpat_var (id, _, _), _ -> Some (bind env id v)
  | Tpat_alias (p', id, _, _, _), _ -> match_pat (bind env id v) p' v
  | Tpat_constant c, _ -> if const_matches c v then Some env else None
  | Tpat_tuple ps, VTuple vs ->
      if List.exists ps ~f:(fun (l, _) -> Option.is_some l) then
        stuck "a labelled tuple pattern";
      match_list env (List.map ps ~f:snd) vs
  | Tpat_construct (_, cd, ps, _), VBool b ->
      if List.is_empty ps && String.equal cd.cstr_name (Bool.to_string b) then
        Some env
      else None
  | Tpat_construct (_, cd, ps, _), (VCon (c, vs) | VExt (c, vs, _)) ->
      if String.equal cd.cstr_name c then match_list env ps vs else None
  | Tpat_record (fields, _), VRecord arr ->
      List.fold fields ~init:(Some env) ~f:(fun acc (_, lbl, p) ->
          match acc with
          | None -> None
          | Some env ->
              if lbl.lbl_pos >= Array.length arr then
                stuck "a record pattern of another type";
              match_pat env p !(snd arr.(lbl.lbl_pos)))
  | Tpat_or (p1, p2, _), _ -> (
      match match_pat env p1 v with
      | Some env -> Some env
      | None -> match_pat env p2 v)
  | ( ( Tpat_tuple _ | Tpat_construct _ | Tpat_record _ | Tpat_variant _
      | Tpat_array _ | Tpat_lazy _ ),
      _ ) ->
      stuck "a pattern this evaluator does not interpret, or an ill-typed value"

and match_list env ps vs =
  if List.length ps <> List.length vs then
    stuck "a constructor pattern of another arity";
  List.fold2_exn ps vs ~init:(Some env) ~f:(fun acc p v ->
      match acc with None -> None | Some env -> match_pat env p v)

let field_of h name =
  match h with
  | VRecord fs -> (
      match Array.find fs ~f:(fun (l, _) -> String.equal l name) with
      | Some (_, r) -> Some !r
      | None -> None)
  | _ -> stuck "a handler that is not a record"

let construct (cd : Data_types.constructor_description) vs =
  if type_is cd.cstr_res Predef.path_bool then
    VBool (String.equal cd.cstr_name "true")
  else
    match cd.cstr_tag with
    | Cstr_extension (p, _) ->
        let predef =
          match p with Path.Pident id -> Ident.is_predef id | _ -> false
        in
        VExt (cd.cstr_name, vs, predef)
    | _ -> VCon (cd.cstr_name, vs)

let int_arg = function
  | VInt n -> n
  | _ -> stuck "an integer operation on a non-integer"

let rec apply st f v k =
  tick st;
  match f with
  | VClo c -> apply_closure st c v k
  | VPrim (p, arity, args) ->
      let args = args @ [ v ] in
      if List.length args < arity then k (VPrim (p, arity, args))
      else exec_prim st p args k
  | VCont c ->
      effect_point st;
      c v k
  | _ -> stuck "an application of a value that is not a function"

and apply_closure st c v k =
  match c.params with
  | p :: ps -> (
      let env = bind_param c.cenv p v in
      match (ps, c.body) with
      | [], Tfunction_body e ->
          enter st c.body env v k (fun k -> eval st env e k)
      | _ -> k (VClo { cenv = env; params = ps; body = c.body }))
  | [] -> (
      match c.body with
      | Tfunction_cases { cases; param; _ } ->
          let env = bind c.cenv param v in
          enter st c.body env v k (fun k ->
              match_cases st env
                (List.map cases ~f:(fun c -> (c.c_lhs, c.c_guard, c.c_rhs)))
                v k
                ~fail:(fun () -> stuck "a match failure"))
      | Tfunction_body _ -> stuck "a function without parameters")

(* a full application of the code [body] in the environment [env] (its
   last argument [v]), evaluated by [run] with the continuation it is given;
   under the looping-run watch it is first compared with the calls still
   running, and recorded as running until it returns *)
and enter st body env v k run =
  match st.lasso with
  | None -> run k
  | Some w ->
      let key = if is_first_order v then str_of_value v else "" in
      let bucket =
        List.filter
          (Option.value ~default:[] (Hashtbl.find w.calls key))
          ~f:(fun e -> e.l_live && e.l_epoch = w.epoch)
      in
      (match
         List.find bucket ~f:(fun e ->
             phys_equal e.l_body body && same_env max_closure_depth e.l_env env)
       with
      | Some _ when w.skip > 0 -> w.skip <- w.skip - 1
      | Some e ->
          raise
            (Looping
               {
                 line = line_of_body body;
                 arg = str_of_value v;
                 stem_choices = e.l_nchosen;
                 loop_choices = w.nchosen - e.l_nchosen;
                 loop_steps = st.steps - e.l_steps;
               })
      | None -> ());
      let e =
        {
          l_body = body;
          l_env = env;
          l_epoch = w.epoch;
          l_nchosen = w.nchosen;
          l_steps = st.steps;
          l_live = true;
        }
      in
      Hashtbl.set w.calls ~key ~data:(e :: bucket);
      run (fun r ->
          e.l_live <- false;
          k r)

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

and match_cases st env cases v k ~fail =
  match cases with
  | [] -> fail ()
  | (p, guard, rhs) :: rest -> (
      match match_pat env p v with
      | None -> match_cases st env rest v k ~fail
      | Some env' -> (
          match guard with
          | None -> eval st env' rhs k
          | Some g ->
              eval st env' g (function
                | VBool true -> eval st env' rhs k
                | VBool false -> match_cases st env rest v k ~fail
                | _ -> stuck "a guard that is not a boolean")))

and exec_prim st p args k =
  let cmp f = function
    | [ a; b ] -> k (VBool (f (compare_values a b)))
    | _ -> assert false
  in
  match (p, args) with
  | Native (_, f), _ -> f args k
  | Nondet (name, kind, true), _ -> (
      (* A pure external is one function for the whole run: a call with
         arguments it was called with before returns the earlier result and
         makes no choice, and a call with new arguments chooses as an
         oracle's does and is remembered.  So every run is a run of the
         program under the function that agrees with the run's calls, and a
         failing run is a violation under a pure external too; a run that
         gave two calls with equal arguments different results would not
         be. *)
      match
        List.find st.pure_calls ~f:(fun (n, xs, _) ->
            String.equal n name
            && List.length xs = List.length args
            && List.for_all2_exn xs args ~f:(fun a b -> compare_values a b = 0))
      with
      | Some (_, _, v) -> k v
      | None ->
          exec_prim st (Nondet (name, kind, false)) args (fun v ->
              st.pure_calls <- (name, args, v) :: st.pure_calls;
              k v))
  | Nondet (_, `Int, false), _ ->
      k
        (chosen st
           (pick st (List.length int_choices) (fun i ->
                VInt (List.nth_exn int_choices i))))
  | Nondet (_, `Bool, false), _ ->
      k (chosen st (pick st 2 (fun i -> VBool (i = 1))))
  | Nondet (_, `Unit, false), _ -> k unit_v
  | Named name, _ -> (
      match (name, args) with
      | "Stdlib.+", [ a; b ] -> k (native_int Z.(int_arg a + int_arg b))
      | "Stdlib.-", [ a; b ] -> k (native_int Z.(int_arg a - int_arg b))
      | "Stdlib.*", [ a; b ] -> k (native_int Z.(int_arg a * int_arg b))
      | "Stdlib./", [ a; b ] ->
          let b = int_arg b in
          if Z.equal b Z.zero then (
            effect_point st;
            Raise (exn_v "Division_by_zero"))
          else k (native_int (Z.div (int_arg a) b))
      | "Stdlib.mod", [ a; b ] ->
          let b = int_arg b in
          if Z.equal b Z.zero then (
            effect_point st;
            Raise (exn_v "Division_by_zero"))
          else k (VInt (Z.rem (int_arg a) b))
      | "Stdlib.~-", [ a ] -> k (native_int (Z.neg (int_arg a)))
      | "Stdlib.~+", [ a ] -> k (VInt (int_arg a))
      | "Stdlib.abs", [ a ] -> k (native_int (Z.abs (int_arg a)))
      | "Stdlib.succ", [ a ] -> k (native_int (Z.succ (int_arg a)))
      | "Stdlib.pred", [ a ] -> k (native_int (Z.pred (int_arg a)))
      | "Stdlib.min", [ a; b ] -> k (if compare_values a b <= 0 then a else b)
      | "Stdlib.max", [ a; b ] -> k (if compare_values a b >= 0 then a else b)
      | "Stdlib.=", [ a; b ] -> k (VBool (equal_values a b))
      | "Stdlib.<>", [ a; b ] -> k (VBool (not (equal_values a b)))
      | ("Stdlib.==" | "Stdlib.!="), [ a; b ] -> (
          (* physical equality agrees with structural equality only on
             immediate values *)
          match (a, b) with
          | (VInt _ | VBool _ | VChar _ | VCon (_, [])), _ ->
              let e = equal_values a b in
              k (VBool (if String.equal name "Stdlib.==" then e else not e))
          | _ -> stuck "physical equality on a boxed value")
      | "Stdlib.<", _ -> cmp (fun c -> c < 0) args
      | "Stdlib.>", _ -> cmp (fun c -> c > 0) args
      | "Stdlib.<=", _ -> cmp (fun c -> c <= 0) args
      | "Stdlib.>=", _ -> cmp (fun c -> c >= 0) args
      | "Stdlib.compare", [ a; b ] ->
          k
            (VInt
               (Z.of_int (Int.clamp_exn (compare_values a b) ~min:(-1) ~max:1)))
      | "Stdlib.not", [ VBool b ] -> k (VBool (not b))
      | "Stdlib.&&", [ VBool a; VBool b ] -> k (VBool (a && b))
      | "Stdlib.||", [ VBool a; VBool b ] -> k (VBool (a || b))
      | "Stdlib.ref", [ v ] -> k (VRecord [| ("contents", ref v) |])
      | "Stdlib.!", [ VRecord [| (_, r) |] ] -> k !r
      | "Stdlib.:=", [ VRecord [| (_, r) |]; v ] ->
          effect_point st;
          r := v;
          k unit_v
      | "Stdlib.incr", [ VRecord [| (_, r) |] ] ->
          effect_point st;
          r := native_int (Z.succ (int_arg !r));
          k unit_v
      | "Stdlib.decr", [ VRecord [| (_, r) |] ] ->
          effect_point st;
          r := native_int (Z.pred (int_arg !r));
          k unit_v
      | "Stdlib.fst", [ VTuple [ a; _ ] ] -> k a
      | "Stdlib.snd", [ VTuple [ _; b ] ] -> k b
      | "Stdlib.ignore", [ _ ] -> k unit_v
      | ("Stdlib.raise" | "Stdlib.raise_notrace" | "raise"), [ e ] ->
          effect_point st;
          Raise e
      | "Stdlib.failwith", [ s ] ->
          effect_point st;
          Raise (VExt ("Failure", [ s ], true))
      | "Stdlib.invalid_arg", [ s ] ->
          effect_point st;
          Raise (VExt ("Invalid_argument", [ s ], true))
      | "Stdlib.Random.int", [ a ] ->
          let n = int_arg a in
          if Z.(leq n zero || gt n (of_int 0x3FFFFFFF)) then (
            effect_point st;
            Raise random_int_invalid)
          else
            let m = if Z.(lt n (of_int 8)) then Z.to_int n else 8 in
            k (chosen st (pick st m (fun i -> VInt (Z.of_int i))))
      | "perform", [ op ] ->
          effect_point st;
          Perform (op, k)
      | "continue", [ VCont c; v ] ->
          effect_point st;
          c v k
      | "try_with", [ f; a; h ] -> (
          effect_point st;
          match field_of h "effc" with
          | Some effc ->
              handle st ~retc:None ~exnc:None ~effc
                (nested st (fun () -> apply st f a done_k))
                k
          | None -> stuck "a handler without effc")
      | "match_with", [ f; a; h ] -> (
          effect_point st;
          match (field_of h "retc", field_of h "exnc", field_of h "effc") with
          | (Some _ as retc), (Some _ as exnc), Some effc ->
              handle st ~retc ~exnc ~effc
                (nested st (fun () -> apply st f a done_k))
                k
          | _ -> stuck "a handler without retc, exnc or effc")
      | "shift", [ f ] ->
          effect_point st;
          Shift (false, f, k)
      | "shift0", [ f ] ->
          effect_point st;
          Shift (true, f, k)
      | "reset", [ th ] ->
          effect_point st;
          delimit st (nested st (fun () -> apply st th unit_v done_k)) k
      | _ -> stuck "the primitive %s on these arguments" name)

(* the answer of a computation run under a handler, given to [k].  A
   predefined exception raised by the evaluator itself ([Division_by_zero] of
   [/] and [mod], [Assert_failure], [Failure] and [Invalid_argument] of the
   library) passes a declared [exnc] unhandled: the program's handlers take
   values of its own [exn] variant, and wherever one of them can catch such
   an exception the exception syntax has already rewritten the library call
   into a raise of that variant's constructor, so a predefined value reaching
   [exnc] is one no clause of it names (applying [exnc] to it left the run
   stuck on a match failure, where OCaml propagates the exception). *)
and handle st ~retc ~exnc ~effc ans k =
  let again ans k = nested st (fun () -> handle st ~retc ~exnc ~effc ans k) in
  match ans with
  | Done v -> ( match retc with None -> k v | Some r -> apply st r v k)
  | Raise (VExt (_, _, true)) -> ans
  | Raise e -> ( match exnc with None -> Raise e | Some h -> apply st h e k)
  | Perform (op, k') ->
      apply st effc op (function
        | VCon ("None", []) -> Perform (op, fun v -> again (k' v) k)
        | VCon ("Some", [ g ]) ->
            apply st g (VCont (fun v kk -> again (k' v) kk)) k
        | _ -> stuck "an effect clause that returned no option")
  | Shift (z, f, k') -> Shift (z, f, fun v -> again (k' v) k)

(* the answer of a computation run under [reset], given to [k] *)
and delimit st ans k =
  let again ans k = nested st (fun () -> delimit st ans k) in
  match ans with
  | Done v -> k v
  | Raise e -> Raise e
  | Perform (op, k') -> Perform (op, fun v -> again (k' v) k)
  | Shift (zero, f, k') ->
      let kv = VCont (fun v kk -> again (k' v) kk) in
      if zero then apply st f kv k else again (apply st f kv done_k) k

(* an exception-catching construct: [on_value] for a value, [on_exn] for a
   raised exception; operations and [shift]s pass through and resume inside *)
and catch st ans ~on_value ~on_exn =
  let again ans = nested st (fun () -> catch st ans ~on_value ~on_exn) in
  match ans with
  | Done v -> on_value v
  | Raise e -> on_exn e
  | Perform (op, k') -> Perform (op, fun v -> again (k' v))
  | Shift (z, f, k') -> Shift (z, f, fun v -> again (k' v))

and eval_list st env es k =
  (* right to left, as native OCaml evaluates arguments *)
  let rec go acc = function
    | [] -> k acc
    | e :: rest -> eval st env e (fun v -> go (v :: acc) rest)
  in
  go [] (List.rev es)

and value_of_path env path =
  match path with
  | Path.Pident id -> (
      match Map.find env (key id) with
      | Some v -> v
      | None -> stuck "the unbound identifier %s" (Ident.name id))
  | _ -> (
      let name = Path.name path in
      match Map.find stdlib_prims name with
      | Some n -> VPrim (Named name, n, [])
      | None -> stuck "the library value %s" name)

and rec_bind env (vbs : value_binding list) =
  let clos =
    List.map vbs ~f:(fun vb ->
        match (vb.vb_pat.pat_desc, vb.vb_expr.exp_desc) with
        | Tpat_var (id, _, _), Texp_function (params, body) ->
            (id, { cenv = env; params; body })
        | _ -> stuck "a [let rec] of something other than a function")
  in
  let env =
    List.fold clos ~init:env ~f:(fun env (id, c) -> bind env id (VClo c))
  in
  List.iter clos ~f:(fun (_, c) -> c.cenv <- env);
  env

and eval st env (e : expression) k =
  tick st;
  match e.exp_desc with
  | Texp_ident (path, _, _) -> k (value_of_path env path)
  | Texp_constant c -> k (value_of_const c)
  | Texp_let (Nonrecursive, vbs, body) ->
      eval_list st env
        (List.map vbs ~f:(fun vb -> vb.vb_expr))
        (fun vs ->
          let env' =
            List.fold2_exn vbs vs ~init:env ~f:(fun acc vb v ->
                match match_pat acc vb.vb_pat v with
                | Some acc -> acc
                | None -> stuck "a match failure in a [let]")
          in
          eval st env' body k)
  | Texp_let (Recursive, vbs, body) -> eval st (rec_bind env vbs) body k
  | Texp_function (params, body) -> k (VClo { cenv = env; params; body })
  | Texp_apply
      ( ({ exp_desc = Texp_ident (p, _, _); _ } as _f),
        [ (Nolabel, Arg a); (Nolabel, Arg b) ] )
    when String.equal (Path.name p) "Stdlib.&&"
         || String.equal (Path.name p) "Stdlib.||" ->
      let is_and = String.equal (Path.name p) "Stdlib.&&" in
      eval st env a (function
        | VBool x ->
            if Bool.equal x is_and then eval st env b k else k (VBool x)
        | _ -> stuck "a boolean connective on a non-boolean")
  | Texp_apply (f, args) ->
      let args =
        List.map args ~f:(function
          | Nolabel, Arg a -> a
          | _ -> stuck "a labelled or omitted argument")
      in
      eval_list st env args (fun vs ->
          eval st env f (fun fv ->
              let rec go fv = function
                | [] -> k fv
                | v :: rest -> apply st fv v (fun r -> go r rest)
              in
              go fv vs))
  | Texp_match (scrut, cases, [], _) ->
      let split =
        List.map cases ~f:(fun c ->
            let vp, ep = split_pattern c.c_lhs in
            (vp, ep, c.c_guard, c.c_rhs))
      in
      let value_cases =
        List.filter_map split ~f:(fun (vp, _, g, r) ->
            Option.map vp ~f:(fun p -> (p, g, r)))
      in
      let exn_cases =
        List.filter_map split ~f:(fun (_, ep, g, r) ->
            Option.map ep ~f:(fun p -> (p, g, r)))
      in
      let on_value v =
        match_cases st env value_cases v k ~fail:(fun () ->
            stuck "a match failure")
      in
      if List.is_empty exn_cases then eval st env scrut on_value
      else
        catch st
          (nested st (fun () -> eval st env scrut done_k))
          ~on_value
          ~on_exn:(fun ex ->
            match_cases st env exn_cases ex k ~fail:(fun () -> Raise ex))
  | Texp_match (_, _, _ :: _, _) -> stuck "an effect case in a match"
  | Texp_try (body, cases, []) ->
      effect_point st;
      catch st
        (nested st (fun () -> eval st env body done_k))
        ~on_value:k
        ~on_exn:(fun ex ->
          match_cases st env
            (List.map cases ~f:(fun c -> (c.c_lhs, c.c_guard, c.c_rhs)))
            ex k
            ~fail:(fun () -> Raise ex))
  | Texp_try (_, _, _ :: _) -> stuck "an effect case in a try"
  | Texp_tuple es ->
      if List.exists es ~f:(fun (l, _) -> Option.is_some l) then
        stuck "a labelled tuple";
      eval_list st env (List.map es ~f:snd) (fun vs -> k (VTuple vs))
  | Texp_construct (_, cd, args) ->
      eval_list st env args (fun vs -> k (construct cd vs))
  | Texp_record { fields; extended_expression; _ } ->
      let overridden =
        Array.to_list fields
        |> List.filter_map ~f:(fun (lbl, def) ->
            match def with
            | Overridden (_, e) -> Some (lbl.Data_types.lbl_pos, e)
            | Kept _ -> None)
      in
      eval_list st env (List.map overridden ~f:snd) (fun vs ->
          let build base =
            k
              (VRecord
                 (Array.mapi fields ~f:(fun i (lbl, _) ->
                      let v =
                        match
                          List.find_mapi overridden ~f:(fun j (pos, _) ->
                              if pos = lbl.Data_types.lbl_pos then
                                Some (List.nth_exn vs j)
                              else None)
                        with
                        | Some v -> v
                        | None -> (
                            match base with
                            | Some (VRecord arr) when i < Array.length arr ->
                                !(snd arr.(i))
                            | _ -> stuck "a record update of another type")
                      in
                      (lbl.lbl_name, ref v))))
          in
          match extended_expression with
          | None -> build None
          | Some e0 -> eval st env e0 (fun b -> build (Some b)))
  | Texp_field (e1, _, lbl) ->
      eval st env e1 (function
        | VRecord arr when lbl.lbl_pos < Array.length arr ->
            k !(snd arr.(lbl.lbl_pos))
        | _ -> stuck "a field of a value that is not such a record")
  | Texp_setfield (e1, _, lbl, e2) ->
      eval st env e2 (fun v2 ->
          eval st env e1 (function
            | VRecord arr when lbl.lbl_pos < Array.length arr ->
                effect_point st;
                snd arr.(lbl.lbl_pos) := v2;
                k unit_v
            | _ -> stuck "a field of a value that is not such a record"))
  | Texp_ifthenelse (c, t, eo) ->
      eval st env c (function
        | VBool true -> eval st env t k
        | VBool false -> (
            match eo with Some e -> eval st env e k | None -> k unit_v)
        | _ -> stuck "a condition that is not a boolean")
  | Texp_sequence (a, b) -> eval st env a (fun _ -> eval st env b k)
  | Texp_while (c, b) ->
      let rec loop () =
        eval st env c (function
          | VBool true -> eval st env b (fun _ -> loop ())
          | VBool false -> k unit_v
          | _ -> stuck "a condition that is not a boolean")
      in
      loop ()
  | Texp_for (id, _, lo, hi, dir, body) ->
      eval st env lo (fun lo ->
          eval st env hi (fun hi ->
              let lo = int_arg lo and hi = int_arg hi in
              let rec loop i =
                let continues =
                  match dir with Upto -> Z.leq i hi | Downto -> Z.geq i hi
                in
                if not continues then k unit_v
                else
                  eval st (bind env id (VInt i)) body (fun _ ->
                      loop
                        (match dir with Upto -> Z.succ i | Downto -> Z.pred i))
              in
              loop lo))
  | Texp_assert (cond, _) ->
      eval st env cond (function
        | VBool true -> k unit_v
        | VBool false ->
            effect_point st;
            Raise (exn_v "Assert_failure")
        | _ -> stuck "an assertion that is not a boolean")
  | _ -> stuck "an expression this evaluator does not interpret"

(* a top-level item's evaluation that did not return a value, with what it
   answered instead (an escaping exception, an unhandled operation, an
   escaping [shift]) *)
exception Toplevel_failure of answer

(* the top-level environment after evaluating [str]'s items in order, each
   passed to [on_item] before its evaluation; an item whose evaluation does
   not return a value ends the run.  The bindings of one
   [let ... and ...] are evaluated left to right, as OCaml's native and
   bytecode compilers do *)
let eval_structure ?(on_item = fun (_ : structure_item) -> ()) st
    (str : structure) =
  let closed env e =
    match eval st env e done_k with
    | Done v -> v
    | a -> raise (Toplevel_failure a)
  in
  List.fold str.str_items ~init:String.Map.empty ~f:(fun env item ->
      on_item item;
      match item.str_desc with
      | Tstr_value (Nonrecursive, vbs) ->
          let vs =
            List.map vbs ~f:(fun vb ->
                match eval st env vb.vb_expr done_k with
                | Done v -> v
                | a -> raise (Toplevel_failure a))
          in
          List.fold2_exn vbs vs ~init:env ~f:(fun acc vb v ->
              match match_pat acc vb.vb_pat v with
              | Some acc -> acc
              | None -> stuck "a match failure in a top-level [let]")
      | Tstr_value (Recursive, vbs) -> rec_bind env vbs
      | Tstr_eval (e, _) ->
          ignore (closed env e : value);
          env
      | Tstr_primitive vd -> (
          match
            prim_of_external
              ~pure:
                ((st.all_pure && not (ExnSyntax.is_choice_external vd.val_name.txt))
                || has_pure_attribute vd)
              vd
          with
          | v -> bind env vd.val_id v
          | exception Stuck _ -> env (* refused when it is used *))
      | Tstr_type _ | Tstr_attribute _ | Tstr_exception _ -> env
      | _ -> stuck "a structure item this evaluator does not interpret")

(** Values and refinements *)

let rec to_value = function
  | VInt n -> AValue.Int n
  | VBool b -> AValue.Bool b
  | VCon (c, vs) -> AValue.DTCons (c, [], List.map vs ~f:to_value)
  | VTuple vs -> AValue.TupleCons (List.map vs ~f:to_value)
  | _ -> stuck "a value that is not first order"

let rec of_value = function
  | AValue.Int n -> VInt n
  | AValue.Bool b -> VBool b
  | AValue.DTCons (c, _, vs) -> VCon (c, List.map vs ~f:of_value)
  | AValue.TupleCons vs -> VTuple (List.map vs ~f:of_value)
  | _ -> stuck "a value of a sort the evaluator does not represent"

type decision = Yes | No | Undecided

let both a b =
  match (a, b) with No, _ | _, No -> No | Yes, Yes -> Yes | _ -> Undecided

(* what one search's refinement decisions read and spend *)
type refine_ctx = {
  mutable z3_questions_left : int;
      (** the Z3 questions still allowed ([max_z3_questions] at the start) *)
  toplevel_names : String.Set.t;
      (** the names the program binds at the top level: a refinement may name
          one, and RCaml's constraints then constrain it by that binding's type,
          which a question to Z3 here would not know *)
  closed_only : bool;
      (** decide a refinement false only when it is closed under the assertion's
          binders ([decide_formula]) *)
}

(* the term of the first-order value [v] of [sort] *)
let rec term_of_value sort v =
  match (sort, v) with
  | LO.T_int.SInt, AValue.Int n -> LO.T_int.mk_int n
  | LO.T_bool.SBool, AValue.Bool b -> LO.T_bool.make b
  | LO.T_tuple.STuple sorts, AValue.TupleCons vs
    when List.length sorts = List.length vs ->
      LO.T_tuple.mk_tuple_cons sorts (List.map2_exn sorts vs ~f:term_of_value)
  | LO.T_dt.SDT dt, AValue.DTCons (c, _, vs) -> (
      match LO.Datatype.look_up_cons dt c with
      | Some cons ->
          let sorts = LO.Datatype.sorts_of_cons dt cons in
          if List.length sorts <> List.length vs then
            stuck "a constructor value of another arity";
          LO.T_dt.mk_cons dt c (List.map2_exn sorts vs ~f:term_of_value)
      | None -> stuck "a constructor of another datatype")
  | _ -> stuck "a value of a sort the evaluator does not represent as a term"

(* Whether the refinement [phi] holds under [env], which binds every free
   variable of [phi] the assertion binds (the argument binders and the
   refined value).  First by [Evaluator] on the values; where it cannot
   evaluate (a variable [env] does not bind, a construct it does not
   evaluate), by Z3 on [phi] with the values substituted as terms: a
   variable left free is universally quantified, as in the subtyping
   constraint the assertion stands for, so the refinement fails exactly
   when the substituted formula is not valid.  Not when a variable left free
   names a top-level binding of the program, whose own type would constrain
   it there.  Z3 is asked only a question whose shape is known to return.
   With [closed_only], a refinement with a variable left free is decided
   [Yes] or [Undecided], never [No]: Z3 answered both [z = (u, v) => v = []]
   and [z = (u, v) => v <> []] (with [u], [v] universally quantified) not
   valid on the result [((), [])], so the first made a safe program's run a
   counterexample and its verdict a wrong [invalid].  The search asked
   before any solving (a program with ghost parameters, or any program under
   [run_search_first]) sets it, since there every safe program is searched; the search after a refutation does not,
   keeping the convictions it made before (on the second formula the answer
   is right), where a safe program reaches it only when the constraints are
   refuted. *)
let decide_formula ctx env phi =
  let ask phi =
    ctx.z3_questions_left <- ctx.z3_questions_left - 1;
    Z3Smt.Z3interface.decide_valid ~timeout:(Some 2000) ~id:None
      (LO.get_fenv ()) phi
  in
  (* A name of the refinement must be one variable of one sort: the
     refinement parser infers sorts over the whole formula, so a name used
     in two atoms ([z = (u, v) => v <> []]) has one sort.  A name still at two
     sorts (an annotation whose inference failed) would be read by Z3 as two
     different constants, and the substituted formula answered for the wrong
     question, so such a refinement is left undecided, as is, for Z3, one
     with a remaining free variable whose sort has a sort variable (Z3 reads
     that sort as uninterpreted, which is not the program's type) *)
  let svs_of sort =
    match LO.Term.svs_of_sort sort with
    | svs -> Some svs
    | exception exn_ when not (Common.Timer.is_async exn_) -> None
  in
  let ground sort =
    match svs_of sort with Some svs -> Set.is_empty svs | None -> false
  in
  let ill_sorted phi =
    let senv = LO.Formula.term_sort_env_of phi in
    Set.length (Set.Poly.map senv ~f:fst) <> Set.length senv
  in
  let has_sort_var phi =
    Set.exists (LO.Formula.term_sort_env_of phi) ~f:(fun (_, sort) ->
        not (ground sort))
  in
  let open_vars =
    ctx.closed_only
    && Set.exists (LO.Formula.tvs_of phi) ~f:(fun x -> not (Map.Poly.mem env x))
  in
  if not (Set.is_empty (LO.Formula.pvs_of phi)) then Undecided
  else if ill_sorted phi then Undecided
  else
    match
      if open_vars then failwith "a variable left free" (* to the Z3 path *)
      else Ast.Evaluator.eval ~env phi
    with
    | b -> if b then Yes else No
    | exception exn_ when not (Common.Timer.is_async exn_) -> (
        match
          Set.fold (LO.Formula.term_sort_env_of phi) ~init:Map.Poly.empty
            ~f:(fun acc (x, sort) ->
              match Map.Poly.find env x with
              | Some v -> Map.Poly.set acc ~key:x ~data:(term_of_value sort v)
              | None -> acc)
        with
        | exception Stuck _ -> Undecided
        | sub -> (
            let phi = LO.Formula.subst sub phi in
            if
              Set.exists (LO.Formula.tvs_of phi) ~f:(fun x ->
                  Set.mem ctx.toplevel_names (Ast.Ident.name_of_tvar x))
            then Undecided
            else if
              ctx.z3_questions_left <= 0 || has_sort_var phi
              || Z3Smt.Z3interface.may_not_return phi
            then Undecided
            else
              match ask phi with
              | `Valid -> Yes
              | `Invalid -> if open_vars then Undecided else No
              | `Undecided _ -> Undecided
              | exception exn_ when not (Common.Timer.is_async exn_) ->
                  Undecided))

let rec is_trivial_val = function
  | Rtype.RGeneral (ps, _, (_, phi)) ->
      LO.Formula.is_true phi && List.for_all ps ~f:is_trivial_val
  | Rtype.RTuple (ts, (_, phi)) ->
      LO.Formula.is_true phi && List.for_all ts ~f:is_trivial_val
  | _ -> false

(* whether [v] is decided to satisfy the value type [t] under [env] (the
   earlier binders); [No] as soon as one refinement is decided false *)
let rec satisfies ctx env (t : Rtype.t) v =
  match t with
  | Rtype.RGeneral (ps, _, (x, phi)) ->
      let top =
        match to_value v with
        | tv -> decide_formula ctx (Map.Poly.set env ~key:x ~data:tv) phi
        | exception Stuck _ -> Undecided
      in
      if List.for_all ps ~f:is_trivial_val then top else both top Undecided
  | Rtype.RTuple (ts, (x, phi)) -> (
      match v with
      | VTuple vs when List.length vs = List.length ts ->
          let top =
            match to_value v with
            | tv -> decide_formula ctx (Map.Poly.set env ~key:x ~data:tv) phi
            | exception Stuck _ -> Undecided
          in
          List.fold2_exn ts vs ~init:top ~f:(fun acc t v ->
              both acc (satisfies ctx env t v))
      | _ -> Undecided)
  | _ -> Undecided

(** The result refinement as an OCaml predicate, for a native check

   A run whose outcome is a result outside the asserted result type rests on
   two decisions: that the program returns that result, which a native
   replay of the run reproduces, and that the result violates the
   refinement, which [satisfies] decides with [Evaluator] or Z3.  So that the
   second need not be trusted either, the refinement is printed with the run
   as an OCaml function [fun coar_r -> e] whose body uses only OCaml's
   syntax, [Stdlib]'s comparisons and connectives and the integer operations
   [coar_add], [coar_sub], [coar_mul], [coar_neg], [coar_abs] (which the
   native replay defines with an overflow check), and the native replay
   applies it to the result it computed.

   The body is an upper approximation of the refinement: whenever the
   refinement holds of a value, so does the body.  Hence a body that is false
   natively shows that the refinement is false.  It is exact (the same truth
   value on every first-order value) when no part of the refinement was
   approximated, and then a body that is true natively contradicts the
   evaluator's decision.  Rendered: integer literals in OCaml's native range,
   [+ - * ~- abs], [= <> < <= > >=], the connectives, constructors of the
   program's datatypes, lists and tuples, the argument binders (replaced by
   their values) and the refined value.  A variable that neither of these
   binds is universally quantified (as in the subtyping constraint the
   assertion stands for), as is one bound by a [forall] in a positive
   position; such a variable is rendered only through the pattern rule:
   in a positive position, [s = p => b] with [p] built of constructors,
   tuples, literals and such variables, each bound by no other use of the
   rule, is [match s with p -> b | _ -> true], which is exact for
   [forall ū. s = p(ū) => b] (and pushing the quantifier to that implication
   is exact under [&&] and [||] in a positive context once every other
   occurrence of [ū] has been approximated away).  Anything else ([/],
   [mod], an [exists], a quantifier in a negative position, a variable named
   outside the rule) is replaced by [true] in a positive position and by
   [false] in a negative one, which keeps the body an upper approximation.
   A tuple type is the conjunction of its own refinement and its
   components'; a datatype's parameter refinements are dropped (conjuncts,
   so dropping them keeps the approximation, and [satisfies] does not decide
   them either).  "Exact" is therefore said of the type's own refinements
   (its top-level one and a tuple's components'): the flag is not cleared
   when a parameter refinement is dropped, which is what a replay needs,
   since [satisfies] never answers [No] on a parameter refinement alone.

   Why a universal bound by the pattern rule cannot make a disjunction's
   rendering false while the disjunction holds for every value: the value
   that falsifies the rule is the one its match binds, fixed by the
   scrutinee, which names no unbound universal; so the falsifying values of
   two disjuncts never depend on each other. *)

type render_scope = {
  values : (Ast.Ident.tvar, AValue.t) Map.Poly.t;
      (** the argument binders, by their values *)
  bound : (Ast.Ident.tvar, string) Map.Poly.t;
      (** the variables an OCaml binder of the rendering stands for *)
  universals : Ast.Ident.tvar Hash_set.Poly.t;
      (** the universally quantified variables the pattern rule may bind *)
  consumed : Ast.Ident.tvar Hash_set.Poly.t;
      (** the universals already bound by one use of the pattern rule *)
  fresh : int ref;
  mutable exact : bool;
}

let render_fresh sc prefix =
  incr sc.fresh;
  sprintf "%s%d" prefix !(sc.fresh)

(* the OCaml literal of a first-order value, when it has one in the native
   range *)
let rec ocaml_of_avalue = function
  | AValue.Int n -> if Z.fits_int n then Some (str_of_value (VInt n)) else None
  | AValue.Bool b -> Some (Bool.to_string b)
  | AValue.TupleCons vs ->
      Option.map (Option.all (List.map vs ~f:ocaml_of_avalue)) ~f:(fun ss ->
          "(" ^ String.concat ~sep:", " ss ^ ")")
  | AValue.DTCons (c, _, vs) ->
      Option.map (Option.all (List.map vs ~f:ocaml_of_avalue)) ~f:(fun ss ->
          ocaml_of_cons c ss)
  | _ -> None

and ocaml_of_cons c = function
  | [] -> c
  | [ a; b ] when String.equal c "::" -> "(" ^ a ^ " :: " ^ b ^ ")"
  | [ a ] -> "(" ^ c ^ " " ^ a ^ ")"
  | ss -> "(" ^ c ^ " (" ^ String.concat ~sep:", " ss ^ "))"

(* the connectives, with the constant [true] folded, so that a rendering
   none of whose parts can be false is the constant [true] itself *)
let r_and a b =
  if String.equal a "true" then b
  else if String.equal b "true" then a
  else "(" ^ a ^ " && " ^ b ^ ")"

let r_or a b =
  if String.equal a "true" || String.equal b "true" then "true"
  else "(" ^ a ^ " || " ^ b ^ ")"

let r_not a =
  if String.equal a "false" then "true"
  else if String.equal a "true" then "false"
  else "(Stdlib.not " ^ a ^ ")"

(* a term as an OCaml expression, exactly, or [None] *)
let rec render_term sc (t : LO.Term.t) =
  let all ts = Option.all (List.map ts ~f:(render_term sc)) in
  match t with
  | LO.Term.Var (x, _, _) -> (
      match Map.Poly.find sc.bound x with
      | Some s -> Some s
      | None -> Option.bind (Map.Poly.find sc.values x) ~f:ocaml_of_avalue)
  | LO.Term.FunApp (LO.T_int.Int n, [], _) ->
      if Z.fits_int n then Some (str_of_value (VInt n)) else None
  | LO.Term.FunApp (LO.T_int.Add, [ a; b ], _) -> app2 sc "coar_add" a b
  | LO.Term.FunApp (LO.T_int.Sub, [ a; b ], _) -> app2 sc "coar_sub" a b
  | LO.Term.FunApp (LO.T_int.Mul, [ a; b ], _) -> app2 sc "coar_mul" a b
  | LO.Term.FunApp (LO.T_int.Neg, [ a ], _) ->
      Option.map (render_term sc a) ~f:(fun s -> "(coar_neg " ^ s ^ ")")
  | LO.Term.FunApp (LO.T_int.Abs, [ a ], _) ->
      Option.map (render_term sc a) ~f:(fun s -> "(coar_abs " ^ s ^ ")")
  | LO.Term.FunApp (LO.T_bool.Formula phi, [], _) ->
      (* a formula used as a boolean value has no polarity: only an exact
         rendering stands for it *)
      let saved = sc.exact in
      sc.exact <- true;
      let s = render_formula sc ~pos:true ~top:false phi in
      let ok = sc.exact in
      sc.exact <- saved;
      if ok then Some s else None
  | LO.Term.FunApp (LO.T_dt.DTCons (c, _, _), ts, _) ->
      Option.map (all ts) ~f:(ocaml_of_cons c)
  | LO.Term.FunApp (LO.T_tuple.TupleCons _, ts, _) ->
      Option.map (all ts) ~f:(fun ss -> "(" ^ String.concat ~sep:", " ss ^ ")")
  | _ -> None

and app2 sc f a b =
  match (render_term sc a, render_term sc b) with
  | Some a, Some b -> Some (sprintf "(%s %s %s)" f a b)
  | _ -> None

(* the OCaml pattern of [p] over universals not yet consumed, each once,
   with the binders it introduces *)
and render_pattern sc (p : LO.Term.t) =
  let used = ref [] in (* global-ok: a local of one call of render_pattern, not module state *)
  let rec go = function
    | LO.Term.Var (x, _, _)
      when Hash_set.mem sc.universals x
           && (not (Hash_set.mem sc.consumed x))
           && (not (Map.Poly.mem sc.bound x))
           && not (List.mem !used x ~equal:Ast.Ident.tvar_equal) ->
        used := x :: !used;
        let name = render_fresh sc "coar_u" in
        Some (name, [ (x, name) ])
    | LO.Term.FunApp (LO.T_int.Int n, [], _) when Z.fits_int n ->
        Some (str_of_value (VInt n), [])
    | LO.Term.FunApp (LO.T_dt.DTCons (c, _, _), ts, _) ->
        Option.map (Option.all (List.map ts ~f:go)) ~f:(fun rs ->
            (ocaml_of_cons c (List.map rs ~f:fst), List.concat_map rs ~f:snd))
    | LO.Term.FunApp (LO.T_tuple.TupleCons _, ts, _) ->
        Option.map (Option.all (List.map ts ~f:go)) ~f:(fun rs ->
            ( "(" ^ String.concat ~sep:", " (List.map rs ~f:fst) ^ ")",
              List.concat_map rs ~f:snd ))
    | _ -> None
  in
  go p

(* [phi] as an OCaml boolean expression: implied by [phi] when [pos],
   implying it otherwise; [sc.exact] is cleared when that is not an
   equivalence.  [top]: whether the position is positive and reached through
   [&&], [||] and the right of [=>] only, where the pattern rule applies *)
and render_formula sc ~pos ~top (phi : LO.Formula.t) =
  let approx () =
    sc.exact <- false;
    if pos then "true" else "false"
  in
  let atom sym args =
    match Option.all (List.map args ~f:(render_term sc)) with
    | Some [ a; b ] -> sprintf "(Stdlib.( %s ) %s %s)" sym a b
    | _ -> approx ()
  in
  match phi with
  | LO.Formula.Atom (LO.Atom.True _, _) -> "true"
  | LO.Formula.Atom (LO.Atom.False _, _) -> "false"
  | LO.Formula.Atom (LO.Atom.App (LO.Predicate.Psym psym, args, _), _) -> (
      match psym with
      | LO.T_bool.Eq -> atom "=" args
      | LO.T_bool.Neq -> atom "<>" args
      | LO.T_int.Lt -> atom "<" args
      | LO.T_int.Leq -> atom "<=" args
      | LO.T_int.Gt -> atom ">" args
      | LO.T_int.Geq -> atom ">=" args
      | _ -> approx ())
  | LO.Formula.UnaryOp (LO.Formula.Not, phi, _) ->
      r_not (render_formula sc ~pos:(not pos) ~top:false phi)
  | LO.Formula.BinaryOp (LO.Formula.And, a, b, _) ->
      let a = render_formula sc ~pos ~top a in
      r_and a (render_formula sc ~pos ~top b)
  | LO.Formula.BinaryOp (LO.Formula.Or, a, b, _) -> (
      (* [not (s = p) || b], the implication's other spelling *)
      let rule =
        if not top then None
        else
          match (a, b) with
          | LO.Formula.UnaryOp (LO.Formula.Not, eq, _), b
          | b, LO.Formula.UnaryOp (LO.Formula.Not, eq, _) ->
              pattern_rule sc eq b
          | _ -> None
      in
      match rule with
      | Some s -> s
      | None ->
          let a = render_formula sc ~pos ~top a in
          r_or a (render_formula sc ~pos ~top b))
  | LO.Formula.BinaryOp (LO.Formula.Imply, a, b, _) -> (
      match if top then pattern_rule sc a b else None with
      | Some s -> s
      | None ->
          let a = render_formula sc ~pos:(not pos) ~top:false a in
          r_or (r_not a) (render_formula sc ~pos ~top b))
  | LO.Formula.BinaryOp (((LO.Formula.Iff | LO.Formula.Xor) as op), a, b, _)
    -> (
      let saved = sc.exact in
      sc.exact <- true;
      let a = render_formula sc ~pos:true ~top:false a in
      let b = render_formula sc ~pos:true ~top:false b in
      let ok = sc.exact in
      sc.exact <- saved;
      if not ok then approx ()
      else
        match op with
        | LO.Formula.Iff -> sprintf "(Stdlib.( = ) %s %s)" a b
        | _ -> sprintf "(Stdlib.( <> ) %s %s)" a b)
  | LO.Formula.Bind (LO.Formula.Forall, senv, body, _) when top ->
      List.iter senv ~f:(fun (x, _) -> Hash_set.add sc.universals x);
      render_formula sc ~pos ~top body
  | _ -> approx ()

(* [s = p => b] (either side of the equality the pattern) as a [match] *)
and pattern_rule sc a b =
  match a with
  | LO.Formula.Atom
      (LO.Atom.App (LO.Predicate.Psym LO.T_bool.Eq, [ l; r ], _), _) ->
      let try_side s p =
        match render_term sc s with
        | None -> None
        | Some s -> (
            match render_pattern sc p with
            | None | Some (_, []) -> None
            | Some (pat, binds) ->
                List.iter binds ~f:(fun (x, _) -> Hash_set.add sc.consumed x);
                let sc' =
                  {
                    sc with
                    bound =
                      List.fold binds ~init:sc.bound ~f:(fun m (x, n) ->
                          Map.Poly.set m ~key:x ~data:n);
                  }
                in
                let body = render_formula sc' ~pos:true ~top:true b in
                if not sc'.exact then sc.exact <- false;
                Some
                  (if String.equal body "true" then "true"
                   else
                     sprintf "(match %s with %s -> %s | _ -> true)" s pat body))
      in
      Option.first_some (try_side l r) (try_side r l)
  | _ -> None

(* [phi], the refinement of the value bound to [name] by the binder [x]:
   its variables bound neither by [x], by an argument binder nor by the
   program's top level are universal *)
let render_refinement_of sc ~toplevel name x phi =
  let sc' = { sc with bound = Map.Poly.set sc.bound ~key:x ~data:name } in
  Set.iter (LO.Formula.tvs_of phi) ~f:(fun y ->
      if
        (not (Map.Poly.mem sc'.bound y))
        && (not (Map.Poly.mem sc'.values y))
        && not (Set.mem toplevel (Ast.Ident.name_of_tvar y))
      then Hash_set.add sc'.universals y);
  let s = render_formula sc' ~pos:true ~top:true phi in
  if not sc'.exact then sc.exact <- false;
  s

(* [t]'s refinements of the value bound to [name], as a conjunction *)
let rec render_val sc ~toplevel name (t : Rtype.t) =
  match t with
  | Rtype.RGeneral (_, _, (x, phi)) ->
      render_refinement_of sc ~toplevel name x phi
  | Rtype.RTuple (ts, (x, phi)) ->
      let top = render_refinement_of sc ~toplevel name x phi in
      let names = List.map ts ~f:(fun _ -> render_fresh sc "coar_c") in
      let parts =
        List.fold2_exn names ts ~init:"true" ~f:(fun acc n t ->
            r_and acc (render_val sc ~toplevel n t))
      in
      r_and top
        (if String.equal parts "true" then "true"
         else
           sprintf "(match %s with (%s) -> %s)" name
             (String.concat ~sep:", " names)
             parts)
  | _ ->
      sc.exact <- false;
      "true"

(* the predicate [fun coar_r -> e] of the result type [t] under the argument
   values [env], and whether it is exact; [None] when it is the constant
   [true], which no native evaluation can falsify *)
let render_refinement ~toplevel env (t : Rtype.t) =
  let sc =
    {
      values = env;
      bound = Map.Poly.empty;
      universals = Hash_set.Poly.create ();
      consumed = Hash_set.Poly.create ();
      fresh = ref 0;
      exact = true;
    }
  in
  let body = render_val sc ~toplevel "coar_r" t in
  if String.equal body "true" then None
  else Some (sprintf "fun coar_r -> %s" body, sc.exact)

(* the first-order values of [sort] of size exactly [size] *)
let rec values_of_sort sort size : AValue.t Sequence.t =
  match sort with
  | LO.T_int.SInt ->
      if size = 0 then Sequence.singleton (AValue.Int Z.zero)
      else
        Sequence.of_list
          [ AValue.Int (Z.of_int size); AValue.Int (Z.of_int (-size)) ]
  | LO.T_bool.SBool ->
      if size = 0 then Sequence.of_list [ AValue.Bool false; AValue.Bool true ]
      else Sequence.empty
  | LO.T_tuple.STuple sorts ->
      Sequence.map (values_of_sorts sorts size) ~f:(fun vs ->
          AValue.TupleCons vs)
  | LO.T_dt.SDT dt when LO.Datatype.is_dt dt ->
      Sequence.concat_map
        (Sequence.of_list (LO.Datatype.conses_of dt))
        ~f:(fun cons ->
          let name = LO.Datatype.name_of_cons cons in
          match LO.Datatype.sorts_of_cons dt cons with
          | [] ->
              if size = 0 then Sequence.singleton (AValue.DTCons (name, [], []))
              else Sequence.empty
          | sorts ->
              if size = 0 then Sequence.empty
              else
                Sequence.map
                  (values_of_sorts sorts (size - 1))
                  ~f:(fun vs -> AValue.DTCons (name, [], vs)))
  | _ ->
      stuck "an argument of the sort %s, which the search does not enumerate"
        (LO.Term.str_of_sort sort)

(* the lists of values of [sorts] whose sizes sum to [size] *)
and values_of_sorts sorts size : AValue.t list Sequence.t =
  match sorts with
  | [] -> if size = 0 then Sequence.singleton [] else Sequence.empty
  | s :: rest ->
      Sequence.concat_map (Sequence.range 0 size ~stop:`inclusive) ~f:(fun i ->
          Sequence.concat_map (values_of_sort s i) ~f:(fun v ->
              Sequence.map
                (values_of_sorts rest (size - i))
                ~f:(fun vs -> v :: vs)))

(* the sort of an argument's values; a datatype's sort names its type
   parameters as variables, instantiated by the parameter types *)
let rec sort_of_arg = function
  | Rtype.RGeneral ((_ :: _ as ps), LO.T_dt.SDT dt, _)
    when List.length ps = List.length (LO.Datatype.params_of dt) ->
      LO.T_dt.SDT (LO.Datatype.update_params dt (List.map ps ~f:sort_of_arg))
  | Rtype.RGeneral (_, sort, _) -> sort
  | Rtype.RTuple (ts, _) -> LO.T_tuple.STuple (List.map ts ~f:sort_of_arg)
  | _ -> stuck "a function-typed argument"

(** Function-typed arguments *)

(* A candidate for a function-typed argument, drawn from a small grammar:
   [fun _ ... _ -> c], [fun ... x ... -> x], [fun ... x ... -> x + d] with
   [d <> 0], or a top-level function of the program (by its name, and its
   identifier in the typed tree) *)
type fcand =
  | FConst of AValue.t
  | FProj of int  (** the parameter at this position *)
  | FOffset of int * Z.t
  | FNamed of string * Ident.t

(* A function-typed argument of the asserted function: a curried function
   type [(y1:S1) -> ... -> (yk:Sk) -> T] whose parameter types [Si] and result
   type [T] are first order, whose computation types have no control effect
   and whose function values are not refined.  Its type is a contract: on
   every input in the parameter types a call returns, when it returns, a
   value in [T]. *)
type fun_arg = {
  fparams : (Ast.Ident.tvar * Rtype.t) list;
  fresult : Rtype.t;
  fsorts : LO.Sort.t list;
  fres_sort : LO.Sort.t;
  named : fcand list;
      (** the program's own functions that fit (filled by [find_violation]) *)
}

(* the values an argument ranges over *)
type domain = DVal of LO.Sort.t | DFun of fun_arg

(* an argument of one input *)
type input = IVal of AValue.t | IFun of fun_arg * fcand

(* A pure function parameter's result type [{r | r = u[x1]...[xn]}] (an
   annotation's [pure] binder, or an entry point's function-typed parameter
   under [external_determinism = Pure]) names the universal function [u],
   which ranges over every total function of the parameter's sort.  A
   candidate below is a function (it returns equal results for equal
   arguments) and a run calls it only where it returns, so it agrees with
   one value of [u] on every call of the run: the run is a run under the
   pure reading, and the candidate is checked against the parameter's type
   with the result unrefined, since no evaluation can decide a refinement
   naming [u]. *)
let forget_universal_result = function
  | Rtype.RGeneral (ps, sort, (v, phi))
    when Set.exists (LO.Formula.tvs_of phi)
           ~f:Rtype.is_universal_function_var ->
      Rtype.RGeneral (ps, sort, (v, LO.Formula.mk_true ()))
  | r -> r

let fun_arg_of t =
  let rec go acc = function
    | Rtype.RArrow (y, t, c, (_, phi)) -> (
        if not (LO.Formula.is_true phi) then
          stuck "a function argument whose function value is refined";
        if not (Rtype.is_pure_cont c.Rtype.cont_eff) then
          stuck "a function argument with a control effect";
        (match t with
        | Rtype.RGeneral _ | Rtype.RTuple _ -> ()
        | _ -> stuck "a function argument with a higher-order parameter");
        let acc = (y, t) :: acc in
        match c.val_type with
        | Rtype.RArrow _ -> go acc c.val_type
        | (Rtype.RGeneral _ | Rtype.RTuple _) as r ->
            let r = forget_universal_result r in
            let fparams = List.rev acc in
            {
              fparams;
              fresult = r;
              fsorts = List.map fparams ~f:(fun (_, t) -> sort_of_arg t);
              fres_sort = sort_of_arg r;
              named = [];
            }
        | _ -> stuck "a function argument whose result is not first order")
    | _ -> stuck "an argument that is not first order"
  in
  go [] t

let domain_of = function
  | Rtype.RArrow _ as t -> DFun (fun_arg_of t)
  | t -> DVal (sort_of_arg t)

let base_kind_of_sort = function
  | LO.T_int.SInt -> Some `Int
  | LO.T_bool.SBool -> Some `Bool
  | LO.T_dt.SDT dt when String.equal (LO.Datatype.name_of dt) "unit" ->
      Some `Unit
  | _ -> None

let base_kind_of_type ty =
  if type_is ty Predef.path_int then Some `Int
  else if type_is ty Predef.path_bool then Some `Bool
  else if type_is ty Predef.path_unit then Some `Unit
  else None

(* the unlabelled parameter types and the result type of an OCaml function
   type, or [None] for a labelled parameter *)
let rec arrow_params ty =
  match Types.get_desc ty with
  | Types.Tarrow (Asttypes.Nolabel, t1, t2, _) ->
      Option.map (arrow_params t2) ~f:(fun (ps, r) -> (t1 :: ps, r))
  | Types.Tarrow _ -> None
  | _ -> Some ([], ty)

(* whether a top-level binding of OCaml type [ty] fits [fa]: the same number
   of parameters, each and the result of the base type [fa] names *)
let type_fits ty (fa : fun_arg) =
  match arrow_params ty with
  | Some (ps, r) when List.length ps = List.length fa.fsorts ->
      List.for_all2_exn (r :: ps) (fa.fres_sort :: fa.fsorts) ~f:(fun t s ->
          match (base_kind_of_type t, base_kind_of_sort s) with
          | Some a, Some b -> Poly.equal a b
          | _ -> false)
  | _ -> false

(* the library functions a candidate's body may call: they neither read nor
   write the store, perform no operation and raise at most
   [Division_by_zero] *)
let pure_stdlib =
  String.Set.of_list
    [
      "Stdlib.+";
      "Stdlib.-";
      "Stdlib.*";
      "Stdlib./";
      "Stdlib.mod";
      "Stdlib.~-";
      "Stdlib.~+";
      "Stdlib.abs";
      "Stdlib.succ";
      "Stdlib.pred";
      "Stdlib.min";
      "Stdlib.max";
      "Stdlib.=";
      "Stdlib.<>";
      "Stdlib.<";
      "Stdlib.>";
      "Stdlib.<=";
      "Stdlib.>=";
      "Stdlib.compare";
      "Stdlib.not";
      "Stdlib.&&";
      "Stdlib.||";
      "Stdlib.fst";
      "Stdlib.snd";
      "Stdlib.ignore";
    ]

let top_level_keys (str : structure) =
  String.Set.of_list
  @@ List.concat_map str.str_items ~f:(fun it ->
      match it.str_desc with
      | Tstr_value (_, vbs) ->
          List.concat_map vbs ~f:(fun vb ->
              List.map (pat_bound_idents vb.vb_pat) ~f:key)
      | Tstr_primitive vd -> [ key vd.val_id ]
      | _ -> [])

(* The top-level functions of [str] that are pure by syntax: a [fun] whose
   body names no top-level value but such functions (itself and its
   recursive group included), no library value outside [pure_stdlib], and
   neither writes nor reads a mutable field.  Such a function reads and
   writes no state, performs no operation and raises only what [assert],
   [/] and [mod] raise, so its calls are a deterministic function of their
   arguments: a value of a pure function type when its results meet the
   type's refinement. *)
let pure_functions (str : structure) =
  let toplevel = top_level_keys str in
  let pure_body allowed (e : expression) =
    let ok = ref true in
    let expr self (e : expression) =
      (match e.exp_desc with
      | Texp_ident (Path.Pident id, _, _) ->
          if Set.mem toplevel (key id) && not (Set.mem allowed (key id)) then
            ok := false
      | Texp_ident (p, _, _) ->
          if not (Set.mem pure_stdlib (Path.name p)) then ok := false
      | Texp_setfield _ -> ok := false
      | Texp_field (_, _, lbl) -> (
          match lbl.lbl_mut with
          | Asttypes.Immutable -> ()
          | Asttypes.Mutable -> ok := false)
      | _ -> ());
      Tast_iterator.default_iterator.expr self e
    in
    let it = { Tast_iterator.default_iterator with expr } in
    it.expr it e;
    !ok
  in
  List.fold str.str_items ~init:String.Set.empty ~f:(fun pure it ->
      match it.str_desc with
      | Tstr_value (rf, vbs) ->
          let funs =
            List.filter_map vbs ~f:(fun vb ->
                match (vb.vb_pat.pat_desc, vb.vb_expr.exp_desc) with
                | Tpat_var (id, _, _), Texp_function _ -> Some (id, vb.vb_expr)
                | _ -> None)
          in
          let with_funs s =
            List.fold funs ~init:s ~f:(fun s (id, _) -> Set.add s (key id))
          in
          let allowed =
            match rf with Recursive -> with_funs pure | Nonrecursive -> pure
          in
          if
            List.length funs = List.length vbs
            && List.for_all funs ~f:(fun (_, e) -> pure_body allowed e)
          then with_funs pure
          else pure
      | _ -> pure)

(* how many top-level bindings bind [name] *)
let top_level_bindings (str : structure) name =
  List.sum
    (module Int)
    str.str_items
    ~f:(fun it ->
      match it.str_desc with
      | Tstr_value (_, vbs) ->
          List.count vbs ~f:(fun vb ->
              List.exists (pat_bound_idents vb.vb_pat) ~f:(fun id ->
                  String.equal (Ident.name id) name))
      | Tstr_primitive vd -> if String.equal vd.val_name.txt name then 1 else 0
      | _ -> 0)

(* the program's functions that are candidates for [fa]: pure by syntax
   ([pure_functions]), of a type that fits, bound once at the top level (so
   the name means that binding wherever the run is replayed), other than the
   asserted function *)
let named_candidates (str : structure) ~fname (fa : fun_arg) =
  let pure = pure_functions str in
  List.concat_map str.str_items ~f:(fun it ->
      match it.str_desc with
      | Tstr_value (_, vbs) ->
          List.filter_map vbs ~f:(fun vb ->
              match vb.vb_pat.pat_desc with
              | Tpat_var (id, _, _)
                when Set.mem pure (key id)
                     && (not (String.equal (Ident.name id) fname))
                     && top_level_bindings str (Ident.name id) = 1
                     && type_fits vb.vb_pat.pat_type fa ->
                  Some (FNamed (Ident.name id, id))
              | _ -> None)
      | _ -> [])

let same_base a b =
  match (a, b) with
  | LO.T_int.SInt, LO.T_int.SInt | LO.T_bool.SBool, LO.T_bool.SBool -> true
  | _ -> false

let is_int_sort = function LO.T_int.SInt -> true | _ -> false

(* the candidates for [fa] of size exactly [size]: a constant has its
   value's size, a projection size 0, an offset [d] size [|d|], a program
   function size 1 *)
let cands_of_fun (fa : fun_arg) size : fcand Sequence.t =
  let indexed = List.mapi fa.fsorts ~f:(fun i s -> (i, s)) in
  let projs =
    if size = 0 then
      List.filter_map indexed ~f:(fun (i, s) ->
          if same_base s fa.fres_sort then Some (FProj i) else None)
    else []
  in
  let offsets =
    if size >= 1 && is_int_sort fa.fres_sort then
      List.concat_map indexed ~f:(fun (i, s) ->
          if is_int_sort s then
            [ FOffset (i, Z.of_int size); FOffset (i, Z.of_int (-size)) ]
          else [])
    else []
  in
  Sequence.append
    (Sequence.map (values_of_sort fa.fres_sort size) ~f:(fun v -> FConst v))
    (Sequence.of_list (projs @ offsets @ if size = 1 then fa.named else []))

let values_of_domain d size : input Sequence.t =
  match d with
  | DVal s -> Sequence.map (values_of_sort s size) ~f:(fun v -> IVal v)
  | DFun fa -> Sequence.map (cands_of_fun fa size) ~f:(fun c -> IFun (fa, c))

(* the inputs over [doms] whose sizes sum to [size]; over first-order
   domains alone, the order of [values_of_sorts] *)
let rec inputs_of_domains doms size : input list Sequence.t =
  match doms with
  | [] -> if size = 0 then Sequence.singleton [] else Sequence.empty
  | d :: rest ->
      Sequence.concat_map (Sequence.range 0 size ~stop:`inclusive) ~f:(fun i ->
          Sequence.concat_map (values_of_domain d i) ~f:(fun v ->
              Sequence.map
                (inputs_of_domains rest (size - i))
                ~f:(fun vs -> v :: vs)))

let str_of_fcand (fa : fun_arg) = function
  | FNamed (name, _) -> name
  | c ->
      let used = match c with FProj i | FOffset (i, _) -> i | _ -> -1 in
      let params =
        List.mapi fa.fparams ~f:(fun i _ -> if i = used then "x" else "_")
      in
      let body =
        match c with
        | FConst v -> str_of_value (of_value v)
        | FOffset (_, d) ->
            if Z.(gt d zero) then "x + " ^ Z.to_string d
            else "x - " ^ Z.to_string (Z.neg d)
        | FProj _ | FNamed _ -> "x"
      in
      sprintf "(fun %s -> %s)" (String.concat ~sep:" " params) body

let str_of_input = function
  | IVal v -> str_of_value (of_value v)
  | IFun (fa, c) -> str_of_fcand fa c

(* a candidate broke its contract on a call: the run is not a run on an
   input of the argument types, and is dropped *)
exception Contract_broken

(* The value of candidate [c] for [fa] in one run.  [env] binds the
   asserted function's first-order argument binders, which [fa]'s
   refinements may name; [genv] is the run's top-level environment.  At
   every call, once all [fa]'s parameters are given, the contract is checked
   on that call: when the arguments are decided to lie outside the parameter
   types (some refinement decided false) any result is allowed, since the
   type says nothing of such a call; otherwise the result must be decided to
   lie in the result type, and a result that is not (decided false, or not
   decided) raises [Contract_broken].  A program function's call must also
   return a value (an exception or an operation raises [Contract_broken]). *)
let candidate_value st ctx env genv (fa : fun_arg) c =
  let compute args k =
    match c with
    | FConst v -> k (of_value v)
    | FProj i -> k (List.nth_exn args i)
    | FOffset (i, d) -> k (native_int Z.(int_arg (List.nth_exn args i) + d))
    | FNamed (_, id) -> (
        let f = value_of_path genv (Path.Pident id) in
        let rec go fv = function
          | [] -> Done fv
          | v :: rest -> apply st fv v (fun r -> go r rest)
        in
        match nested st (fun () -> go f args) with
        | Done r -> k r
        | Raise _ | Perform _ | Shift _ -> raise Contract_broken)
  in
  let call args k =
    let env', dom =
      List.fold2_exn fa.fparams args ~init:(env, Yes)
        ~f:(fun (env, d) (y, t) a ->
          let d = both d (satisfies ctx env t a) in
          let env =
            match to_value a with
            | tv -> Map.Poly.set env ~key:y ~data:tv
            | exception Stuck _ -> env
          in
          (env, d))
    in
    compute args (fun r ->
        match dom with
        | No -> k r
        | Yes | Undecided -> (
            match satisfies ctx env' fa.fresult r with
            | Yes -> k r
            | No | Undecided -> raise Contract_broken))
  in
  VPrim (Native ("candidate", call), List.length fa.fparams, [])

(** Seeds *)

let max_seeds = 8
let max_seeded_inputs = 64

(* The integer constants of a refutation of the constraints: those in the
   atoms of a recorded derivation and its conclusion, in a counterexample's
   model, or in a refuting formula; at most [max_seeds], those beyond the
   exhaustive enumeration's reach ([|n| > max_size]) first, each group by
   increasing absolute value.  Only an order for the search: a seeded input
   is checked and run as any other. *)
let seeds_of_refutation (r : PCSP.Problem.refutation option) =
  let of_syms =
    Set.fold ~init:[] ~f:(fun acc -> function
      | LO.T_int.Int n -> n :: acc
      | _ -> acc)
  in
  let term t = of_syms (LO.Term.funsyms_of t) in
  let formula phi = of_syms (LO.Formula.funsyms_of phi) in
  let atom = function
    | Ast.ExAtom.FCon (_, phi) -> formula phi
    | Ast.ExAtom.PApp (_, ts) -> List.concat_map ts ~f:term
    | Ast.ExAtom.PPApp ((_, phi), (_, ts)) ->
        formula phi @ List.concat_map ts ~f:term
  in
  let ints =
    match r with
    | Some (PCSP.Problem.Proof rf) -> (
        List.concat_map rf.PCSP.Refutation.nodes ~f:(fun n ->
            List.concat_map ~f:atom
              (Set.to_list (Ast.ExClause.exatoms_of n.PCSP.Refutation.example)))
        @
        match rf.PCSP.Refutation.conclusion with
        | PCSP.Refutation.Conflict a -> atom a
        | PCSP.Refutation.Propagation atms -> List.concat_map atms ~f:atom
        | PCSP.Refutation.Countermodel (phi, model) ->
            formula phi @ formula model
        | PCSP.Refutation.Labeling | PCSP.Refutation.FalseConstraint _
        | PCSP.Refutation.External _ ->
            [])
    | Some (PCSP.Problem.Counterexample c) ->
        List.concat_map c.PCSP.Problem.model ~f:(fun (_, t) -> term t)
    | Some (PCSP.Problem.Formula phi) -> formula phi
    | Some (PCSP.Problem.External _) | None -> []
  in
  let ints = List.dedup_and_sort ints ~compare:Z.compare in
  let far, near =
    List.partition_tf ints ~f:(fun n -> Z.(gt (abs n) (of_int max_size)))
  in
  let by_abs = List.sort ~compare:(fun a b -> Z.compare (Z.abs a) (Z.abs b)) in
  List.take (by_abs far @ by_abs near) max_seeds

(* the inputs tried before the exhaustive enumeration: an integer argument
   ranges over [seeds], a boolean over both values, an argument of another
   sort over its values of size at most 1, a function argument over its
   candidates of size at most 1 *)
(* The integer constants at which a library function [program] calls
   changes behaviour beyond the exhaustive enumeration's reach: [2^30], the
   least bound [Random.int] rejects from above (OCaml's check is
   [0 < n <= 0x3FFFFFFF]; the rejected bounds [n <= 0] are within reach).  A
   failure that only such a bound triggers has no small input, and the
   solver's refutation need not mention the constant.  Only an order for the
   search, as the refutation's seeds are: a seeded input is checked and run
   as any other. *)
let library_seeds (program : structure) =
  let random_int = ref false in
  let expr self (e : expression) =
    (match e.exp_desc with
    | Texp_ident (p, _, _) when String.equal (Path.name p) "Stdlib.Random.int"
      ->
        random_int := true
    | _ -> ());
    Tast_iterator.default_iterator.expr self e
  in
  let it = { Tast_iterator.default_iterator with expr } in
  it.structure it program;
  if !random_int then [ Z.of_int 0x40000000 ] else []

let seeded_inputs doms seeds : input list Sequence.t =
  if List.is_empty seeds then Sequence.empty
  else
    let small d =
      Sequence.append (values_of_domain d 0) (values_of_domain d 1)
    in
    let one = function
      | DVal LO.T_int.SInt ->
          Sequence.of_list (List.map seeds ~f:(fun n -> IVal (AValue.Int n)))
      | d -> small d
    in
    let rec go = function
      | [] -> Sequence.singleton []
      | d :: rest ->
          Sequence.concat_map (one d) ~f:(fun v ->
              Sequence.map (go rest) ~f:(fun vs -> v :: vs))
    in
    Sequence.take (go doms) max_seeded_inputs

(** The search *)

type spec = {
  args : (Ast.Ident.tvar * Rtype.t) list;
  doms : domain list;  (** the values each argument ranges over *)
  result : Rtype.t;
  allowed : string -> bool;
      (** whether an operation or exception of this name may escape *)
}

(* the assertion's shape (see the header), or why it is not searched *)
let spec_of rty =
  let rec go acc allowed = function
    | Rtype.RArrow (y, t, c, _) -> (
        if not (Rtype.is_pure_cont c.Rtype.cont_eff) then
          stuck "a computation type with a control effect";
        (match t with
        | Rtype.RForall _ | Rtype.RPoly _ | Rtype.RRef _ ->
            stuck "an argument that is not first order"
        | _ -> ());
        let ops, opened = c.op_sig in
        let allowed name =
          allowed name || Option.is_some opened
          || List.exists ops ~f:(fun (o, _) -> String.equal o name)
        in
        let acc = (y, t) :: acc in
        match c.val_type with
        | Rtype.RArrow _ -> go acc allowed c.val_type
        | result ->
            let args = List.rev acc in
            let doms = List.map args ~f:(fun (_, t) -> domain_of t) in
            (* a function's binder named in a refinement would need the
               function's value in a formula *)
            let fun_binders =
              List.filter_map args ~f:(function
                | y, Rtype.RArrow _ -> Some y
                | _ -> None)
            in
            if
              List.exists (result :: List.map args ~f:snd) ~f:(fun t ->
                  Set.exists (Rtype.tvs_of_val t) ~f:(fun x ->
                      List.mem fun_binders x ~equal:Poly.equal))
            then stuck "a refinement that names a function argument";
            { args; doms; result; allowed })
    | _ -> stuck "an assertion that is not a function type"
  in
  go [] (fun _ -> false) rty

(* the reasons, decided once per program, why no run of [str] is searched,
   whatever function is called after its top level; [admitted] names the
   externals of unknown meaning an [[@@@rtype]] annotation may sit beside (see
   [find_violation]'s [lasso]); with [mode_ok] a [[@@@mode]] annotation is not
   one of them (see [toplevel_failure]) *)
let structure_refusal ?(admitted = fun _ -> false) ?(mode_ok = false)
    (str : structure) =
  let attrs =
    List.filter_map str.str_items ~f:(fun it ->
        match it.str_desc with
        | Tstr_attribute a -> Some a.Parsetree.attr_name.txt
        | _ -> None)
  in
  let has a = List.mem attrs a ~equal:String.equal in
  let unknown_externals =
    List.exists str.str_items ~f:(fun it ->
        match it.str_desc with
        | Tstr_primitive vd ->
            is_unknown_external vd && not (admitted vd.val_name.txt)
        | _ -> false)
  in
  if has "mode" && not mode_ok then Some "a [@@@mode] annotation"
  else if has "constraints" || has "smtlib2" then
    Some "a [@@@constraints] or [@@@smtlib2] annotation"
  else if has "rtype" && unknown_externals then
    Some "an [@@@rtype] annotation beside an external of unknown meaning"
  else None

(* the reasons why no run calling [fname] is searched: [structure_refusal]'s,
   and a [fname] not bound exactly once at the top level *)
(* Whether an external whose [[@@@rtype]] annotation is [annot] may be made
   to return a value of its result type and assumes nothing of its argument,
   so that a run in which it returns any such value is a run under the
   annotation: one argument, refined by [true]; a result refined by [true];
   no operation and no control effect; a finite-trace effect that is a
   definitional equality [x = t] with [x] not in [t], satisfied by some
   trace whatever [t] is (an event [x = ev(a)]).  Its infinite-trace effect
   is not read: a run in which the call returns is one of the runs the
   annotation allows whether or not it also allows divergence.  [false]
   without an annotation. *)
let admitted_by_annotation (annot : Rtype.t option) =
  match annot with
  | Some (Rtype.RArrow (_, Rtype.RGeneral (_, _, (_, pre)), c, _)) -> (
      LO.Formula.is_true pre
      && Rtype.is_pure_opsig c.op_sig
      && Rtype.is_pure_cont c.cont_eff
      &&
      match c.val_type with
      | Rtype.RGeneral (_, _, (_, post)) when LO.Formula.is_true post ->
          let (x, phi), _ = c.temp_eff in
          LO.Formula.is_eq phi
          &&
          let t1, t2, _ = LO.Formula.let_eq phi in
          LO.Term.is_var t1
          &&
          let (y, _), _ = LO.Term.let_var t1 in
          Ast.Ident.tvar_equal x y && not (Set.mem (LO.Term.tvs_of t2) x)
      | _ -> false)
  | _ -> false

let program_refusal ?admitted (str : structure) ~fname =
  match structure_refusal ?admitted str with
  | Some why -> Some why
  | None ->
      let bindings = top_level_bindings str fname in
      if bindings <> 1 then
        Some (sprintf "%s is bound %d times at the top level" fname bindings)
      else None

type run = {
  call : string;  (** the application, in OCaml syntax *)
  choices : value list;
      (** the values the nondeterministic choices took, in order *)
  outcome : string;
  ret : value option;  (** the result, when the run returned *)
  refinement : (string * bool) option;
      (** for a result outside the result type, that type's refinement as an
          OCaml predicate and whether it is exact ([render_refinement]) *)
}

let lines_of_run r =
  sprintf "counterexample (a run of the program): %s" r.call
  ::
  (if List.is_empty r.choices then []
   else
     [
       sprintf "  choices: %s"
         (String.concat ~sep:" " (List.map r.choices ~f:str_of_value));
     ])
  @ [ "  outcome: " ^ r.outcome ]
  @ (match r.ret with Some v -> [ "  result: " ^ str_of_value v ] | None -> [])
  @
  match r.refinement with
  | Some (pred, true) -> [ "  refinement: " ^ pred ]
  | Some (pred, false) -> [ "  refinement (weakened): " ^ pred ]
  | None -> []

(* A looping run as checkable data: the asserted call's arguments
   [w_inputs]; the values every nondeterministic choice of the run took, in
   order ([w_choices], those made before the call included); and the claim
   that the call of the code at line [w_line] whose last argument prints as
   [w_arg], entered right after the first [w_stem] choices, recurs within
   its own evaluation [w_steps] steps later, after the next [w_loop]
   choices, with no step the looping-run watch counts as an effect between
   ([Looping]).  [check_lasso] checks it. *)
type lasso_witness = {
  w_inputs : input list;
  w_choices : value list;
  w_line : int;
  w_arg : string;
  w_stem : int;
  w_loop : int;
  w_steps : int;
}

type search = {
  found : run option;
  witness : lasso_witness option;
      (** with [found], under a looping-run search, the run as a witness *)
  inputs : int;  (** inputs tried *)
  runs : int;
  steps : int;
  seeded : int;  (** of the inputs tried, those taken from the seeds *)
  broken : int;  (** runs dropped because a candidate broke its contract *)
}

(* the outcome of one run, when it fails: the outcome's description, the
   result, and the result type's refinement as an OCaml predicate.  A result
   decided outside the result type counts only when the refinement has a
   rendering that can be false ([render_refinement]), so that the decision,
   made by [Evaluator] or Z3, can be checked by evaluating that predicate
   natively on the replayed result; otherwise the run is not reported *)
let failure_of ctx (spec : spec) env = function
  | Done v -> (
      match satisfies ctx env spec.result v with
      | No -> (
          match
            render_refinement ~toplevel:ctx.toplevel_names env spec.result
          with
          | Some pred ->
              Some
                ( "the result is outside the asserted result type",
                  Some v,
                  Some pred )
          | None -> None)
      | Yes | Undecided -> None)
  | Raise (VExt ("Assert_failure", _, true)) ->
      Some ("an assertion failed", None, None)
  | Raise (VExt ("Division_by_zero", _, true)) ->
      Some ("the exception Division_by_zero escaped", None, None)
  | Raise (VExt ("Invalid_argument", [ VStr "Random.int" ], true)) ->
      Some ("the exception Invalid_argument \"Random.int\" escaped", None, None)
  | Raise (VCon (c, _)) when not (spec.allowed c) ->
      Some (sprintf "the exception %s escaped" c, None, None)
  | Perform (VCon (c, _), _) when not (spec.allowed c) ->
      Some
        ( sprintf "the operation %s was performed and not handled" c,
          None,
          None )
  | Raise _ | Perform _ | Shift _ -> None

(* The choice sequence that follows a run's [trail] (in the order made,
   with the number of alternatives of each choice) in depth-first order: the
   last choice that has an alternative left is advanced and the ones after
   it are dropped, so they take their first alternative again.  [None] when
   every choice of the trail is at its last alternative.  Successive calls
   from the empty prefix visit every choice sequence of a finite tree of
   runs exactly once. *)
let next_prefix trail =
  let rec bump = function
    | [] -> None
    | (i, n) :: rest ->
        if i + 1 < n then Some (List.rev ((i + 1) :: List.map rest ~f:fst))
        else bump rest
  in
  bump (List.rev trail)

let fresh_state ?(prefix = [||]) ?forced ~all_pure () =
  {
    steps = 0;
    prefix;
    pos = 0;
    trail = [];
    depth = 0;
    chosen = [];
    lasso = None;
    forced;
    all_pure;
    pure_calls = [];
  }

(* Why a looping run of [program] is not searched for when its externals are
   read as pure ([all_pure], or one with [[@@pure]]), or [None]: a looping
   run's witness is a stem and a loop of choices, replayed with the loop
   repeated; a pure external's repeated call makes no choice, and the
   argument that the loop can repeat for ever has not been made for a run
   that remembers calls. *)
let lasso_pure_refusal ~all_pure (program : structure) =
  if
    List.exists program.str_items ~f:(fun it ->
        match it.str_desc with
        | Tstr_primitive vd ->
            is_unknown_external vd && (all_pure || has_pure_attribute vd)
        | _ -> false)
  then Some "an external read as pure (the looping-run search does not model one)"
  else None

let make_ctx ~closed_only (program : structure) =
  {
    z3_questions_left = max_z3_questions;
    closed_only;
    toplevel_names =
      String.Set.of_list
      @@ List.concat_map program.str_items ~f:(fun it ->
          match it.str_desc with
          | Tstr_value (_, vbs) ->
              List.concat_map vbs ~f:(fun vb ->
                  List.map (pat_bound_idents vb.vb_pat) ~f:Ident.name)
          | Tstr_primitive vd -> [ vd.val_name.txt ]
          | _ -> []);
  }

let doms_of program ~fname (spec : spec) =
  List.map spec.doms ~f:(function
    | DFun fa -> DFun { fa with named = named_candidates program ~fname fa }
    | d -> d)

(* the environment binding each first-order argument's binder when the
   arguments [vs] satisfy their first-order refinements, or [None]; a
   function argument's refinement is checked at its calls *)
let input_env ctx (spec : spec) vs =
  if List.length spec.args <> List.length vs then None
  else
    List.fold2_exn spec.args vs ~init:(Some Map.Poly.empty)
      ~f:(fun acc (y, t) v ->
        match (acc, v) with
        | None, _ -> None
        | Some env, IFun _ -> Some env
        | Some env, IVal v -> (
            match satisfies ctx env t (of_value v) with
            | Yes -> Some (Map.Poly.set env ~key:y ~data:v)
            | No | Undecided -> None))

(* The evaluation of the program's top level and then of the asserted
   function [fname] applied to [vs], in the state [st].  With [watch], the
   looping-run watch is started at the call (after the top level and the
   arguments' construction), passing over the first [watch] recurrences. *)
let eval_asserted_call ?watch st ctx env (program : structure) ~fname vs =
  let genv = eval_structure st program in
  let f =
    match
      List.find_map program.str_items ~f:(fun it ->
          match it.str_desc with
          | Tstr_value (_, vbs) ->
              List.find_map vbs ~f:(fun vb ->
                  List.find (pat_bound_idents vb.vb_pat) ~f:(fun id ->
                      String.equal (Ident.name id) fname))
          | Tstr_primitive vd when String.equal vd.val_name.txt fname ->
              Some vd.val_id
          | _ -> None)
    with
    | Some id -> value_of_path genv (Path.Pident id)
    | None -> stuck "%s is not bound" fname
  in
  let args =
    List.map vs ~f:(function
      | IVal v -> of_value v
      | IFun (fa, c) -> candidate_value st ctx env genv fa c)
  in
  let rec go fv = function
    | [] -> Done fv
    | v :: rest -> apply st fv v (fun r -> go r rest)
  in
  Option.iter watch ~f:(fun skip ->
      st.lasso <-
        Some
          {
            epoch = 0;
            nchosen = 0;
            skip;
            calls = Hashtbl.create (module String);
          });
  go f args

(* [seeds] (from [seeds_of_refutation]) only order the inputs: those built
   from them are tried first, each checked against the argument refinements
   and run exactly as an input of the exhaustive enumeration, which then
   skips them *)
(* With [lasso] (the externals it admits), the search is for a looping run
   instead, the witness that the assertion's computation does not terminate
   (see [Looping]): the caller asks it only for an assertion whose
   infinite-trace effect is [false], which every infinite run violates.  A
   run that returns, raises, performs or gets stuck is then not a failure,
   whatever its result (the result's refinement and the finite trace are
   not checked here).  An external of unknown meaning that [lasso] admits
   may sit beside an [[@@@rtype]] annotation: the caller admits one whose
   annotation lets it return its result type's only value (a [unit]
   external that returns and emits events), which is what the evaluator
   makes it do. *)
let find_violation ?(seeds = []) ?(closed_only = false) ?lasso
    ?(all_pure = false) ~(program : structure) ~fname ~rty () =
  match
    match program_refusal ?admitted:lasso program ~fname with
    | Some why -> Some why
    | None ->
        if Option.is_some lasso then lasso_pure_refusal ~all_pure program
        else None
  with
  | Some why -> Error why
  | None -> (
      match spec_of rty with
      | exception Stuck why -> Error why
      | spec -> (
          let doms = doms_of program ~fname spec in
          let last_loop = ref None in
          let total = ref 0 and runs = ref 0 and inputs = ref 0 in
          let seeded = ref 0 and broken = ref 0 in
          let ctx = make_ctx ~closed_only program in
          let key_of vs =
            String.concat ~sep:" " (List.map vs ~f:str_of_input)
          in
          let tried_seeds = Hash_set.create (module String) in
          let seeded_part =
            Sequence.map (seeded_inputs doms seeds) ~f:(fun vs ->
                Hash_set.add tried_seeds (key_of vs);
                (true, vs))
          in
          let exhaustive_part =
            Sequence.concat_map (Sequence.range 0 max_size ~stop:`inclusive)
              ~f:(fun size -> inputs_of_domains doms size)
            |> Sequence.filter_map ~f:(fun vs ->
                if Hash_set.mem tried_seeds (key_of vs) then None
                else Some (false, vs))
          in
          (* the inputs that satisfy their first-order refinements, with the
             environment binding each first-order argument's binder; a
             function argument's refinement is checked at its calls *)
          let rec native_value = function
            | AValue.Int n -> Z.fits_int n
            | AValue.Bool _ -> true
            | AValue.TupleCons vs | AValue.DTCons (_, _, vs) ->
                List.for_all vs ~f:native_value
            | _ -> false
          in
          let accepted part =
            Sequence.filter part ~f:(fun (_, vs) ->
                (* an input a native program cannot write (a seed beyond
                   OCaml's native integers) is not run *)
                List.for_all vs ~f:(function
                  | IVal v -> native_value v
                  | IFun _ -> true))
            |> Sequence.filter_map ~f:(fun (from_seed, vs) ->
                input_env ctx spec vs
                |> Option.map ~f:(fun env -> (from_seed, vs, env)))
          in
          let run_once prefix vs env =
            let st = fresh_state ~prefix:(Array.of_list prefix) ~all_pure () in
            let outcome =
              try
                if Option.is_some lasso then (
                  match
                    eval_asserted_call st ctx env program ~fname vs ~watch:0
                  with
                  | exception
                      Looping
                        { line; arg; stem_choices; loop_choices; loop_steps } ->
                      (* the choices made before the asserted call (by the
                         top level or an argument's construction) are not
                         counted by the watch, which starts at the call *)
                      let pre =
                        List.length st.chosen - stem_choices - loop_choices
                      in
                      last_loop :=
                        Some
                          {
                            w_inputs = vs;
                            w_choices = List.rev st.chosen;
                            w_line = line;
                            w_arg = arg;
                            w_stem = pre + stem_choices;
                            w_loop = loop_choices;
                            w_steps = loop_steps;
                          };
                      Some
                        ( sprintf
                            "a looping run: the call of the function at line \
                             %d with the last argument %s recurs within its \
                             own evaluation %d steps later, with no store \
                             write or control effect between; the last %d of \
                             the choices are the loop's (the first %d lead to \
                             it), and repeating them repeats the loop forever"
                            line arg loop_steps loop_choices stem_choices,
                          None,
                          None )
                  | _ -> None)
                else
                  failure_of ctx spec env
                    (eval_asserted_call st ctx env program ~fname vs)
              with
              | Stuck _ | Out_of_steps | Toplevel_failure _ -> None
              | Contract_broken ->
                  incr broken;
                  None
            in
            total := !total + st.steps;
            incr runs;
            (outcome, List.rev st.trail, List.rev st.chosen)
          in
          let try_input (from_seed, vs, env) =
            if !total > total_step_limit then None
            else (
              incr inputs;
              if from_seed then incr seeded;
              let rec explore prefix count =
                if count >= max_runs_per_input || !total > total_step_limit then
                  None
                else
                  let outcome, trail, values = run_once prefix vs env in
                  match outcome with
                  | Some (outcome, result, refinement) ->
                      Some
                        {
                          call =
                            String.concat ~sep:" "
                              (fname :: List.map vs ~f:str_of_input);
                          choices = values;
                          outcome;
                          ret = result;
                          refinement;
                        }
                  | None -> (
                      match next_prefix trail with
                      | Some prefix -> explore prefix (count + 1)
                      | None -> None)
              in
              explore [] 0)
          in
          let search () =
            match Sequence.find_map (accepted seeded_part) ~f:try_input with
            | Some r -> Some r
            | None ->
                Sequence.find_map
                  (Sequence.take (accepted exhaustive_part) max_inputs)
                  ~f:try_input
          in
          match search () with
          | found ->
              Ok
                {
                  found;
                  witness =
                    (if Option.is_some found then !last_loop else None);
                  inputs = !inputs;
                  runs = !runs;
                  steps = !total;
                  seeded = !seeded;
                  broken = !broken;
                }
          | exception Stuck why ->
              (* raised by the enumeration of an argument's values *)
              Error why))

(* The check of a looping-run witness [w] for the assertion that [fname]
   has the type [rty], by two replays that are independent of the search that
   produced [w] except for the evaluator itself:
   - round 1: the program is run on [w]'s arguments (which must satisfy
     their first-order refinements) with every choice forced to [w]'s value
     ([pick]: no default choice, no value left over) under the looping-run
     watch, and the watch must report exactly [w]'s recurrence: the code at
     [w_line], the argument [w_arg], entered after [w_stem] choices,
     recurring [w_steps] steps later after [w_loop] more, all of [w]'s
     choices used;
   - round 2: the same, with the loop's [w_loop] choices appended once more
     and the first recurrence passed over; the watch must then report the
     second call recurring with the same argument, after the same [w_loop]
     choices and the same [w_steps] steps.
   Round 1 checks that [w] describes a run of the evaluator (a corrupted
   value, count, line or argument fails it).  Round 2 replays the loop once
   more from the second call and observes that it returns to an equal call
   after the same steps, which the argument under [Looping] says must happen
   for every round: an instance-level test of that argument, not a proof of
   it.  [Ok ()] when both rounds pass, [Error why] otherwise.  [lasso] is
   [find_violation]'s (the externals admitted). *)
let check_lasso ?lasso ?(all_pure = false) ~(program : structure) ~fname ~rty
    (w : lasso_witness) =
  let ( let* ) = Result.( >>= ) in
  let* () =
    match program_refusal ?admitted:lasso program ~fname with
    | Some why -> Error ("the program is refused: " ^ why)
    | None -> (
        match lasso_pure_refusal ~all_pure program with
        | Some why -> Error ("the program is refused: " ^ why)
        | None -> Ok ())
  in
  let* spec =
    match spec_of rty with
    | exception Stuck why -> Error ("the assertion is refused: " ^ why)
    | spec -> Ok spec
  in
  let* () =
    if
      w.w_stem >= 0 && w.w_loop >= 0 && w.w_steps > 0
      && w.w_stem + w.w_loop = List.length w.w_choices
    then Ok ()
    else
      Error
        (sprintf
           "the witness is ill-formed (%d choices for a stem of %d and a loop             of %d, %d loop steps)"
           (List.length w.w_choices) w.w_stem w.w_loop w.w_steps)
  in
  let ctx = make_ctx ~closed_only:false program in
  let* env =
    match input_env ctx spec w.w_inputs with
    | Some env -> Ok env
    | None ->
        Error "the witness's arguments do not satisfy the argument types"
  in
  let round ~name ~skip choices ~stem =
    let st = fresh_state ~forced:(Array.of_list choices) ~all_pure () in
    match eval_asserted_call st ctx env program ~fname w.w_inputs ~watch:skip with
    | exception Looping { line; arg; stem_choices; loop_choices; loop_steps }
      ->
        let pre = List.length st.chosen - stem_choices - loop_choices in
        let got =
          sprintf "line %d, argument %s, after %d choice(s), %d more, %d step(s)"
            line arg (pre + stem_choices) loop_choices loop_steps
        and want =
          sprintf "line %d, argument %s, after %d choice(s), %d more, %d step(s)"
            w.w_line w.w_arg stem w.w_loop w.w_steps
        in
        if not (String.equal got want) then
          Error (sprintf "%s: the recurrence found is %s, not %s" name got want)
        else if st.pos <> List.length choices then
          Error
            (sprintf "%s: %d of the witness's %d choices were used" name st.pos
               (List.length choices))
        else Ok ()
    | exception Stuck why -> Error (sprintf "%s: the run got stuck (%s)" name why)
    | exception Out_of_steps ->
        Error (sprintf "%s: no recurrence within the step bound" name)
    | exception Toplevel_failure _ ->
        Error (sprintf "%s: the top level failed" name)
    | exception Contract_broken ->
        Error (sprintf "%s: an argument broke its contract" name)
    | _ -> Error (sprintf "%s: the run ended without a recurrence" name)
  in
  let* () = round ~name:"round 1" ~skip:0 w.w_choices ~stem:w.w_stem in
  let loop = List.drop w.w_choices w.w_stem in
  round ~name:"round 2" ~skip:1 (w.w_choices @ loop) ~stem:(w.w_stem + w.w_loop)

(* the line a checked witness adds to its run's report *)
let line_of_checked_witness (w : lasso_witness) =
  sprintf
    "  witness check: passed (replayed with exactly these choices, the call \
     at line %d recurs after %d step(s); a second round with the loop's %d \
     choice(s) repeated recurs again after %d step(s))"
    w.w_line w.w_steps w.w_loop w.w_steps

(* A failing run of the program's top level itself: the evaluation of its
   items in order, calling no asserted function, that ends in an escaping
   [Assert_failure], [Division_by_zero] or a [Random.int] call's
   [Invalid_argument "Random.int"].  The constraint generator reads the three
   as failures wherever they are reached, in every [[@@@mode]] (an [assert e]
   is "the path reaching it implies [e]", an integer division's divisor is
   refined non-zero, [Random.int]'s bound is refined into its range), and an assertion problem carries the
   constraints of the top-level items before the assertion, so such a run
   violates every assertion stated after the item that failed: it is evidence
   for [invalid] there whatever the type system's completeness, as a failing
   run of [find_violation] is.  It says nothing of an assertion stated
   before that item, whose problem does not see it (the caller compares the
   offsets).

   Contract: [Ok (Some (offset, run))] only when, under some choice
   sequence, the evaluation of the items raised one of the three exceptions
   out of the top-level item that starts at source offset [offset], within
   the step bound; [run.choices] are the values that sequence chose.  The
   sequences are tried depth first from the empty one (every
   nondeterministic [int] choice 0, [bool] choice [false]), as
   [find_violation] tries them for one input, at most [max_runs_per_input]
   of them and while the runs' steps total at most [total_step_limit]:
   bounds on the tree of runs, not clocks.  Every choice is one the
   program's semantics leaves open -- an external of unknown meaning
   returns any value of its type, at each call or once per argument when
   read as pure, and an oracle the exception rewrite puts at a call of an
   external that declares [[@@raises]] decides whether that call raises and
   with which payload -- so a failing run under any sequence is an
   execution of the program and evidence for [invalid].  Without the
   enumeration such a raise is never seen, since the first sequence answers
   [false] at every oracle.  The run is an execution of the program under
   [find_violation]'s semantics (the header's), in which a [let ... and ...]
   evaluates its bindings left to right, as OCaml does.  A program with a
   [[@@@mode]] annotation is searched (the annotation changes what an
   assertion's result type means, which this run does not read: it reaches
   no result), but under the empty sequence only, and a run of it that
   made a nondeterministic choice is not reported, since in a lambda-HFL
   reading an external need not be a choice.  [Ok None] when no sequence
   within the bounds failed (each run returned, got stuck, ran out of steps
   or ended otherwise); [Error why] for [structure_refusal]'s other
   reasons.  The printed call is [()], so that a native replay appending it
   to the source runs only the top level. *)
let toplevel_failure ~all_pure ~(program : structure) =
  match structure_refusal ~mode_ok:true program with
  | Some why -> Error why
  | None ->
      let has_mode =
        List.exists program.str_items ~f:(fun it ->
            match it.str_desc with
            | Tstr_attribute a -> String.equal a.Parsetree.attr_name.txt "mode"
            | _ -> false)
      in
      (* one run under the choice sequence [prefix]: its failure, if any
         (the offset of the item that failed and the outcome), and the state
         it ended in *)
      let run_once prefix =
        let st = fresh_state ~prefix:(Array.of_list prefix) ~all_pure () in
        (* the item being evaluated when the evaluation stopped *)
        let failed_at = ref None in
        let outcome =
          match
            eval_structure
              ~on_item:(fun it ->
                failed_at := Some it.str_loc.loc_start.pos_cnum)
              st program
          with
          | _ -> None
          | exception
              Toplevel_failure (Raise (VExt ("Assert_failure", _, true))) ->
              Some "an assertion failed during the top-level evaluation"
          | exception
              Toplevel_failure (Raise (VExt ("Division_by_zero", _, true))) ->
              Some
                "the exception Division_by_zero escaped during the top-level \
                 evaluation"
          | exception
              Toplevel_failure
                (Raise (VExt ("Invalid_argument", [ VStr "Random.int" ], true)))
            ->
              Some
                "the exception Invalid_argument \"Random.int\" escaped \
                 during the top-level evaluation"
          | exception (Toplevel_failure _ | Stuck _ | Out_of_steps) -> None
        in
        (Option.both !failed_at outcome, st)
      in
      let total = ref 0 in
      let rec explore prefix count =
        if count >= max_runs_per_input || !total > total_step_limit then None
        else
          let found, st = run_once prefix in
          total := !total + st.steps;
          match found with
          | Some _ when has_mode && not (List.is_empty st.trail) -> None
          | Some (offset, outcome) ->
              Some
                ( offset,
                  {
                    call = "()";
                    choices = List.rev st.chosen;
                    outcome;
                    ret = None;
                    refinement = None;
                  } )
          | None when has_mode -> None
          | None -> (
              match next_prefix (List.rev st.trail) with
              | Some prefix -> explore prefix (count + 1)
              | None -> None)
      in
      Ok (explore [] 0)
