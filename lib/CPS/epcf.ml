(* EPCF, the target calculus of the selective CPS transformation of Sekiyama,
   Dal Lago and Unno ("On Higher-Order Model Checking of Effectful
   Answer-Type-Polymorphic Programs", OOPSLA 2025, Fig. 6): fine-grain
   call-by-value PCF with finite data and algebraic operations, no handlers.

     values        v ::= x | g | c | 1 | lam x. e | fix f. v | (v1, ..., vn)
                       | p(v1, ..., vn)             (a Boolean primitive applied)
     computations  e ::= return v | let x = e1 in e2 | v1 v2
                       | if v then e1 else e2 | op(v1, ..., vn; y. e) | fail
     programs      P ::= g1 = v1, ..., gn = vn; e

   [op(vs; y. e)] is the call of an operation no handler catches (the paper's
   [sigma(v; y. e)]): it builds an effect-tree node whose children are [e]
   with [y] bound to each value of the operation's result sort.  A global
   [g] names a closed value of the program's definitions, which may refer to
   one another (the top-level clauses do).
   [fail] is the failure of an [assert], a leaf.  The enum constant [1] is
   what a pure computation receives in the place of a continuation.

   [lams xs e] and [apps v ws] are the paper's shorthand for curried
   abstraction and application ([lam x1. return lam x2. ... e] and
   [let y1 = v w1 in let y2 = y1 w2 in ...]).

   Contract: constructors and the two shorthands only; [lams] requires a
   non-empty parameter list and [apps] a non-empty argument list. *)

open Core
open Ast

type tvar = Ident.tvar

type v =
  | Var of tvar
  | Global of tvar
  | Bool of bool
  | Unit
  | One
  | Lam of tvar * c
  | Fix of tvar * v
  | Tuple of v list
  | PrimApp of string * v list
      (** a Boolean primitive ([not], [and], [or], [imply], [iff], [xor]) of
          its arguments: a value, since the primitives are total and
          effect-free *)

and c =
  | Ret of v
  | Let of tvar * c * c
  | App of v * v
  | If of v * c * c
  | Op of string * v list * tvar * c
  | Fail

type program = { globals : (tvar * v) list; main : c }

let rec lams xs e =
  match xs with
  | [] -> invalid_arg "Epcf.lams: no parameter"
  | [ x ] -> Lam (x, e)
  | x :: xs -> Lam (x, Ret (lams xs e))

(* [apps ~fresh v ws]: [v w1 ... wn] as a computation, each intermediate
   function let-bound to a variable drawn by [fresh] *)
let apps ~fresh v ws =
  match ws with
  | [] -> invalid_arg "Epcf.apps: no argument"
  | w :: ws ->
      let rec go f = function
        | [] -> assert false
        | [ w ] -> App (f, w)
        | w :: ws ->
            let y = fresh () in
            Let (y, App (f, w), go (Var y) ws)
      in
      go v (w :: ws)

let rec str_of_v = function
  | Var x | Global x -> Ident.name_of_tvar x
  | Bool b -> if b then "true" else "false"
  | Unit -> "()"
  | One -> "1"
  | Lam (x, e) -> sprintf "(fun %s -> %s)" (Ident.name_of_tvar x) (str_of_c e)
  | Fix (f, v) -> sprintf "(fix %s. %s)" (Ident.name_of_tvar f) (str_of_v v)
  | Tuple vs -> sprintf "(%s)" (String.concat ~sep:", " (List.map vs ~f:str_of_v))
  | PrimApp (p, vs) ->
      sprintf "%s(%s)" p (String.concat ~sep:", " (List.map vs ~f:str_of_v))

and str_of_c = function
  | Ret v -> "return " ^ str_of_v v
  | Let (x, e1, e2) ->
      sprintf "let %s = %s in %s" (Ident.name_of_tvar x) (str_of_c e1)
        (str_of_c e2)
  | App (v, w) -> sprintf "%s %s" (str_of_v v) (str_of_v w)
  | If (v, e1, e2) ->
      sprintf "(if %s then %s else %s)" (str_of_v v) (str_of_c e1) (str_of_c e2)
  | Op (o, vs, y, e) ->
      sprintf "%s(%s; %s. %s)" o
        (String.concat ~sep:", " (List.map vs ~f:str_of_v))
        (Ident.name_of_tvar y) (str_of_c e)
  | Fail -> "fail"

let str_of_program p =
  String.concat ~sep:"\n"
    (List.map p.globals ~f:(fun (g, v) ->
         sprintf "%s = %s" (Ident.name_of_tvar g) (str_of_v v))
    @ [ str_of_c p.main ])
