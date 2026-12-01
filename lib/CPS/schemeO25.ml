(* Scheme O25: the selective CPS transformation of Sekiyama, Dal Lago and
   Unno, "On Higher-Order Model Checking of Effectful Answer-Type-Polymorphic
   Programs" (OOPSLA 2025), Fig. 8, from the effect-annotated source calculus
   ([CpsLang]) to EPCF ([Epcf]), as a rule table for [CpsScheme.Traverse].

   A computation is translated to a static function of its contextual
   argument [ctx = { h; k }]: one handler per operation slot and a
   continuation, or the enum constant [1] in its place when the computation
   is answer-type polymorphic (pure, the paper's box).  The rules, with
   [[M]](h, k) the static application and [h/] and [h#] the ATM and the ATP
   part of [h]:

     return V          (h, k) = return [[V]]                       (HT_Return)
     M, pure at an impure position
                       (h, k) = let x = [[M]](h, 1) in k x h#       (HT_Emb)
     let x = M in N, M pure
                       (h, k) = let x = [[M]](h, 1) in [[N]](h, k)  (HT_Let)
     let x = M in N, M impure
                       (h, k) = [[M]](h, lam x, h#'. [[N]](h/, h#', k))
                                                                    (HT_LetATM)
     V W               (h, k) = [[V]] [[W]] h k                     (HT_App)
     op(V), ATP        (h, k) = h_op [[V]]                          (HT_Op)
     op(V), ATM        (h, k) = h_op [[V]] (lam x, h#'. k x h#')    (HT_OpATM)
     if V then M else N
                       (h, k) = if [[V]] then [[M]](h, k) else [[N]](h, k)
     with H handle M   (h, k) = [[M]](w/, w#, lam x, h#'. return [[L]]) h k
                                                                    (HT_Handle)
       w/_i  = lam y, k'. let k_i = return (lam y, h', k''.
                 k' y v_i1 ... v_in h' k'') in return [[M_i]]    (ATM clause i)
       v_ij  = lam z. [[N_j]](h', 1)        (TR clause j woven at the call site)
       w#_j  = lam z. [[N_j]](h, 1)         (TR clause j woven with h)
     lam x. M          = lam x. return (lam h, k. [[M]](h, k))       (HT_Abs)

   where a thunk [[M]] = lam h, k. [[M]](h, k) takes every slot and a
   continuation (or [1]).  The (HT_Emb) rule is written [k x h#]: the
   continuation's type, [T -> box(Sigma)[C_ini]], makes it take the TR
   clauses after the value, as in (HT_LetATM)'s and (HT_Handle)'s
   continuations.

   Which rule a node takes is read from the annotation, never from syntax:
   the call's kind and the clause's kind are the operation's kind
   ([op_kind], [clause_kind]: ATP iff every perform of the operation is
   [perform_atp]), a node is pure or not by its sort ([comp.ty]'s control
   effect, an unsolved effect variable read as pure, the least choice), and
   (HT_Emb) applies where a pure computation stands at an impure position:
   at a function body, a clause body, a handled body, a branch or the body
   of a [let] whose bound computation is impure.  A variable whose own sort
   differs from its position's (a latent effect's purity or answer types) is
   coerced by the subtyping coercions of the paper's Sec. 6, whose full
   definition is Fig. 7 of its supplementary material (artifact
   doi:10.5281/zenodo.16923662): arrows contravariantly in the argument,
   (HT_Emb) generalised for a pure latent effect, and an impure one by its
   initial answer type contravariantly and its final one covariantly.

   Conventions: the slots of a computation type are the operations of its
   own signature (Fig. 6, [[Sigma]][tau]), the ATM ones then the ATP ones,
   each in the order of the program's [eff] declaration, and a continuation
   takes the ATP handlers of the signature of the computation it continues
   ([box(Sigma)]); an operation with no parameter takes [()].  A context
   [ctx.h] holds exactly the handlers of its position's signature.  Where a
   computation of a smaller signature is entered (a call, the final answer
   of a handled computation, a subtyping coercion), the handlers are
   restricted by the signature coercion [[Sigma2 <: Sigma1]] of Fig. 7 of the
   supplementary material: the handlers of the smaller signature, an ATM
   handler's continuation wrapped to select the TR clauses the smaller
   signature has.  Why not one slot per declared operation everywhere: a
   thunk's sort then mentions every handler, a handler's sort mentions its
   continuation's answer thunk, and a function called inside its own handled
   body, or one answer type reached through a handler of another, gives a
   sort that contains itself, which no recursion scheme has.  A handler
   without a clause for an ATP operation passes its own handler for it to the
   handled computation (forwarding, which for an ATP operation is exactly
   what a forwarding clause [op(z) -> op(z)] woven with [h] gives); without a
   clause for an ATM operation the handled computation's signature must not
   contain it.

   Contract: [comp st m] is the EPCF image of [m] at [m]'s own control effect
   ([own] says which), the static function of the figure; [at] places it at a
   position, inserting (HT_Emb).  Fresh names are drawn by [st.fresh], which
   avoids every program variable; a program variable is renamed to a fresh
   one at its binder ([st.venv]), so no source shadowing reaches the target.
   A construct without a rule here ([rand], [event]) and a node whose
   annotation is inconsistent with its rule (an impure computation at a pure
   position, an ATP call handled by an ATM clause) are refused with
   [Refused]. *)

open Core
open Ast
open Ast.LogicOld
open CpsLang

exception Refused of string

let refuse fmt = ksprintf (fun s -> raise (Refused s)) fmt

type st = {
  venv : (tvar * Epcf.v) list;  (** a program variable's image *)
  fresh : string -> tvar;
  atm_ops : string list;  (** the ATM slots, in declaration order *)
  atp_ops : string list;  (** the ATP slots, in declaration order *)
  n_params : string -> int;  (** an operation's parameter count, 0 for [()] *)
  coerce_branches : bool;
      (** whether a branch of [if] whose computation type differs from the
          [if]'s is coerced to it ([if_]) *)
  answer_coercion : bool;
      (** coerce a handler clause's answer to the handled construct's answer
          type ([answer_thunk]); off: the clause's thunk is built at the
          answer type's signature with no coercion of the value *)
  narrowed_body : bool;
      (** translating the body of a recursive function whose signature was
          narrowed ([narrowed_sig]): a handling construct whose final answer
          cannot be coerced to its own type, where the two value sorts
          differ in their slots, is refused instead of left uncoerced
          ([handle]), because the narrowing read the final answer at the
          handled computation's value sort *)
}

type ctx = { h : (string * Epcf.v) list; k : Epcf.v }
type v = Epcf.v
type c = { own : bool;  (** pure: answer-type polymorphic *) tr : ctx -> Epcf.c }

let name = "O25"

(* an effect variable left unsolved is read as pure, the least effect *)
let pure_eff = function Sort.Pure | Sort.EVar _ -> true | _ -> false
let pure_c (c : Sort.c) = pure_eff c.cont_eff
let slots st = st.atm_ops @ st.atp_ops
let mem_op ops op = List.mem ops op ~equal:String.equal

(* the operations a signature lists; an open signature's row variable stands
   for no slot *)
let ops_of_sig (o : Sort.o) =
  match o with Sort.OpSig (map, _) -> List.map map ~f:fst | _ -> []

(* the slots of a signature, ATM then ATP, in declaration order *)
let sig_slots st (o : Sort.o) =
  let ops = ops_of_sig o in
  List.filter (slots st) ~f:(mem_op ops)

let sig_atp st (o : Sort.o) =
  let ops = ops_of_sig o in
  List.filter st.atp_ops ~f:(mem_op ops)

let fresh_hs st (o : Sort.o) =
  List.map (sig_slots st o) ~f:(fun op -> (op, st.fresh "h"))

let vars_of hs = List.map hs ~f:(fun (op, x) -> (op, Epcf.Var x))
let find_h (h : (string * Epcf.v) list) op = List.Assoc.find h op ~equal:String.equal

(* the ATP operations a context has handlers for, in declaration order: what
   its continuation takes after the value *)
let atp_keys st (h : (string * Epcf.v) list) =
  List.filter st.atp_ops ~f:(fun op -> Option.is_some (find_h h op))

let atp_part st (h : (string * Epcf.v) list) =
  List.filter_map st.atp_ops ~f:(find_h h)

let atm_part st (h : (string * Epcf.v) list) =
  List.filter_map st.atm_ops ~f:(fun op ->
      Option.map (find_h h op) ~f:(fun v -> (op, v)))

let apps st v ws = Epcf.apps ~fresh:(fun () -> st.fresh "t") v ws

(* [restrict st h o]: the handlers of [o]'s slots from the handlers [h] of a
   larger signature, the coercion [[Sigma_h <: Sigma_o]] of the supplementary
   Fig. 7 at equal operation types.  An ATM handler of [h] calls its
   continuation with [h]'s TR clauses, while the computation of signature
   [o] passes a continuation taking [o]'s, so the handler is wrapped to
   select them (the figure's [v_i]).  Refuses an operation of [o] that [h]
   has no handler for: the computation's signature is not below the
   position's. *)
let restrict st (h : (string * Epcf.v) list) (o : Sort.o) : Epcf.v list =
  let big = atp_keys st h and small = sig_atp st o in
  List.map (sig_slots st o) ~f:(fun op ->
      let v =
        match find_h h op with
        | Some v -> v
        | None ->
            refuse
              "[O25] no handler for operation %s at this position (a \
               signature not below the position's)"
              op
      in
      if mem_op st.atp_ops op || List.equal String.equal big small then v
      else
        let xs = List.init (max 1 (st.n_params op)) ~f:(fun _ -> st.fresh "x") in
        let k2 = st.fresh "k" and y = st.fresh "y" in
        let hb = List.map big ~f:(fun o -> (o, st.fresh "h")) in
        let kont =
          Epcf.lams
            (y :: List.map hb ~f:snd)
            (apps st (Epcf.Var k2)
               (Epcf.Var y
               :: List.map small ~f:(fun o ->
                   Epcf.Var (List.Assoc.find_exn hb o ~equal:String.equal))))
        in
        Epcf.lams (xs @ [ k2 ])
          (apps st v (List.map xs ~f:(fun x -> Epcf.Var x) @ [ kont ])))

(* [k_for st ctx o]: the continuation [ctx.k], which takes the TR clauses of
   [ctx]'s signature, as one taking those of the smaller signature [o]: the
   TR clauses [o] lacks are the position's own, which a computation of
   signature [o] cannot have changed (argued from the handlers' scoping; the
   paper's side condition asks the two ATP parts to agree, so this case is
   outside its theorem).  [1] stays [1]. *)
let k_for st (ctx : ctx) (o : Sort.o) : Epcf.v =
  let big = atp_keys st ctx.h and small = sig_atp st o in
  match ctx.k with
  | Epcf.One -> Epcf.One
  | k when List.equal String.equal big small -> k
  | k ->
      List.iter small ~f:(fun op ->
          if not (mem_op big op) then
            refuse "[O25] no TR clause for operation %s at this position" op);
      let x = st.fresh "x" in
      let hb = List.map small ~f:(fun o -> (o, st.fresh "h")) in
      Epcf.lams
        (x :: List.map hb ~f:snd)
        (apps st k
           (Epcf.Var x
           :: List.map big ~f:(fun op ->
               match List.Assoc.find hb op ~equal:String.equal with
               | Some y -> Epcf.Var y
               | None -> List.Assoc.find_exn ctx.h op ~equal:String.equal)))

(* [at st c ~pure ctx]: [c] at a position whose control effect is pure or not,
   with (HT_Emb) where a pure computation stands at an impure position *)
let at st c ~pure ctx =
  if pure then
    if c.own then c.tr { ctx with k = Epcf.One }
    else refuse "[O25] an impure computation at a pure position"
  else if c.own then
    let x = st.fresh "e" in
    Epcf.Let
      (x, c.tr { ctx with k = Epcf.One }, apps st ctx.k (Epcf.Var x :: atp_part st ctx.h))
  else c.tr ctx

(* the thunk [lam h, k. [[M]](h, k)] of a computation translated at a
   position of the given purity and signature *)
let thunk st c ~pure ~(sg : Sort.o) =
  let hs = fresh_hs st sg in
  let k = st.fresh "k" in
  Epcf.lams (List.map hs ~f:snd @ [ k ]) (at st c ~pure { h = vars_of hs; k = Epcf.Var k })

(* the arguments of a call: [()] for an operation without a parameter *)
let args_or_unit = function [] -> [ Epcf.Unit ] | vs -> vs

(** {2 Coercions} *)

(* whether a coercion from [own] to [exp] is the identity: no function's
   latent effect, at any depth, is pure on one side and impure on the other
   or has other slots; a sort variable on either side is an instance, hence
   the identity *)
let rec same_shape st (own : Sort.t) (exp : Sort.t) =
  match (own, exp) with
  | Sort.SArrow (a1, c1), Sort.SArrow (a2, c2) ->
      same_shape st a2 a1 && same_shape_c st c1 c2
  | T_tuple.STuple s1, T_tuple.STuple s2 -> (
      match List.for_all2 s1 s2 ~f:(same_shape st) with Ok b -> b | _ -> false)
  | _ -> true

and same_shape_c st (c1 : Sort.c) (c2 : Sort.c) =
  Bool.equal (pure_c c1) (pure_c c2)
  && List.equal String.equal (sig_slots st c1.op_sig) (sig_slots st c2.op_sig)
  && same_shape st c1.val_type c2.val_type
  &&
  match (c1.cont_eff, c2.cont_eff) with
  | Sort.Eff (i1, f1), Sort.Eff (i2, f2) ->
      same_shape_c st i1 i2 && same_shape_c st f1 f2
  | _ -> true

(* [coerce st own exp v]: the image of the value [v] of sort [own] used at
   sort [exp], the coercion [[T1 <: T2]] of the paper's supplementary
   material (Fig. 7, "Subtyping coercions").  An arrow is coerced
   contravariantly in its argument and covariantly in its result
   computation; [coerce_c] is [[C1 <: C2]] on a thunk.  Assumes [own <: exp]
   up to the operation signatures, which every node shares (the slots are the
   program's operations, so signature subtyping is the identity); guarantees
   a value of [exp]'s image whose behaviour is [v]'s; refuses a pure latent
   effect expected where [own]'s is impure, which no subtyping derivation
   gives. *)
let rec coerce st (own : Sort.t) (exp : Sort.t) (v : Epcf.v) : Epcf.v =
  if same_shape st own exp then v
  else
    match (own, exp) with
    | Sort.SArrow (a1, c1), Sort.SArrow (a2, c2) ->
        let x = st.fresh "x" in
        let hs = fresh_hs st c2.op_sig in
        let k = st.fresh "k" in
        let call = apps st v [ coerce st a2 a1 (Epcf.Var x) ] in
        Epcf.lams [ x ]
          (Epcf.Ret
             (Epcf.lams
                (List.map hs ~f:snd @ [ k ])
                (coerce_body st c1 c2 call (vars_of hs) (Epcf.Var k))))
    | _ ->
        refuse "[O25] a coercion between %s and %s" (Term.str_of_sort own)
          (Term.str_of_sort exp)

(* [coerce_c st c1 c2 v]: [[C1 <: C2]] applied to the thunk [v] of [C1],
   [lam h2, k2. [[C1 <: C2]]e (v, h2, k2)] *)
and coerce_c st (c1 : Sort.c) (c2 : Sort.c) (v : Epcf.v) : Epcf.v =
  if same_shape_c st c1 c2 then v
  else
    let hs = fresh_hs st c2.op_sig in
    let k = st.fresh "k" in
    Epcf.lams
      (List.map hs ~f:snd @ [ k ])
      (coerce_body st c1 c2 (Epcf.Ret v) (vars_of hs) (Epcf.Var k))

(* [coerce_body st c1 c2 call h k]: [[C1 <: C2]]e (f1, h, k) of Fig. 7, where
   [call] computes the thunk [f1] of [C1] and [(h, k)] is [C2]'s context ([k]
   is [1] when [C2] is pure).  The four cases of the figure, by the purity of
   [C1] and [C2]:
     pure <: pure      let x1 = f1 h 1 in return [[T1 <: T2]] x1
     pure <: impure    let x1 = f1 h 1 in let y2 = k ([[T1 <: T2]] x1) h#
                       in return [[Cini2 <: Cfin2]] y2
     impure <: impure  let x1 = f1 h (lam y1, h#1. let z2 = k ([[T1 <: T2]] y1)
                       h#1 in return [[Cini2 <: Cini1]] z2)
                       in return [[Cfin1 <: Cfin2]] x1
   (the initial answer type contravariantly, the final one covariantly; the
   figure's case with equal signature, value type and initial answer type is
   this one with identity coercions), and impure <: pure is refused.  [f1]
   is given [h] restricted to [C1]'s signature ([restrict], the figure's
   [[Sigma2 <: Sigma1]]), and in the impure case a continuation taking
   [C1]'s TR clauses ([k_for]). *)
and coerce_body st (c1 : Sort.c) (c2 : Sort.c) (call : Epcf.c)
    (h : (string * Epcf.v) list) (k : Epcf.v) : Epcf.c =
  let t = st.fresh "t" in
  let value y = coerce st c1.val_type c2.val_type y in
  match (pure_c c1, pure_c c2) with
  | true, true ->
      let y = st.fresh "y" in
      Epcf.Let
        ( t,
          call,
          Epcf.Let
            ( y,
              apps st (Epcf.Var t) (restrict st h c1.op_sig @ [ Epcf.One ]),
              Epcf.Ret (value (Epcf.Var y)) )
        )
  | true, false ->
      let y = st.fresh "y" in
      let r = st.fresh "r" in
      let answer = apps st k (value (Epcf.Var y) :: atp_part st h) in
      let answer =
        match c2.cont_eff with
        | Sort.Eff (i2, f2) when not (same_shape_c st i2 f2) ->
            Epcf.Let (r, answer, Epcf.Ret (coerce_c st i2 f2 (Epcf.Var r)))
        | _ -> answer
      in
      Epcf.Let
        ( t,
          call,
          Epcf.Let
            ( y,
              apps st (Epcf.Var t) (restrict st h c1.op_sig @ [ Epcf.One ]),
              answer ) )
  | false, false ->
      let ini, fin =
        match (c1.cont_eff, c2.cont_eff) with
        | Sort.Eff (i1, f1), Sort.Eff (i2, f2) ->
            ( (fun z -> coerce_c st i2 i1 z),
              fun x -> coerce_c st f1 f2 x )
        | _ -> ((fun z -> z), fun x -> x)
      in
      let k1 = k_for st { h; k } c1.op_sig in
      let k' =
        if same_shape st c1.val_type c2.val_type
           && (match (c1.cont_eff, c2.cont_eff) with
              | Sort.Eff (i1, _), Sort.Eff (i2, _) -> same_shape_c st i2 i1
              | _ -> true)
        then k1
        else
          let y = st.fresh "y" and z = st.fresh "z" in
          let hb = List.map (sig_atp st c1.op_sig) ~f:(fun _ -> st.fresh "h") in
          Epcf.lams (y :: hb)
            (Epcf.Let
               ( z,
                 apps st k1 (value (Epcf.Var y) :: List.map hb ~f:(fun x -> Epcf.Var x)),
                 Epcf.Ret (ini (Epcf.Var z)) ))
      in
      let body = apps st (Epcf.Var t) (restrict st h c1.op_sig @ [ k' ]) in
      let fin_id =
        match (c1.cont_eff, c2.cont_eff) with
        | Sort.Eff (_, f1), Sort.Eff (_, f2) -> same_shape_c st f1 f2
        | _ -> true
      in
      Epcf.Let
        ( t,
          call,
          if fin_id then body
          else
            let x = st.fresh "x" in
            Epcf.Let (x, body, Epcf.Ret (fin (Epcf.Var x))) )
  | false, true ->
      refuse "[O25] a function with an impure latent effect used as a pure one"

(* The answer coercions ([st.answer_coercion]).  The effect analysis relates
   the answer types of a handling construct to their uses by subtyping, not
   by equality, so a value returned at one of them can have a function sort
   whose latent signature is smaller (or pure where the use is impure) than
   the sort it is used at.  Two places matter:
   - the final answer: the handled computation's final answer type [C_fin]
     against the handling construct's own type, the type of its position.
     A state-passing handler [match_with b () h s] is the case: [C_fin]'s
     value is [bool -> (bool * bool)] with an empty signature (what the
     return clause and the clauses of the performed operations give), while
     the construct is applied to the state where every operation the
     enclosing function performs may be performed, so the call passes those
     handlers to a function that takes none, an ill-sorted recursion scheme;
   - a clause body against the answer type it returns at: an ATM clause's
     body at [C_fin], the return clause's at [C_ini].
   Each is wrapped by [[own <: exp]] of the supplementary Fig. 7 ([coerce_c],
   [coerce_body]: arrows contravariantly in the argument, the handlers
   restricted to the smaller signature by [restrict]).  The analysis gives
   an ATM clause its own answer type and links it to [C_fin] only through
   the operation's performs, so the clause of an operation the handled
   computation never performs (a forwarding clause [Raise -> perform Raise]
   beside a body that only reads the state) can have an impure answer where
   [C_fin] is pure; no subtyping derivation gives that coercion, the clause
   never runs, and its thunk is left as built without the option.  Every
   coercion inserted prints one line on standard error. *)

(* [final_answer_coerced st ~c_fin ~own_ty]: whether [handle] builds the
   coercion of a handling construct's final answer, of computation type
   [c_fin], to the construct's own type [own_ty]: the option is on, the
   shapes differ, and the coercion is not one of an impure final answer to a
   pure position, which no subtyping gives.  Decided from the sorts alone, so
   the narrowing ([bound_sort]) and the translation ([handle]) read the same
   answer.  The coercion so decided can still be refused while it is built
   (an arrow whose latent effects do not relate); [handle] says what follows
   then. *)
let final_answer_coerced st ~(c_fin : Sort.c) ~(own_ty : Sort.c) =
  st.answer_coercion
  && (not (same_shape_c st c_fin own_ty))
  && (pure_c c_fin || not (pure_c own_ty))

(* [try_answer_coercion st ~own ~exp ~what f]: [f ()] (a translation that
   coerces [own] to [exp]), or [None] when the coercion is refused because
   [own <: exp] does not hold (see above), so the caller keeps its
   uncoerced translation. *)
let try_answer_coercion st ~(own : Sort.c) ~(exp : Sort.c) ~what f =
  if (not st.answer_coercion) || same_shape_c st own exp then None
  else
    match f () with
    | r ->
        eprintf "[O25] answer coercion at %s: %s <: %s\n%!" what
          (Term.str_of_triple own) (Term.str_of_triple exp);
        Some r
    | exception Refused _ -> None

(* [answer_thunk st c ~own ~exp ~what]: the thunk of the clause body [c],
   whose own computation type is [own], as a thunk of the answer type [exp]
   it returns at; without a coercion (option off, equal shapes, or not
   derivable) the thunk built at [exp]'s signature with the value uncoerced.
   Assumes [own <: exp] where the coercion is built; guarantees a thunk of
   [exp]'s image with [c]'s behaviour. *)
let answer_thunk st c ~(own : Sort.c) ~(exp : Sort.c) ~what =
  match
    try_answer_coercion st ~own ~exp ~what (fun () ->
        coerce_c st own exp (thunk st c ~pure:(pure_c own) ~sg:own.op_sig))
  with
  | Some v -> v
  | None -> thunk st c ~pure:(pure_c own) ~sg:exp.op_sig

(** {2 Values} *)

let var st x (info : var_info) =
  let v =
    match List.Assoc.find st.venv x ~equal:Ident.tvar_equal with
    | Some v -> v
    | None -> refuse "[O25] unbound variable %s" (Ident.name_of_tvar x)
  in
  match (info.own, info.at) with
  | Some own, Some at -> coerce st own at.val_type v
  | _ -> v

let prim_arity = function "Not" -> 1 | _ -> 2

(* a Boolean primitive, every stage pure with an empty signature: [lam x1.
   return (lam k. return (lam x2. ... return p(x1, ..., xn)))] *)
let prim st p =
  let n = prim_arity p in
  let xs = List.init n ~f:(fun _ -> st.fresh "x") in
  let rec go = function
    | [] -> Epcf.Ret (Epcf.PrimApp (String.lowercase p, List.map xs ~f:(fun x -> Epcf.Var x)))
    | x :: rest ->
        let k = st.fresh "k" in
        Epcf.Ret (Epcf.lams [ x ] (Epcf.Ret (Epcf.lams [ k ] (go rest))))
  in
  match go xs with Epcf.Ret v -> v | _ -> assert false

let pure_arrows (s : Sort.t) =
  let rec go s =
    match s with
    | Sort.SArrow (a, c) ->
        Sort.SArrow
          ( a,
            {
              op_sig = Sort.empty_closed_opsig;
              cont_eff = Sort.Pure;
              val_type = go c.val_type;
            } )
    | s -> s
  in
  go s

let const st = function
  | Bool b -> Epcf.Bool b
  | Unit -> Epcf.Unit
  | Int n -> refuse "an integer constant %s (HORS has finite data only)" (Z.to_string n)
  | Prim
      (( "IAdd" | "ISub" | "IMul" | "INeg" | "IEq" | "INeq" | "ILt" | "ILe"
       | "IGt" | "IGe" ) as p) ->
      refuse "the integer primitive %s (HORS has finite data only)" p
  | Prim p -> prim st p

let bind st (b : binder) =
  let x = st.fresh (Ident.name_of_tvar b.var) in
  (x, { st with venv = (b.var, Epcf.Var x) :: st.venv })

let fun_ st (b : binder) (body : comp) k =
  let x, st' = bind st b in
  let c = k st' in
  Epcf.lams [ x ] (Epcf.Ret (thunk st c ~pure:(pure_c body.ty) ~sg:body.ty.op_sig))

let tuple _st vs = Epcf.Tuple vs

(** {2 Computations} *)

let return_ st (m : comp) v =
  let v =
    match m.desc with
    | Return (Const (Prim _)) ->
        coerce st (pure_arrows m.ty.val_type) m.ty.val_type v
    | _ -> v
  in
  { own = true; tr = (fun _ -> Epcf.Ret v) }

let let_ st _m (b : binder) c1 k2 =
  let x, st' = bind st b in
  let c2 = k2 st' in
  if c1.own then
    {
      own = c2.own;
      tr =
        (fun ctx -> Epcf.Let (x, c1.tr { ctx with k = Epcf.One }, c2.tr ctx));
    }
  else
    {
      own = false;
      tr =
        (fun ctx ->
          let hb = List.map (atp_keys st ctx.h) ~f:(fun op -> (op, st.fresh "h")) in
          let h' = atm_part st ctx.h @ vars_of hb in
          let kont =
            Epcf.lams (x :: List.map hb ~f:snd)
              (at st c2 ~pure:false { h = h'; k = ctx.k })
          in
          c1.tr { ctx with k = kont });
    }

(* A call [V W] passes the handlers of the callee's latent signature
   [m.ty.op_sig] (Fig. 6: the callee's thunk takes [[Sigma]] of its own
   signature), restricted from the caller's ([restrict]), and a continuation
   taking the callee's TR clauses ([k_for]). *)
let app st (m : comp) v w =
  let own = pure_c m.ty in
  {
    own;
    tr =
      (fun ctx ->
        apps st v
          ((w :: restrict st ctx.h m.ty.op_sig) @ [ k_for st ctx m.ty.op_sig ]));
  }

(* a continuation used twice is let-bound once *)
let share st (ctx : ctx) f =
  match ctx.k with
  | Epcf.Var _ | Epcf.One -> f ctx
  | k ->
      let kk = st.fresh "kk" in
      Epcf.Let (kk, Epcf.Ret k, f { ctx with k = Epcf.Var kk })

(* [if V then M1 else M2]: both branches under the [if]'s context.  The
   effect typing gives each branch a computation type [C_i] below the
   [if]'s [C] by subsumption, not equal to it: a pure branch beside an
   operation call, or one whose initial answer type is the continuation's
   while the other's final answer is a handler's, as under an
   answer-modifying handler ([C = A1 => A2] with [A1] and [A2] of different
   shapes).  (HT_Emb) alone places a pure branch at [A1 => A1]; the image of
   the subsumption [C_i <: C] is the coercion [[C_i <: C]] of the paper's
   supplementary Fig. 7 ([coerce_body]), applied to the branch's thunk when
   [coerce_branches] holds and [C_i] and [C] differ in shape.  Without it the
   two branches return answer thunks of different arities (one taking a
   handler the other does not) and the recursion scheme is ill-sorted.
   Contract: with equal shapes, or with [coerce_branches] off, the image is
   the one without coercions; with a coercion, the branch's image is the
   figure's [[C_i <: C]]e applied to its thunk, which assumes [C_i <: C]
   (the typing's subsumption); a branch whose purity as translated differs
   from its type's (an unsolved effect read as pure) is left uncoerced. *)
let if_ st (m : comp) v c1 c2 =
  let own = c1.own && c2.own in
  let branch c (mi : comp) ctx =
    if
      own || (not st.coerce_branches)
      || (not (Bool.equal c.own (pure_c mi.ty)))
      || same_shape_c st mi.ty m.ty
    then
      at st c ~pure:own ctx
    else
      coerce_body st mi.ty m.ty
        (Epcf.Ret (thunk st c ~pure:c.own ~sg:mi.ty.op_sig))
        ctx.h ctx.k
  in
  let m1, m2 =
    match m.desc with If (_, m1, m2) -> (m1, m2) | _ -> assert false
  in
  {
    own;
    tr =
      (fun ctx ->
        share st ctx (fun ctx ->
            Epcf.If (v, branch c1 m1 ctx, branch c2 m2 ctx)));
  }

let assert_ _st _m v =
  { own = true; tr = (fun _ -> Epcf.If (v, Epcf.Ret Epcf.Unit, Epcf.Fail)) }

let fail _st _m = { own = true; tr = (fun _ -> Epcf.Fail) }

let handler_of op (ctx : ctx) =
  match List.Assoc.find ctx.h op ~equal:String.equal with
  | Some h -> h
  | None -> refuse "[O25] no slot for operation %s" op

let op st _m o vs kind =
  match kind with
  | ATP ->
      { own = true; tr = (fun ctx -> apps st (handler_of o ctx) (args_or_unit vs)) }
  | ATM ->
      {
        own = false;
        tr =
          (fun ctx ->
            let x = st.fresh "x" in
            let hb = List.map (atp_keys st ctx.h) ~f:(fun _ -> st.fresh "h") in
            let kont =
              Epcf.lams (x :: hb)
                (apps st ctx.k (Epcf.Var x :: List.map hb ~f:(fun h -> Epcf.Var h)))
            in
            apps st (handler_of o ctx) (args_or_unit vs @ [ kont ]));
      }

(* the parameters of a clause: its own binders, or one for [()] *)
let clause_params st (cl : clause) =
  match cl.params with
  | [] ->
      let u = st.fresh "u" in
      ([ u ], st)
  | ps ->
      List.fold_right ps ~init:([], st) ~f:(fun b (xs, st) ->
          let x, st = bind st b in
          (x :: xs, st))

(* (HT_Handle) with signature-respecting slots.  Let the handled body [M]
   have signature [Sigma] and answer types [C_ini => C_fin] (both the handle
   node's own type when [M] is pure).  [M] runs with the clauses of [Sigma]'s
   slots: an ATM clause [w/_i] (a resumption taking the slots of [C_ini]),
   a TR clause woven with the outer handlers, or, for an ATP operation
   without a clause, the outer handler itself; the return clause is the
   continuation, a thunk of [C_ini].  The result, a thunk of [C_fin], is
   applied to the outer handlers restricted to [C_fin]'s signature, and,
   under [st.answer_coercion], coerced to the construct's own type. *)
let handle st (m : comp) (h : handler) ~ret ~clauses c_body =
  let body = match m.desc with Handle (_, body) -> body | _ -> assert false in
  let x_r, m_r = h.ret in
  let own_fin =
    match body.ty.cont_eff with
    | Sort.Eff (_, c_fin) -> pure_c c_fin
    | _ -> pure_c m_r.ty
  in
  let c_ini, c_fin =
    match body.ty.cont_eff with
    | Sort.Eff (c_ini, c_fin) -> (c_ini, c_fin)
    | _ -> (m.ty, m.ty)
  in
  let sg_ini = c_ini.op_sig in
  (* the final answer coerced to the construct's own type [m.ty] (see the
     answer coercions above), decided from the sorts before any context
     exists: not where an impure final answer meets a pure position, which no
     subtyping gives (the construct's own purity is then [C_fin]'s, as
     without the option) *)
  let coerce_fin = final_answer_coerced st ~c_fin ~own_ty:m.ty in
  let own = if coerce_fin then pure_c m.ty else own_fin in
  let clause_of op =
    List.find_mapi h.clauses ~f:(fun i cl ->
        if String.equal cl.op op then Some (cl, List.nth_exn clauses i) else None)
  in
  let body_slots = sig_slots st body.ty.op_sig in
  let body_atm = List.filter st.atm_ops ~f:(mem_op body_slots) in
  let body_atp = List.filter st.atp_ops ~f:(mem_op body_slots) in
  let tr ctx =
    let binds = ref [] in
    let let_bound prefix v =
      let x = st.fresh prefix in
      binds := (x, v) :: !binds;
      Epcf.Var x
    in
    (* the TR clauses of [Sigma]'s ATP slots woven with the handlers [hw];
       an operation without a clause takes [hw]'s handler (forwarding) *)
    let weave hw =
      List.map body_atp ~f:(fun op ->
          match clause_of op with
          | Some (cl, k_cl) -> (
              match cl.kind with
              | Clause_TR | Clause_FWD ->
                  let zs, st_c = clause_params st cl in
                  let c = k_cl st_c in
                  Epcf.lams zs (at st c ~pure:true { h = hw; k = Epcf.One })
              | Clause_ATM ->
                  refuse "[O25] the ATP operation %s handled by an ATM clause" op)
          | None -> (
              match find_h hw op with
              | Some v -> v
              | None ->
                  refuse
                    "[O25] the ATP operation %s is forwarded where no handler \
                     for it is in scope"
                    op))
    in
    let w_atm =
      List.map body_atm ~f:(fun op ->
          match clause_of op with
          | Some (cl, k_cl) -> (
              match cl.kind with
              | Clause_ATM ->
                  let ys, st_c = clause_params st cl in
                  let k_i, st_c = bind st_c cl.kont in
                  let c = k_cl st_c in
                  let k' = st.fresh "k" in
                  let y = st.fresh "y" in
                  let hs' = fresh_hs st sg_ini in
                  let k'' = st.fresh "k" in
                  let wrapper =
                    let t = st.fresh "t" in
                    Epcf.lams
                      ((y :: List.map hs' ~f:snd) @ [ k'' ])
                      (Epcf.Let
                         ( t,
                           apps st (Epcf.Var k') (Epcf.Var y :: weave (vars_of hs')),
                           apps st (Epcf.Var t)
                             (List.map hs' ~f:(fun (_, x) -> Epcf.Var x)
                             @ [ Epcf.Var k'' ]) ))
                  in
                  ( op,
                    let_bound "w"
                      (Epcf.lams (ys @ [ k' ])
                         (Epcf.Let
                            ( k_i,
                              Epcf.Ret wrapper,
                              Epcf.Ret
                                (answer_thunk st c ~own:cl.body.ty ~exp:c_fin
                                   ~what:("the clause of " ^ op)) )))
                  )
              | Clause_TR | Clause_FWD ->
                  refuse "[O25] the ATM operation %s handled by a TR clause" op)
          | None ->
              refuse
                "[O25] the handled computation may perform %s, which the \
                 handler has no clause for (implicit forwarding of an ATM \
                 operation)"
                op)
    in
    let w_atp =
      List.map2_exn body_atp (weave ctx.h) ~f:(fun op w ->
          match clause_of op with
          | Some _ -> (op, let_bound "w" w)
          | None -> (op, w))
    in
    let ret_v =
      let x, st_r = bind st x_r in
      let c_r = ret st_r in
      let hb = List.map body_atp ~f:(fun _ -> st.fresh "h") in
      let_bound "r"
        (Epcf.lams (x :: hb)
           (Epcf.Ret
              (answer_thunk st c_r ~own:m_r.ty ~exp:c_ini
                 ~what:"the return clause")))
    in
    let e_body = at st c_body ~pure:false { h = w_atm @ w_atp; k = ret_v } in
    let uncoerced () =
      let t = st.fresh "t" in
      Epcf.Let
        ( t,
          e_body,
          apps st (Epcf.Var t)
            (restrict st ctx.h c_fin.op_sig @ [ k_for st ctx c_fin.op_sig ])
        )
    in
    let core =
      if not coerce_fin then uncoerced ()
      else (
        match coerce_body st c_fin m.ty e_body ctx.h ctx.k with
        | e ->
            eprintf "[O25] answer coercion at the final answer: %s <: %s\n%!"
              (Term.str_of_triple c_fin) (Term.str_of_triple m.ty);
            e
        | exception Refused _
          when st.narrowed_body
               && not (same_shape st c_fin.val_type m.ty.val_type) ->
            (* in a narrowed body the narrowing read this construct's answer
               at [C_fin]'s value sort ([bound_sort]); left uncoerced, the
               answer takes [C_fin]'s slots while its uses pass those of the
               construct's own sort, so the arguments shift position and a
               failing handler of a dropped slot can land where the answer
               applies it *)
            refuse
              "[O25] the final answer of a handling construct in a narrowed \
               body cannot be coerced to the construct's own type (%s <: %s)"
              (Term.str_of_triple c_fin) (Term.str_of_triple m.ty)
        | exception Refused _ when Bool.equal own own_fin -> uncoerced ())
    in
    List.fold !binds ~init:core ~f:(fun acc (x, v) -> Epcf.Let (x, Epcf.Ret v, acc))
  in
  { own; tr }

let rand _ _ _ = refuse "[O25] rand has no rule"
let event _ _ _ = refuse "[O25] events have no rule"

(** {2 Narrowing a recursive function's signature} *)

(* The effect analysis may give a recursive function [g = fix g. fun x -> M]
   a latent signature [Sigma] larger than what escapes [M]: when [g] is
   called inside a handled computation of its own body, the call constrains
   [g]'s signature from above by the handled computation's, and a solver that
   assigns that upper bound puts the handled operations into [g]'s own
   signature.  The thunk of [g] then takes the handlers of the handled
   operations, the recursive call passes the handler's own clause closures
   into those slots, and the closures' sorts mention [g]'s, so the
   recursion scheme has a sort that contains itself.

   Rule: let [Sigma'] be the least signature with [Sigma' <= Sigma] such that
   [M]'s body-level nodes (those not under a nested function or inside a
   handled computation or a clause) let at most [Sigma'] escape when [g] has
   latent signature [Sigma'] ([escaping], iterated from [Sigma]'s ATP
   operations).  Where [Sigma'] is strictly smaller, [g] is translated at
   [T -> Sigma' |> U / e] instead of [T -> Sigma |> U / e]: its thunk takes
   the slots of [Sigma'] only ([narrowed_thunk]), and every use of [g]
   reads its own sort narrowed ([narrow_own]), so the coercion of a use
   ([var], [coerce]) restricts the position's handlers to [Sigma'], the
   signature coercion [[Sigma' <: Sigma_use]] of the supplementary Fig. 7.
   [M] itself is translated as typed, at [Sigma], with the slots of
   [Sigma \ Sigma'] filled by a handler that fails ([dummy_handler]).
   Claim: a slot outside [Sigma'] is never applied, because every body-level
   use of the context's handlers either performs an operation of [Sigma'],
   restricts them to a callee's own signature (within [Sigma'] by the
   definition of [escaping]) or to a handling construct's final answer and
   outward clauses (also within [Sigma']).  The claim holds when the source
   is typed by the effect system of Kawamata, Unno, Sekiyama and Terauchi
   (OOPSLA 2025) and two conditions hold, both enforced here:
   (N) every ATP operation of [Sigma] stays in [Sigma'] ([narrowed_sig]
   starts its iteration from them), so the thunk's continuation and the
   ATM handlers passed unwrapped see the same TR clauses as [M]'s image
   expects; without it a use of [g] at an impure position would need TR
   clauses [Sigma'] does not supply;
   (S) a body-level variable bound to a handling construct is read at the
   final answer's value sort only where that answer is coerced to the
   construct's own type or the two sorts have equal slots ([bound_sort]),
   and in the narrowed body a coercion so relied on that cannot be built is
   a refusal ([handle]); otherwise the answer takes the narrow sort's slots
   while its uses pass the wide sort's, the arguments shift, and a failing
   handler can land in a slot the answer applies.
   Were a dummy applied anyway, the failure makes the scheme reject rather
   than accept, so it cannot turn an unsafe program safe. *)

(* the set of operations a signature lists *)
let ops_set (o : Sort.o) = String.Set.of_list (ops_of_sig o)

(* [escaping st ~self ~self_sort env m]: the operations that may escape the
   body-level nodes of [m] (see above), when the recursive variable [self]
   has the own sort [self_sort].  [env] maps an intermediate variable bound
   at the body level to its function sort, for a call's head (the
   elaboration binds every callee to a variable first) and a curried call's
   later stages.  Where a callee's own sort is not known the node's own
   signature is taken, which is sound (the analysis's) and only less
   precise. *)
let rec escaping st ~self ~self_sort env (m : comp) : String.Set.t =
  let go = escaping st ~self ~self_sort in
  match m.desc with
  | Return _ | Assert _ | Fail | Rand _ | Event _ -> String.Set.empty
  | Let (b, m1, m2) ->
      let env =
        match bound_sort st ~self ~self_sort env m1 with
        | Some s -> (b.var, s) :: env
        | None -> env
      in
      Set.union (go env m1) (go env m2)
  | If (_, m1, m2) -> Set.union (go env m1) (go env m2)
  | Op (o, _, _) -> String.Set.singleton o
  | App (Fun (_, body), _) -> ops_set body.ty.op_sig
  | App (v, _) -> (
      match value_sort ~self ~self_sort env v with
      | Some (Sort.SArrow (_, c)) -> ops_set c.op_sig
      | _ -> ops_set m.ty.op_sig)
  | Handle (h, body) ->
      let fin =
        match body.ty.cont_eff with
        | Sort.Eff (_, c_fin) -> ops_set c_fin.op_sig
        | _ -> ops_set m.ty.op_sig
      in
      let outward =
        List.filter_map h.clauses ~f:(fun cl ->
            match cl.kind with
            | Clause_TR | Clause_FWD -> Some (ops_set cl.body.ty.op_sig)
            | Clause_ATM -> None)
      in
      let forwarded =
        List.filter (sig_atp st body.ty.op_sig) ~f:(fun op ->
            not (List.exists h.clauses ~f:(fun cl -> String.equal cl.op op)))
      in
      List.fold (String.Set.of_list forwarded :: outward) ~init:fin
        ~f:Set.union

(* the own sort of a value in callee position, if known *)
and value_sort ~self ~self_sort env (v : value) : Sort.t option =
  match v with
  | Var (x, _) when Ident.tvar_equal x self -> Some self_sort
  | Var (x, info) -> (
      match List.Assoc.find env x ~equal:Ident.tvar_equal with
      | Some s -> Some s
      | None -> (
          match (info.own, info.at) with
          | Some s, _ -> Some s
          | None, Some c -> Some c.val_type
          | None, None -> None))
  | Fun _ | Const _ | Tuple _ -> None

(* the function sort of the value a body-level [let] binds *)
and bound_sort st ~self ~self_sort env (m : comp) : Sort.t option =
  match m.desc with
  | Return v -> value_sort ~self ~self_sort env v
  | App (v, _) -> (
      match value_sort ~self ~self_sort env v with
      | Some (Sort.SArrow (_, c)) -> Some c.val_type
      | _ -> None)
  | Handle (_, body) -> (
      (* the answer a handling construct produces has the value sort of its
         final computation type; the binder's own sort may be the wider sort
         of the position that uses it, which would let the handled
         operations escape through the call of the answer.  That narrower
         sort is the image's only where [handle] coerces the final answer to
         the construct's own type, or where the two value sorts have equal
         slots; elsewhere the answer's image takes the construct's own
         slots, so [None] lets [value_sort] read the binder's own sort.
         A coercion decided here but refused while built is a refusal in a
         narrowed body ([handle]). *)
      match body.ty.cont_eff with
      | Sort.Eff (_, c_fin)
        when final_answer_coerced st ~c_fin ~own_ty:m.ty
             || same_shape st c_fin.val_type m.ty.val_type ->
          Some c_fin.val_type
      | _ -> None)
  | _ -> None

(* [narrowed_sig st ~self fsort body]: [Some sigma'] when the least
   signature of the rule above that holds every ATP operation of [fsort]'s
   latent signature (condition (N) above, by construction) is strictly
   smaller than that latent signature ([fsort] is the recursive function's
   own sort, [fun x -> body]), [None] otherwise, and [None] when that
   signature is not closed or an escaping operation is outside it (an
   annotation this rule does not read).  Guarantees of [Some sigma']:
   [sigma'] lists a subset of the latent signature's entries, unchanged,
   holds all its ATP operations, and contains every operation [escaping]
   finds when [self] has latent signature [sigma']. *)
let narrowed_sig st ~self (fsort : Sort.t) (body : comp) : Sort.o option =
  match fsort with
  | Sort.SArrow (a, ({ op_sig = Sort.OpSig (map, None); _ } as c)) ->
      let full = String.Set.of_list (List.map map ~f:fst) in
      let sig_of ops =
        Sort.OpSig (List.filter map ~f:(fun (op, _) -> Set.mem ops op), None)
      in
      let rec lfp cur =
        let self_sort = Sort.SArrow (a, { c with op_sig = sig_of cur }) in
        let next = Set.union cur (escaping st ~self ~self_sort [] body) in
        if not (Set.is_subset next ~of_:full) then None
        else if Set.equal next cur then Some cur
        else lfp next
      in
      let atp = String.Set.of_list (List.filter st.atp_ops ~f:(Set.mem full)) in
      Option.bind (lfp atp) ~f:(fun least ->
          if Set.length least < Set.length full then Some (sig_of least)
          else None)
  | _ -> None

(* [narrow_own ~self sg m]: [m] with every occurrence of the variable [self]
   reading its own sort's latent signature as [sg] *)
let rec narrow_own_value ~self sg (v : value) : value =
  match v with
  | Var (x, ({ own = Some (Sort.SArrow (a, c)); _ } as info))
    when Ident.tvar_equal x self ->
      Var (x, { info with own = Some (Sort.SArrow (a, { c with op_sig = sg })) })
  | Var _ | Const _ -> v
  | Fun (b, m) -> Fun (b, narrow_own ~self sg m)
  | Tuple vs -> Tuple (List.map vs ~f:(narrow_own_value ~self sg))

and narrow_own ~self sg (m : comp) : comp =
  let v = narrow_own_value ~self sg and c = narrow_own ~self sg in
  let desc =
    match m.desc with
    | Return x -> Return (v x)
    | Let (b, m1, m2) -> Let (b, c m1, c m2)
    | App (x, y) -> App (v x, v y)
    | If (x, m1, m2) -> If (v x, c m1, c m2)
    | Assert x -> Assert (v x)
    | Op (o, xs, k) -> Op (o, List.map xs ~f:v, k)
    | Handle (h, body) ->
        Handle
          ( {
              ret = (fst h.ret, c (snd h.ret));
              clauses =
                List.map h.clauses ~f:(fun cl -> { cl with body = c cl.body });
            },
            c body )
    | (Fail | Rand _ | Event _) as d -> d
  in
  { m with desc }

(* a handler for [op] that fails: the image of a slot of the larger
   signature that, by the claim above, is never applied *)
let dummy_handler st op =
  let xs = List.init (max 1 (st.n_params op)) ~f:(fun _ -> st.fresh "x") in
  let ks = if mem_op st.atm_ops op then [ st.fresh "k" ] else [] in
  Epcf.lams (xs @ ks) Epcf.Fail

(* [narrowed_thunk st c ~pure ~sg ~small]: the thunk of the body [c] of
   signature [sg] as a thunk of the smaller signature [small]: it takes
   [small]'s slots and a continuation taking [small]'s TR clauses, and runs
   [c] with [sg]'s slots, those outside [small] filled by [dummy_handler],
   and the continuation adapted to take [sg]'s TR clauses (dropping those
   [small] lacks).  [small] as [narrowed_sig] returns it holds every ATP
   operation of [sg], so the adaptation is the identity there and the ATM
   handlers of [small], passed to [c] unwrapped, call their continuations
   with the TR clauses [c]'s image expects *)
let narrowed_thunk st c ~pure ~(sg : Sort.o) ~(small : Sort.o) =
  let hs = fresh_hs st small in
  let k = st.fresh "k" in
  let h =
    List.map (sig_slots st sg) ~f:(fun op ->
        match List.Assoc.find hs op ~equal:String.equal with
        | Some x -> (op, Epcf.Var x)
        | None -> (op, dummy_handler st op))
  in
  let big = sig_atp st sg and sm = sig_atp st small in
  let k' =
    if pure || List.equal String.equal big sm then Epcf.Var k
    else
      let y = st.fresh "y" in
      let hb = List.map big ~f:(fun o -> (o, st.fresh "h")) in
      Epcf.lams
        (y :: List.map hb ~f:snd)
        (apps st (Epcf.Var k)
           (Epcf.Var y
           :: List.map sm ~f:(fun o ->
               Epcf.Var (List.Assoc.find_exn hb o ~equal:String.equal))))
  in
  Epcf.lams (List.map hs ~f:snd @ [ k ]) (at st c ~pure { h; k = k' })
