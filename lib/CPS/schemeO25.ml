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

let if_ st _m v c1 c2 =
  let own = c1.own && c2.own in
  {
    own;
    tr =
      (fun ctx ->
        share st ctx (fun ctx ->
            Epcf.If (v, at st c1 ~pure:own ctx, at st c2 ~pure:own ctx)));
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
   applied to the outer handlers restricted to [C_fin]'s signature. *)
let handle st (m : comp) (h : handler) ~ret ~clauses c_body =
  let body = match m.desc with Handle (_, body) -> body | _ -> assert false in
  let x_r, m_r = h.ret in
  let own =
    match body.ty.cont_eff with
    | Sort.Eff (_, c_fin) -> pure_c c_fin
    | _ -> pure_c m_r.ty
  in
  let sg_ini, sg_fin =
    match body.ty.cont_eff with
    | Sort.Eff (c_ini, c_fin) -> (c_ini.op_sig, c_fin.op_sig)
    | _ -> (m.ty.op_sig, m.ty.op_sig)
  in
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
                                (thunk st c ~pure:(pure_c cl.body.ty) ~sg:sg_fin) )))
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
           (Epcf.Ret (thunk st c_r ~pure:(pure_c m_r.ty) ~sg:sg_ini)))
    in
    let e_body = at st c_body ~pure:false { h = w_atm @ w_atp; k = ret_v } in
    let t = st.fresh "t" in
    let core =
      Epcf.Let
        ( t,
          e_body,
          apps st (Epcf.Var t) (restrict st ctx.h sg_fin @ [ k_for st ctx sg_fin ])
        )
    in
    List.fold !binds ~init:core ~f:(fun acc (x, v) -> Epcf.Let (x, Epcf.Ret v, acc))
  in
  { own; tr }

let rand _ _ _ = refuse "[O25] rand has no rule"
let event _ _ _ = refuse "[O25] events have no rule"
