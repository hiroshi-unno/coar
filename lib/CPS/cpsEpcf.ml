(* Back end B1 for the selective scheme: an effect-annotated program to a
   higher-order recursion scheme, in two steps.

   (1) [epcf_of_program]: scheme O25 ([SchemeO25]) on every item, under the
   top-level clauses.  Sekiyama, Dal Lago and Unno (OOPSLA 2025, Theorem 4)
   run a program [M : Sigma |> T / box] whose escaping operations are all ATP
   as [[M]](v, 1) with [v_i = lam x. sigma_i(x; y. return y)].  A program of
   their earlier calculus (Sekiyama and Unno, OOPSLA 2024) may also let ATM
   operations escape; its top-level clauses there are
   [lam x, k. sigma_i(x; y. k y)] with the final continuation
   [lam x. return x] (OOPSLA 2024, Theorem 2).  In the selective calculus a
   continuation also takes the TR clauses of its call site and returns a
   thunk of its answer type, so an escaping ATM operation's clause is
   [lam x, k. sigma(x; y. k y v#)], whose answer is that thunk, and an impure
   item runs once, at the end, as
   [let t = [[M]](v, lam x, h#. return (lam h, k. return x)) in t u 1]
   (running the thunk inside the clause as well ran it twice and gave the
   clause a result sort other than the answer thunk a call site expects),
   where [u] are the slots of the top-level answer type, whose signature is
   empty, so [u] is the empty sequence:
   both theorems' readings, with the answer type a pure computation type at
   the top level (argued, not proved: the papers state no theorem for the
   mixed case).  The clauses are globals, since each refers to all of them.

   (2) [hors_of_epcf]: the call-by-value CPS transformation of EPCF (Plotkin,
   "Call-by-name, call-by-value and the lambda-calculus", TCS 1975) with the
   effect tree as the answer type: [return v] passes [v] to the continuation,
   a function takes its argument and then its continuation, [if] and
   [assert] become the branching terminal [if] of the specification's
   alphabet, and an escaping operation call [sigma(vs; y. e)] the terminal
   [op<Sigma>] applied to [vs] and to the image of [e] for each value [y] of
   the result sort the operation's [eff] declaration gives.  The
   continuation is static where it is known (no administrative redex
   survives) and is reified as a dynamic abstraction, lambda-lifted by
   [CpsHors.lift], where it is passed to a function or used twice.  Booleans
   are trees ([tt], [ff], [not], [and], ...), as in the HORS of EffCaml's
   generator, so the automaton reads a condition at the [if] node.

   Why the second step: O25's image is direct style where the source is
   answer-type polymorphic, so a function may return a value computed by an
   escaping operation; a recursion scheme cannot return a value through a
   tree node, so the image is CPS-transformed once more, uniformly.  The
   selective step is what makes the source typable with a simply typed image;
   the second step keeps it simply typed (every computation becomes a
   function into the tree sort [o], so the branches of [if] are always
   ground, whatever the answer types).

   Contract of [of_program]: on a program the scheme translates, the result
   is closed, its first rule is the start symbol, and [CpsHors.check_sorts]
   accepts it (else an [Error] naming the clash); an input outside the
   scheme is an [Error] naming why. *)

open Core
open Common.Ext
open Ast
open CpsLang

exception Refused of string

let refuse fmt = ksprintf (fun s -> raise (Refused s)) fmt

module T = CpsScheme.Traverse (SchemeO25)

(** {2 Step 1: the selective scheme on the program} *)

(* every operation's kind, read from the calls and the clauses (they agree
   when the elaboration reads kinds per operation); an operation neither
   performed nor handled is ATM *)
let op_kinds (prog : program) =
  let tbl = Hashtbl.Poly.create () in
  let note op k =
    match Hashtbl.Poly.find tbl op with
    | None -> Hashtbl.Poly.set tbl ~key:op ~data:k
    | Some k' ->
        if not (Stdlib.( = ) k k') then
          refuse
            "[O25] operation %s is both answer-type preserving and modifying" op
  in
  let params = Hashtbl.Poly.create () in
  let note_params op n =
    if not (Hashtbl.Poly.mem params op) then Hashtbl.Poly.set params ~key:op ~data:n
  in
  let rec comp (m : comp) =
    match m.desc with
    | Return v | Assert v -> value v
    | Let (_, m1, m2) ->
        comp m1;
        comp m2
    | App (v, w) ->
        value v;
        value w
    | If (v, m1, m2) ->
        value v;
        comp m1;
        comp m2
    | Op (o, vs, k) ->
        note o k;
        note_params o (List.length vs);
        List.iter vs ~f:value
    | Handle (h, body) ->
        comp body;
        comp (snd h.ret);
        List.iter h.clauses ~f:(fun cl ->
            (match cl.kind with
            | Clause_ATM -> note cl.op ATM
            | Clause_TR | Clause_FWD -> note cl.op ATP);
            note_params cl.op (List.length cl.params);
            comp cl.body)
    | Fail | Rand _ | Event _ -> ()
  and value = function
    | Fun (_, m) -> comp m
    | Tuple vs -> List.iter vs ~f:value
    | Var _ | Const _ -> ()
  in
  List.iter prog.items ~f:(fun it -> comp it.body);
  let ops =
    match prog.eff_ops with
    | Some ops -> List.map ops ~f:fst
    | None -> Hashtbl.Poly.keys tbl |> List.sort ~compare:String.compare
  in
  let kind op = Option.value ~default:ATM (Hashtbl.Poly.find tbl op) in
  ( List.filter ops ~f:(fun op -> Stdlib.( = ) (kind op) ATM),
    List.filter ops ~f:(fun op -> Stdlib.( = ) (kind op) ATP),
    fun op -> Option.value ~default:0 (Hashtbl.Poly.find params op) )

let epcf_of_program ?(coerce_branches = true) ?(answer_coercion = true)
    ?(narrow_rec_sig = false) (prog : program) n_items :
    Epcf.program =
  let prog_vars = vars_program prog in
  let fresh prefix =
    Ident.mk_fresh_tvar_avoiding ~prefix ~taken:(Set.mem prog_vars) ()
  in
  let atm_ops, atp_ops, n_of = op_kinds prog in
  let st0 =
    SchemeO25.
      {
        venv = [];
        fresh;
        atm_ops;
        atp_ops;
        n_params = n_of;
        coerce_branches;
        answer_coercion;
        narrowed_body = false;
      }
  in
  let params op = List.init (max 1 (n_of op)) ~f:(fun _ -> fresh "x") in
  let real_args op xs =
    if n_of op = 0 then [] else List.map xs ~f:(fun x -> Epcf.Var x)
  in
  let globals_of ops =
    List.map ops ~f:(fun op -> (op, fresh ("Top" ^ String.capitalize op)))
  in
  let g_atm = globals_of atm_ops and g_atp = globals_of atp_ops in
  let vh = List.map (g_atm @ g_atp) ~f:(fun (op, g) -> (op, Epcf.Global g)) in
  let vh_atp = List.map g_atp ~f:(fun (_, g) -> Epcf.Global g) in
  let apps v ws = Epcf.apps ~fresh:(fun () -> fresh "t") v ws in
  (* the slots passed to a thunk of the top-level answer type: that type's
     signature is empty (an escaping ATM operation's answer types are ground
     at the top level) and a thunk takes the slots of its own signature, so
     there are none; passing the top-level clauses there would make a
     clause's sort contain itself *)
  let top_slots = [] in
  let top_atp =
    List.map g_atp ~f:(fun (op, g) ->
        let xs = params op in
        let y = fresh "y" in
        (g, Epcf.lams xs (Epcf.Op (op, real_args op xs, y, Epcf.Ret (Epcf.Var y)))))
  in
  let top_atm =
    List.map g_atm ~f:(fun (op, g) ->
        let xs = params op in
        let k = fresh "k" and y = fresh "y" in
        ( g,
          Epcf.lams (xs @ [ k ])
            (Epcf.Op
               (op, real_args op xs, y, apps (Epcf.Var k) (Epcf.Var y :: vh_atp)))
        ))
  in
  let final_k =
    let x = fresh "x" in
    let hb = List.map atp_ops ~f:(fun _ -> fresh "h") in
    let o = fresh "o" in
    Epcf.lams (x :: hb) (Epcf.Ret (Epcf.lams (top_slots @ [ o ]) (Epcf.Ret (Epcf.Var x))))
  in
  let items = List.take prog.items n_items in
  let rec go st = function
    | [] -> Epcf.Ret Epcf.Unit
    | (it : item) :: rest ->
        let x = fresh (Ident.name_of_tvar it.name) in
        let st' = { st with SchemeO25.venv = (it.name, Epcf.Var x) :: st.SchemeO25.venv } in
        if it.is_pure then
          (* under [narrow_rec_sig], a recursive function whose latent
             signature is larger than what escapes its body is translated at
             the smaller one, and every use of it, here and in the later
             items, reads its own sort narrowed
             ([SchemeO25.narrowed_sig]) *)
          let narrowed =
            match it.body.desc with
            | Return (Fun (b, m)) when it.is_rec && narrow_rec_sig ->
                Option.map
                  (SchemeO25.narrowed_sig st ~self:it.name
                     it.body.ty.val_type m)
                  ~f:(fun sg -> (b, m, sg))
            | _ -> None
          in
          (match narrowed with
          | Some (b, m, sg) ->
              eprintf "[O25] narrowed the signature of %s from %s to %s\n%!"
                (Ident.name_of_tvar it.name)
                (LogicOld.Term.str_of_opsig m.ty.op_sig)
                (LogicOld.Term.str_of_opsig sg);
              let m = SchemeO25.narrow_own ~self:it.name sg m in
              let rest =
                List.map rest ~f:(fun (it' : item) ->
                    { it' with body = SchemeO25.narrow_own ~self:it.name sg it'.body })
              in
              let xb, st_b = SchemeO25.bind st' b in
              let c = T.comp { st_b with SchemeO25.narrowed_body = true } m in
              let v =
                Epcf.lams [ xb ]
                  (Epcf.Ret
                     (SchemeO25.narrowed_thunk st' c
                        ~pure:(SchemeO25.pure_c m.ty) ~sg:m.ty.op_sig ~small:sg))
              in
              Epcf.Let (x, Epcf.Ret (Epcf.Fix (x, v)), go st' rest)
          | None ->
              let v =
                match it.body.desc with
                | Return v -> T.value (if it.is_rec then st' else st) v
                | _ -> refuse "[O25] a pure item that is not a value"
              in
              let v = if it.is_rec then Epcf.Fix (x, v) else v in
              Epcf.Let (x, Epcf.Ret v, go st' rest))
        else if it.is_rec then refuse "[O25] a recursive impure top-level item"
        else
          let c = T.comp st it.body in
          let e =
            if c.SchemeO25.own then c.SchemeO25.tr SchemeO25.{ h = vh; k = Epcf.One }
            else
              let t = fresh "t" in
              Epcf.Let
                ( t,
                  c.SchemeO25.tr SchemeO25.{ h = vh; k = final_k },
                  apps (Epcf.Var t) (top_slots @ [ Epcf.One ]) )
          in
          Epcf.Let (x, e, go st' rest)
  in
  let main = go st0 items in
  { globals = top_atm @ top_atp; main }

(** {2 Step 2: call-by-value CPS into a recursion scheme} *)

type kont = Static of (tvar list -> tterm -> tterm) | Dyn of tterm

let rec has_lam = function
  | TLam _ -> true
  | TApp (a, b) -> has_lam a || has_lam b
  | TVar _ | TNt _ | TTerm _ -> false

(* the variables a target term mentions free once lifted: a [TLam] is lifted
   to its nonterminal applied to its captured list, so it contributes exactly
   that list and its body is not entered (the body's other free variables
   are its parameters, by construction below) *)
let rec fv_tterm acc = function
  | TVar x -> Set.add acc x
  | TNt _ | TTerm _ -> acc
  | TApp (a, b) -> fv_tterm (fv_tterm acc a) b
  | TLam (_, captured, _, _) -> List.fold captured ~init:acc ~f:Set.add

(* [captured_of scope params body]: the variables of [scope], in scope order,
   that occur free in [body] and are not among [params].
   Claim: lifting [TLam (h, captured_of scope params body, params, body)]
   denotes the same tree as lifting [TLam (h, scope, params, body)].  Why: the
   lifted rule's body is unchanged, every variable it mentions free is a
   parameter or a kept captured variable, and a dropped variable occurs free
   nowhere in it, so dropping its parameter and the matching argument at the
   one call site changes no reduction; a variable that is also a parameter
   is dropped from the captured part because an occurrence denotes the
   innermost binder (the parameter); a name repeated in [scope] keeps every
   copy, as before, for [CpsHors.lift] to disambiguate.  Capturing the whole
   scope gave rules of 45-47 parameters where 9 sufficed, which the model
   checker could not decide within 300 s. *)
let captured_of scope params body =
  let fvs = fv_tterm Set.Poly.empty body in
  List.filter scope ~f:(fun v ->
      Set.mem fvs v && not (List.mem params v ~equal:Ident.tvar_equal))

(* [hors_of_epcf ~fresh ~results p]: the rules of the recursion scheme, the
   start symbol's first; [results op] lists the values of [op]'s result sort
   as trees.  Each dynamic abstraction and each recursive rule captures only
   the variables of its scope that its body mentions free ([captured_of]). *)
let hors_of_epcf ~fresh ~results (p : Epcf.program) =
  let rules = ref [] in
  let lam hint scope params body =
    TLam (hint, captured_of scope params body, params, body)
  in
  let globals =
    List.map p.globals ~f:(fun (g, _) -> (g, Ident.Tvar ("G" ^ Ident.name_of_tvar g)))
  in
  let rec value scope env (v : Epcf.v) =
    match v with
    | Epcf.Var x -> (
        match Map.Poly.find env x with Some t -> t | None -> TVar x)
    | Global g -> TNt (List.Assoc.find_exn globals g ~equal:Ident.tvar_equal)
    | Bool true -> TTerm "tt"
    | Bool false -> TTerm "ff"
    | Unit | One -> TTerm "unit"
    | Lam (x, e) ->
        let k = fresh "k" in
        let scope' = scope @ [ x; k ] in
        lam "Lam" scope [ x; k ] (comp scope' env e (Dyn (TVar k)))
    | Fix (f, Lam (x, e)) ->
        (* the rule's captured variables are those its body mentions, but the
           body mentions the rule itself applied to them: the body is built
           once with the bare nonterminal for [f] to find them (its rules are
           discarded), then again with [f] applied to them.  The two builds
           have the same shape (an application of a nonterminal holds no
           abstraction either way), and the second mentions no variable the
           first did not, so the found list is closed under the second. *)
        let nt = fresh "Fix" in
        let k = fresh "k" in
        let scope' = scope @ [ x; k ] in
        let build captured =
          let self = tapps (TNt nt) (List.map captured ~f:tvar) in
          let env = Map.Poly.set env ~key:f ~data:self in
          (self, comp scope' env e (Dyn (TVar k)))
        in
        let saved = !rules in
        let _, body0 = build [] in
        rules := saved;
        let captured = captured_of scope [ x; k ] body0 in
        let self, body = build captured in
        rules := (nt, (captured @ [ x; k ], body)) :: !rules;
        self
    | Fix _ -> refuse "[hors] a recursive value that is not a function"
    | Tuple vs ->
        tapps (TTerm ("tuple" ^ string_of_int (List.length vs)))
          (List.map vs ~f:(value scope env))
    | PrimApp (p, vs) -> tapps (TTerm p) (List.map vs ~f:(value scope env))
  and comp scope env (e : Epcf.c) k =
    match e with
    | Epcf.Ret v -> apply scope k (value scope env v)
    | Let (x, e1, e2) ->
        comp scope env e1
          (Static
             (fun scope' t ->
               if not (has_lam t) then
                 comp scope' (Map.Poly.set env ~key:x ~data:t) e2 k
               else
                 let env' = Map.Poly.remove env x in
                 TApp
                   ( lam "Klet" scope' [ x ] (comp (scope' @ [ x ]) env' e2 k),
                     t )))
    | App (v, w) ->
        tapps (value scope env v) [ value scope env w; reify scope k ]
    | If (v, e1, e2) ->
        let k = share scope k in
        tapps (TTerm "if")
          [ value scope env v; comp scope env e1 k; comp scope env e2 k ]
    | Op (o, vs, y, e) ->
        let k = share scope k in
        let env' = Map.Poly.remove env y in
        tapps
          (TTerm ("op" ^ String.capitalize o))
          (List.map vs ~f:(value scope env)
          @ List.map (results o) ~f:(fun r ->
              comp scope (Map.Poly.set env' ~key:y ~data:r) e k))
    | Fail -> TTerm "fail"
  and reify scope = function
    | Dyn t -> t
    | Static f ->
        let r = fresh "r" in
        lam "K" scope [ r ] (f (scope @ [ r ]) (TVar r))
  and share scope k = match k with Dyn _ -> k | Static _ -> Dyn (reify scope k)
  and apply scope k t =
    match k with Dyn d -> TApp (d, t) | Static f -> f scope t
  in
  let start = fresh "S" in
  let main =
    comp [] Map.Poly.empty p.main (Static (fun _ _ -> TTerm "unit"))
  in
  let global_rules =
    List.map p.globals ~f:(fun (g, v) ->
        ( List.Assoc.find_exn globals g ~equal:Ident.tvar_equal,
          ([], value [] Map.Poly.empty v) ))
  in
  ((start, ([], main)) :: global_rules) @ List.rev !rules

(* the values of an operation's result sort, as its [eff] declaration gives
   it ([op_results]); a result that is not declared as a type gives one
   child, applied to [()], as the scheme of EffCaml's generator does *)
let results_of (prog : program) op =
  match List.Assoc.find prog.op_results op ~equal:String.equal with
  | Some s -> CpsHors.enum_values ~complete:false s
  | None -> [ TTerm "unit" ]

(* [of_program ~print ?coerce_branches ?answer_coercion prog n]: the recursion
   scheme of the first [n] items of [prog] under scheme O25 followed by the
   call-by-value CPS; [coerce_branches] (default on) is [SchemeO25]'s
   coercion of an [if] branch to the [if]'s computation type, and
   [answer_coercion] (default on) its coercion of a handling construct's
   answer, and [narrow_rec_sig] (default off) the narrowing of a recursive
   function's signature to what escapes its body ([SchemeO25.narrowed_sig]) *)
let of_program ?(print = fun _ -> ()) ?coerce_branches ?answer_coercion
    ?narrow_rec_sig (prog : program) n_items : (HOMC.RSFD.t, string) Result.t =
  try
    let p =
      epcf_of_program ?coerce_branches ?answer_coercion ?narrow_rec_sig prog
        n_items
    in
    print (lazy ("[O25] EPCF image:\n" ^ Epcf.str_of_program p));
    let prog_vars = vars_program prog in
    let fresh prefix =
      Ident.mk_fresh_tvar_avoiding ~prefix ~taken:(Set.mem prog_vars) ()
    in
    let rules = hors_of_epcf ~fresh ~results:(results_of prog) p in
    let names =
      Set.Poly.of_list (List.map rules ~f:fst) |> Set.union prog_vars
    in
    let rsfd = CpsHors.lift ~taken:(Set.mem names) rules in
    match CpsHors.check_sorts rsfd with
    | Ok _ -> Ok rsfd
    | Error m ->
        (* the scheme the sort check refused, under its own nonterminal
           names (those the message gives), for the trace *)
        print
          (lazy
            (Format.asprintf "[O25] ill-sorted recursion scheme:@\n@[<v>%a@]"
               (HOMC.RSFD.pr_rules []) rsfd));
        Error ("[O25] the recursion scheme is ill-sorted: " ^ m)
  with
  | Refused msg | SchemeO25.Refused msg | CpsHors.Refused msg -> Error msg
  | Failure msg -> Error ("[O25] " ^ msg)
