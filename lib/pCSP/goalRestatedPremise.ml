open Core

(* A syntactic satisfiability proof for an input whose one goal restates, through one unknown, a
   premise of every clause that concludes that unknown -- the shape a verifier emits for a
   postcondition copied through a call: the callee's postcondition [B] is a premise of the call
   clause [... /\ B(r) => p(r, ..)], and the goal reads [p(r', ..) /\ A /\ not B(r') => false].

   The input is read as s-expressions, before the reader inlines definitions, eliminates
   predicates or normalises anything: after those steps the two copies of [B] no longer look
   alike (the premise's literals are negated and renormalised, the goal's universals become clause
   variables, the variables are renamed apart), so a match on the clauses a solver gets finds
   nothing, while on the written text the two are equal up to variable equalities and the names
   of bound variables.

   [find sexps] returns [Some w] only when the following model is one of the input:
   [w.pred := fun x0 .. xk -> w.body] (the dependency arguments of a [declare-dep-exists-fun]
   are implicit, as at every application) and every other unknown [:= true].  It checks:
   1. every command is one of a fixed list (declarations of datatypes, sorts, universal sorts and
      functions, unknowns of a Boolean result, definitions, assertions, [check-sat] and the
      like); anything else refuses;
   2. every assertion is [(assert (forall (B) (=> P H)))] or [(assert (=> P H))] with [H] the
      atom [false] (the goal; exactly one) or an application of an unknown with variable
      arguments, and an unknown occurs in [P] only as a top-level conjunct or as the conclusion
      [q(..)] of a top-level conjunct [g => q(..)] whose guard [g] mentions no unknown;
   3. the goal has exactly one application [p(a)] of the chosen unknown [p], and no guarded one;
      its other conjuncts that are neither unknown applications nor guarded ones are
      [R = R_1 .. R_n]; each variable is renamed through the
      goal's variable equalities to the parameter [x_k] of the first argument position it equals,
      a term or repeated argument [a_k] adds the conjunct [x_k = a_k], and the variables no
      parameter stands for are [Y]; the candidate is [body = forall Y. not (R_1 /\ .. /\ R_n)];
   4. every assertion whose head applies [p], to variables [b], has a premise conjunct that is,
      up to its own variable equalities (renamed to the parameters [b] stand for) and the names of
      bound variables, the complement of some [R_i] that mentions no variable of [Y];
   5. every universal function the candidate mentions, directly or through a definition, is in
      [p]'s dependency set, and [p] is declared by [declare-dep-exists-fun] (a plain
      [declare-fun]'s set is not computed here, so it refuses).
   Why the model is one: with every other unknown [true], an assertion whose head applies another
   unknown is valid; a guarded conjunct [g => q(..)] of the goal applies an unknown [q] other than
   [p], so it reads [g => true], which is [true]; the goal reads [body(a) /\ R => false], and under the goal's equalities
   [body(a)] instantiates [Y] at the goal's own values, so it says [not R]; an assertion with head
   [p(b)] has a premise equal (under its equalities, which are premises) to [not R_i(b)], which
   falsifies the conjunction for every [Y], since [R_i] mentions none of them, whatever its other
   premises (guarded ones included) say.  Each step is a
   rule of first-order logic applied to the written formulas: no symbol is interpreted, so the
   proof holds in every model of every theory, as the satisfiability of an input with
   interpretation-dependent terms requires; and the candidate mentions only universals in [p]'s
   dependency set, so it is a model the dependency restriction admits.  [None] says nothing. *)

module S = Ppx_sexp_conv_lib.Sexp

type witness = {
  pred : string;
  params : (string * S.t) list;
      (** [x_k] and its sort, the declared arguments in order *)
  body : S.t;
  deps : string list;
      (** [pred]'s dependency set, in declared order: its leading arguments *)
  others : string list;  (** the other unknowns, each [:= true] *)
}

let atom_is s = function S.Atom a -> String.equal a s | _ -> false

let is_var = function
  | S.Atom a ->
      String.length a > 1
      && Char.equal a.[0] 'v'
      && String.for_all (String.drop_prefix a 1) ~f:Char.is_digit
  | _ -> false

let rec flat_and = function
  | S.List (S.Atom "and" :: cs) -> List.concat_map cs ~f:flat_and
  | c -> [ c ]

(* commands this proof understands; any other refuses *)
let known_command = function
  | "set-logic" | "set-info" | "set-option" | "declare-datatypes"
  | "declare-datatype" | "declare-sort" | "define-sort" | "declare-forall-sort"
  | "declare-forall-fun" | "declare-dep-exists-fun" | "declare-fun"
  | "define-fun" | "define-fun-rec" | "define-funs-rec" | "assert" | "check-sat"
  | "get-model" | "exit" ->
      true
  | _ -> false

(* union-find over the variables a list of conjuncts equates *)
let classes conj =
  let par = Hashtbl.create (module String) in
  let rec find x =
    match Hashtbl.find par x with
    | Some y when not (String.equal x y) -> find y
    | _ -> x
  in
  List.iter conj ~f:(function
    | S.List [ S.Atom "="; (S.Atom a as x); (S.Atom b as y) ]
      when is_var x && is_var y ->
        let ra = find a and rb = find b in
        if not (String.equal ra rb) then Hashtbl.set par ~key:ra ~data:rb
    | _ -> ());
  find

(* [canon fv t]: [t] with each bound variable renamed by its position of binding and each free
   variable [v] renamed by [fv v]; equal results are alpha-equivalent up to [fv] *)
let canon fv t =
  let count = ref 0 in
  let rec go env = function
    | S.Atom a as t -> (
        match List.Assoc.find env a ~equal:String.equal with
        | Some b -> S.Atom b
        | None -> if is_var t then S.Atom (fv a) else t)
    | S.List [ (S.Atom ("forall" | "exists") as q); S.List binds; body ] ->
        let env, binds =
          List.fold_map binds ~init:env ~f:(fun env -> function
            | S.List [ S.Atom x; sort ] ->
                incr count;
                let b = sprintf "b!%d" !count in
                ((x, b) :: env, S.List [ S.Atom b; sort ])
            | s -> (env, s))
        in
        S.List [ q; S.List binds; go env body ]
    | S.List ts -> S.List (List.map ts ~f:(go env))
  in
  (* the counter is local to this call, so the bound names follow the order of binding in [t] *)
  go [] t

let canon_string fv t =
  (* bound names by order of binding within [t] alone *)
  S.to_string (canon fv t)

let complement = function
  | S.List [ S.Atom "not"; d ] -> d
  | d -> S.List [ S.Atom "not"; d ]

let rec atoms acc = function
  | S.Atom a -> Set.add acc a
  | S.List ts -> List.fold ts ~init:acc ~f:atoms

(* [find_all ~restated sexps]: with [~restated:true], the unknowns for which every check of
   [find] (below) passes; with [~restated:false], the unknowns for which checks 1, 3 and 5 pass
   on the goal alone -- the goal-derived candidate, with no claim that it is a model: an
   assertion of another shape is then skipped rather than refused (only the goal's shape and its
   unknowns' places are needed to build the candidate) and check 4 is not made.  In both modes a
   premise conjunct [g => q(..)] ([g] mentioning no unknown) may stand where an unknown is
   applied: with every other unknown [true] it is [true] and is left out of [R] (an unknown [p]
   the goal applies so is not tried).  The unknowns in the order the goal applies them, without
   repetitions. *)
let find_all ~restated (sexps : S.t list) : witness list =
  let exception Refuse in
  try
    (* 1. commands *)
    List.iter sexps ~f:(function
      | S.List (S.Atom c :: _) when known_command c -> ()
      | _ -> raise Refuse);
    let unknowns =
      List.filter_map sexps ~f:(function
        | S.List
            [
              S.Atom "declare-dep-exists-fun";
              S.Atom p;
              S.List deps;
              S.List args;
              ret;
            ] ->
            if not (atom_is "Bool" ret) then raise Refuse;
            Some (p, (Some deps, args))
        | S.List [ S.Atom "declare-fun"; S.Atom p; S.List args; ret ] ->
            (* a [declare-fun] of another result is an uninterpreted symbol only under the
               satisfiability reading; not handled *)
            if not (atom_is "Bool" ret) then raise Refuse;
            Some (p, (None, args))
        | _ -> None)
    in
    let is_unknown a = List.Assoc.mem unknowns a ~equal:String.equal in
    let unknown_app = function
      | S.List (S.Atom p :: _) when is_unknown p -> Some p
      | S.Atom p when is_unknown p -> Some p
      | _ -> None
    in
    (* [guarded_app c]: [Some q] when [c] is [(=> g (q ..))], [q] an unknown and
       [g] mentioning none *)
    let guarded_app = function
      | S.List [ S.Atom "=>"; g; h ] -> (
          match unknown_app h with
          | Some q
            when not
                   (Set.exists
                      (atoms (Set.empty (module String)) g)
                      ~f:is_unknown) ->
              Some q
          | _ -> None)
      | _ -> None
    in
    let forall_funs =
      List.filter_map sexps ~f:(function
        | S.List (S.Atom "declare-forall-fun" :: S.Atom f :: _) -> Some f
        | _ -> None)
      |> Set.of_list (module String)
    in
    let definitions =
      List.filter_map sexps ~f:(function
        | S.List
            [ S.Atom ("define-fun" | "define-fun-rec"); S.Atom f; _; _; body ]
          ->
            Some (f, body)
        | S.List [ S.Atom "define-funs-rec"; S.List decls; S.List bodies ] -> (
            match List.zip decls bodies with
            | Ok pairs ->
                (* one entry per definition is enough for the reach below: map the first name
                   to every body *)
                Some
                  ( (match decls with
                    | S.List (S.Atom f :: _) :: _ -> f
                    | _ -> raise Refuse),
                    S.List (List.map pairs ~f:snd) )
            | Unequal_lengths -> raise Refuse)
        | _ -> None)
    in
    (* 2. assertions as (binders, premise conjuncts, head) *)
    let clauses =
      List.filter_map sexps ~f:(function
        | S.List [ S.Atom "assert"; a ] -> (
            try
              let binds, imp =
                match a with
                | S.List [ S.Atom "forall"; S.List binds; imp ] -> (binds, imp)
                | imp -> ([], imp)
              in
              let prem, head =
                match imp with
                | S.List [ S.Atom "=>"; p; h ] -> (flat_and p, h)
                | _ -> raise Refuse
              in
              (* an unknown only as a top-level premise conjunct or as the
                 conclusion of a guarded one: with every unknown but the chosen
                 one [true], a guarded application of another reads [true]
                 (one of the chosen unknown in the goal is refused when [R] is
                 built), and in any other assertion a premise is never needed
                 by the proof (check 4 needs one premise, and the others only
                 strengthen the hypothesis) *)
              List.iter prem ~f:(fun c ->
                  match unknown_app c with
                  | Some _ -> ()
                  | None when Option.is_some (guarded_app c) -> ()
                  | None ->
                      if
                        Set.exists
                          (atoms (Set.empty (module String)) c)
                          ~f:is_unknown
                      then raise Refuse);
              (match head with
              | S.Atom "false" -> ()
              | S.List (S.Atom p :: args) when is_unknown p ->
                  if not (List.for_all args ~f:is_var) then raise Refuse
              | _ -> raise Refuse);
              Some (binds, prem, head)
            with Refuse when not restated -> None)
        | _ -> None)
    in
    let goals, rest =
      List.partition_tf clauses ~f:(fun (_, _, h) -> atom_is "false" h)
    in
    let gbinds, gprem =
      match goals with [ (b, p, _) ] -> (b, p) | _ -> raise Refuse
    in
    let sort_of v =
      List.find_map gbinds ~f:(function
        | S.List [ S.Atom x; s ] when String.equal x v -> Some s
        | _ -> None)
    in
    let try_pred p =
      let exception Not_this in
      try
        let deps, args =
          match List.Assoc.find unknowns p ~equal:String.equal with
          | Some (Some deps, args) -> (deps, args)
          | _ -> raise Not_this
        in
        let app =
          match
            List.filter gprem ~f:(fun c ->
                match unknown_app c with
                | Some q -> String.equal p q
                | None -> false)
          with
          | [ S.List (_ :: a) ] -> a
          | _ -> raise Not_this
        in
        if List.length app <> List.length args then raise Not_this;
        (* 3. the candidate *)
        let gfind = classes gprem in
        let param = Hashtbl.create (module String) in
        let extra = ref [] in
        List.iteri app ~f:(fun k a ->
            match a with
            | S.Atom v when is_var a && not (Hashtbl.mem param (gfind v)) ->
                Hashtbl.set param ~key:(gfind v) ~data:(sprintf "grp!x%d" k)
            | _ -> extra := (k, a) :: !extra);
        let free = Hash_set.create (module String) in
        let ren_goal =
          let rec go = function
            | S.Atom v as t when is_var t -> (
                match Hashtbl.find param (gfind v) with
                | Some x -> S.Atom x
                | None ->
                    Hash_set.add free (gfind v);
                    S.Atom ("grp!y_" ^ gfind v))
            | S.Atom _ as t -> t
            | S.List ts -> S.List (List.map ts ~f:go)
          in
          go
        in
        let r =
          List.filter_map gprem ~f:(fun c ->
              match (unknown_app c, guarded_app c) with
              | Some _, _ -> None
              | None, Some q ->
                  (* [g => q(..)] with every unknown but [p] [true] is [true] *)
                  if String.equal q p then raise Not_this else None
              | None, None -> (
                  match ren_goal c with
                  | S.List [ S.Atom "="; x; y ] when S.equal x y -> None
                  | c' -> Some c'))
          @ List.rev_map !extra ~f:(fun (k, a) ->
              S.List [ S.Atom "="; S.Atom (sprintf "grp!x%d" k); ren_goal a ])
        in
        if List.is_empty r then raise Not_this;
        let ys = Hash_set.to_list free |> List.sort ~compare:String.compare in
        let ybinds =
          List.map ys ~f:(fun y ->
              match sort_of y with
              | Some s -> S.List [ S.Atom ("grp!y_" ^ y); s ]
              | None -> raise Not_this)
        in
        let neg = S.List [ S.Atom "not"; S.List (S.Atom "and" :: r) ] in
        let body =
          if List.is_empty ybinds then neg
          else S.List [ S.Atom "forall"; S.List ybinds; neg ]
        in
        (* goal-side forms usable in the proof: those mentioning no [Y], canonical *)
        let mentions_y c =
          Set.exists
            (atoms (Set.empty (module String)) c)
            ~f:(String.is_prefix ~prefix:"grp!y_")
        in
        let usable =
          List.filter_map r ~f:(fun c ->
              if mentions_y c then None
              else Some (canon_string Fn.id (complement c)))
        in
        if restated && List.is_empty usable then raise Not_this;
        (* 4. every clause concluding [p] has a premise equal to a complement *)
        let heads =
          List.filter rest ~f:(fun (_, _, h) ->
              match h with
              | S.List (S.Atom q :: _) -> String.equal p q
              | _ -> false)
        in
        if restated && List.is_empty heads then raise Not_this;
        if restated then
          List.iter heads ~f:(fun (_, prem, head) ->
              let hargs =
                match head with S.List (_ :: a) -> a | _ -> raise Not_this
              in
              let hfind = classes prem in
              let hparam = Hashtbl.create (module String) in
              List.iteri hargs ~f:(fun k a ->
                  match a with
                  | S.Atom v when not (Hashtbl.mem hparam (hfind v)) ->
                      Hashtbl.set hparam ~key:(hfind v)
                        ~data:(sprintf "grp!x%d" k)
                  | _ -> ());
              let fv v =
                match Hashtbl.find hparam (hfind v) with
                | Some x -> x
                | None -> "grp!?" ^ v
              in
              let forms =
                List.filter_map prem ~f:(fun c ->
                    match unknown_app c with
                    | Some _ -> None
                    | None -> Some (canon_string fv c))
              in
              if
                not
                  (List.exists usable ~f:(fun u ->
                       List.mem forms u ~equal:String.equal))
              then raise Not_this);
        (* 5. dependency sets *)
        let dep_names =
          List.filter_map deps ~f:(function S.Atom d -> Some d | _ -> None)
        in
        let deps = Set.of_list (module String) dep_names in
        let rec reach seen frontier =
          match frontier with
          | [] -> seen
          | a :: tl when Set.mem seen a -> reach seen tl
          | a :: tl -> (
              let seen = Set.add seen a in
              match List.Assoc.find definitions a ~equal:String.equal with
              | Some b ->
                  reach seen
                    (Set.to_list (atoms (Set.empty (module String)) b) @ tl)
              | None -> reach seen tl)
        in
        let mentioned =
          reach
            (Set.empty (module String))
            (Set.to_list (atoms (Set.empty (module String)) body))
        in
        if not (Set.is_subset (Set.inter mentioned forall_funs) ~of_:deps) then
          raise Not_this;
        Some
          {
            pred = p;
            params = List.mapi args ~f:(fun k s -> (sprintf "grp!x%d" k, s));
            body;
            deps = dep_names;
            others =
              List.filter_map unknowns ~f:(fun (q, _) ->
                  if String.equal p q then None else Some q);
          }
      with Not_this -> None
    in
    List.filter_map gprem ~f:unknown_app
    |> List.fold ~init:[] ~f:(fun seen q ->
        if List.mem seen q ~equal:String.equal then seen else q :: seen)
    |> List.rev
    |> List.filter_map ~f:try_pred
  with Refuse -> []

(* [find sexps]: the first unknown, in the order of their names, for which every check passes *)
let find (sexps : S.t list) : witness option =
  find_all ~restated:true sexps
  |> List.min_elt ~compare:(fun a b -> String.compare a.pred b.pred)

(** the input with [w.pred] defined as [w.body] and every other unknown as
    [true]: a problem with no unknown, whose assertions [find] proved valid *)
let defined_sexps (w : witness) sexps =
  let others = w.others in
  List.map sexps ~f:(function
    | ( S.List
          [
            S.Atom ("declare-dep-exists-fun" | "declare-fun");
            S.Atom p;
            _;
            S.List _;
            S.Atom "Bool";
          ]
      | S.List
          [
            S.Atom ("declare-dep-exists-fun" | "declare-fun");
            S.Atom p;
            S.List _;
            S.Atom "Bool";
          ] ) as decl ->
        let args =
          match decl with
          | S.List [ _; _; _; S.List a; _ ] -> a
          | S.List [ _; _; S.List a; _ ] -> a
          | _ -> []
        in
        let params =
          List.mapi args ~f:(fun k s ->
              S.List [ S.Atom (sprintf "grp!x%d" k); s ])
        in
        if String.equal p w.pred then
          S.List
            [
              S.Atom "define-fun";
              S.Atom p;
              S.List params;
              S.Atom "Bool";
              w.body;
            ]
        else if List.mem others p ~equal:String.equal then
          S.List
            [
              S.Atom "define-fun";
              S.Atom p;
              S.List params;
              S.Atom "Bool";
              S.Atom "true";
            ]
        else decl
    | s -> s)

(** the input with [w.pred] defined as [w.body] and every other unknown still
    declared: the input restricted to the solutions that give [w.pred] the
    candidate, so a solution of it, with [w.pred := w.body] added, is one of the
    input (the candidate mentions only universals in [w.pred]'s dependency set,
    by check 5 of [find_all]) *)
let define_pred_sexps (w : witness) sexps =
  defined_sexps { w with others = [] } sexps

(* [carried_all ~max_conjuncts sexps]: for each unknown [p] the goal applies (in the order it
   applies them, without repetitions), the goal-derived candidate carried back along the clauses
   that pass the arguments it reads unchanged -- the shape a verifier emits for a callee's
   precondition that is a conjunct of the caller's own precondition, over its unchanged
   parameters, checked at a call in the middle of the body: the fact holds at the entry and
   reaches the call only through the unknowns of the blocks in between.

   The candidate at the goal: the goal's premise conjuncts [not D] (a negated conjunction
   [not (D_1 /\ .. /\ D_n)] gives each [D_i]) whose variables are all, up to the goal's variable
   equalities, arguments of [p]; all of them must be, or [p] gets nothing (with [p] defined as a
   part of what the goal needs, the goal would not follow).  Each [D] is renamed to [p]'s
   parameters; [p := D_1 /\ ..].  Carrying: through an assertion concluding [q(h_0 .. h_m)]
   whose premise applies [r(b_0 ..)] ([r] another unknown), a conjunct [C] of [q] over the
   parameters [x_k] moves to [r] as [C] renamed by [x_k := x_j] when every [h_k] that [C] reads
   is a variable equal, by the assertion's own variable equalities, to the variable [b_j]; it moves
   to every such [r] of every such assertion, to a fixpoint (at most [max_conjuncts] per
   unknown).  An unknown receives a conjunct only when it is declared by
   [declare-dep-exists-fun] and every universal function the conjunct mentions, directly or
   through a definition, is in its dependency set (check 5 of [find_all]).

   Nothing here claims the assignment is part of a model: each list is a guess, one witness per
   unknown that received a conjunct ([others] empty, [body] the conjunction).  The caller solves
   the input with exactly those unknowns defined, so a guess that is wrong anywhere (a fact not
   carried by some clause, or not implied where it is made) makes that reading fail to answer
   [sat], never a wrong verdict; a [sat] of it, extended with the definitions, is a model of the
   input, which the dependency check makes admissible. *)
let carried_all ~max_conjuncts (sexps : S.t list) : witness list list =
  let exception Refuse in
  try
    List.iter sexps ~f:(function
      | S.List (S.Atom c :: _) when known_command c -> ()
      | _ -> raise Refuse);
    let unknowns =
      List.filter_map sexps ~f:(function
        | S.List
            [
              S.Atom "declare-dep-exists-fun";
              S.Atom p;
              S.List deps;
              S.List args;
              ret;
            ]
          when atom_is "Bool" ret ->
            Some (p, (Some deps, args))
        | S.List
            [
              S.Atom ("declare-dep-exists-fun" | "declare-fun");
              S.Atom p;
              S.List args;
              _;
            ] ->
            Some (p, (None, args))
        | _ -> None)
    in
    let is_unknown a = List.Assoc.mem unknowns a ~equal:String.equal in
    let forall_funs =
      List.filter_map sexps ~f:(function
        | S.List (S.Atom "declare-forall-fun" :: S.Atom f :: _) -> Some f
        | _ -> None)
      |> Set.of_list (module String)
    in
    let definitions =
      List.concat_map sexps ~f:(function
        | S.List
            [ S.Atom ("define-fun" | "define-fun-rec"); S.Atom f; _; _; body ]
          ->
            [ (f, body) ]
        | S.List [ S.Atom "define-funs-rec"; S.List decls; S.List bodies ] -> (
            match List.zip decls bodies with
            | Ok pairs ->
                List.filter_map pairs ~f:(function
                  | S.List (S.Atom f :: _), b -> Some (f, b)
                  | _ -> None)
            | Unequal_lengths -> raise Refuse)
        | _ -> [])
      |> fun defs ->
      let t = Hashtbl.create (module String) in
      List.iter defs ~f:(fun (f, b) ->
          ignore (Hashtbl.add t ~key:f ~data:b : [ `Ok | `Duplicate ]));
      t
    in
    (* the universal functions [t] reaches through definitions *)
    let universals_of t =
      let rec reach seen = function
        | [] -> seen
        | a :: tl when Set.mem seen a -> reach seen tl
        | a :: tl -> (
            let seen = Set.add seen a in
            match Hashtbl.find definitions a with
            | Some b ->
                reach seen
                  (Set.to_list (atoms (Set.empty (module String)) b) @ tl)
            | None -> reach seen tl)
      in
      Set.inter
        (reach
           (Set.empty (module String))
           (Set.to_list (atoms (Set.empty (module String)) t)))
        forall_funs
    in
    let admits q c =
      match List.Assoc.find unknowns q ~equal:String.equal with
      | Some (Some deps, _) ->
          let deps =
            List.filter_map deps ~f:(function S.Atom d -> Some d | _ -> None)
            |> Set.of_list (module String)
          in
          Set.is_subset (universals_of c) ~of_:deps
      | _ -> false
    in
    (* assertions as (premise conjuncts, head); an assertion of another shape is skipped: it
       only loses a carrying step, and the reading still has to satisfy it *)
    let clauses =
      List.filter_map sexps ~f:(function
        | S.List [ S.Atom "assert"; a ] -> (
            let imp =
              match a with
              | S.List [ S.Atom "forall"; _; imp ] -> imp
              | imp -> imp
            in
            match imp with
            | S.List [ S.Atom "=>"; p; h ] -> Some (flat_and p, h)
            | _ -> None)
        | _ -> None)
    in
    let gprem =
      match List.filter clauses ~f:(fun (_, h) -> atom_is "false" h) with
      | [ (p, _) ] -> p
      | _ -> raise Refuse
    in
    let apps prem =
      List.filter_map prem ~f:(function
        | S.List (S.Atom r :: args) when is_unknown r -> Some (r, args)
        | _ -> None)
    in
    (* class of each variable argument -> its first position *)
    let positions find args =
      let m = Hashtbl.create (module String) in
      List.iteri args ~f:(fun k a ->
          match a with
          | S.Atom v when is_var a ->
              ignore
                (Hashtbl.add m ~key:(find v) ~data:k : [ `Ok | `Duplicate ])
          | _ -> ());
      m
    in
    let param k = sprintf "grp!x%d" k in
    let param_index a =
      match String.chop_prefix a ~prefix:"grp!x" with
      | Some n -> Int.of_string_opt n
      | None -> None
    in
    let rename f t =
      let rec go = function
        | S.Atom a as t -> ( match f a with Some b -> S.Atom b | None -> t)
        | S.List ts -> S.List (List.map ts ~f:go)
      in
      go t
    in
    let params_of t =
      Set.filter_map
        (module Int)
        (Set.to_list (atoms (Set.empty (module String)) t)
        |> Set.of_list (module String))
        ~f:param_index
    in
    let gfind = classes gprem in
    let negated =
      List.filter_map gprem ~f:(function
        | S.List [ S.Atom "not"; d ] -> Some d
        | _ -> None)
    in
    let goal_candidate p gargs =
      let pos = positions gfind gargs in
      let ds = List.concat_map negated ~f:flat_and in
      let renamed =
        List.map ds ~f:(fun d ->
            let ok = ref true in
            let d' =
              rename
                (fun a ->
                  if is_var (S.Atom a) then (
                    match Hashtbl.find pos (gfind a) with
                    | Some k -> Some (param k)
                    | None ->
                        ok := false;
                        None)
                  else None)
                d
            in
            if !ok then Some d' else None)
      in
      if List.is_empty ds || List.exists renamed ~f:Option.is_none then None
      else
        let cs = List.filter_opt renamed in
        if List.for_all cs ~f:(admits p) then Some cs else None
    in
    let carry p cs0 =
      let cand = Hashtbl.create (module String) in
      let add q c =
        let l = Hashtbl.find_multi cand q in
        if
          List.mem l c ~equal:S.equal
          || List.length l >= max_conjuncts
          || not (admits q c)
        then false
        else (
          Hashtbl.add_multi cand ~key:q ~data:c;
          true)
      in
      List.iter cs0 ~f:(fun c -> ignore (add p c : bool));
      let changed = ref true and rounds = ref 0 in
      while !changed && !rounds < 1000 do
        changed := false;
        incr rounds;
        List.iter clauses ~f:(fun (prem, head) ->
            match head with
            | S.List (S.Atom q :: hargs) when Hashtbl.mem cand q ->
                let find = classes prem in
                let body_apps =
                  List.filter_map (apps prem) ~f:(fun (r, args) ->
                      if String.equal r q then None
                      else Some (r, positions find args))
                in
                List.iter (Hashtbl.find_multi cand q) ~f:(fun c ->
                    let ks = params_of c in
                    let hcls =
                      Set.to_list ks
                      |> List.map ~f:(fun k ->
                          match List.nth hargs k with
                          | Some (S.Atom v as a) when is_var a ->
                              Some (k, find v)
                          | _ -> None)
                    in
                    if List.for_all hcls ~f:Option.is_some then
                      let hcls = List.filter_opt hcls in
                      List.iter body_apps ~f:(fun (r, pos) ->
                          let m =
                            List.map hcls ~f:(fun (k, cl) ->
                                Option.map (Hashtbl.find pos cl) ~f:(fun j ->
                                    (param k, param j)))
                          in
                          if List.for_all m ~f:Option.is_some then
                            let m = List.filter_opt m in
                            let c' =
                              rename (List.Assoc.find m ~equal:String.equal) c
                            in
                            if add r c' then changed := true))
            | _ -> ())
      done;
      Hashtbl.to_alist cand
      |> List.sort ~compare:(fun (a, _) (b, _) -> String.compare a b)
      |> List.filter_map ~f:(fun (q, cs) ->
          match List.Assoc.find unknowns q ~equal:String.equal with
          | Some (Some deps, args) ->
              let cs = List.rev cs in
              Some
                {
                  pred = q;
                  params = List.mapi args ~f:(fun k s -> (param k, s));
                  body =
                    (match cs with
                    | [ c ] -> c
                    | cs -> S.List (S.Atom "and" :: cs));
                  deps =
                    List.filter_map deps ~f:(function
                      | S.Atom d -> Some d
                      | _ -> None);
                  others = [];
                }
          | _ -> None)
    in
    apps gprem
    |> List.fold ~init:[] ~f:(fun seen (q, a) ->
        if List.Assoc.mem seen q ~equal:String.equal then seen
        else (q, a) :: seen)
    |> List.rev
    |> List.filter_map ~f:(fun (p, gargs) ->
        match goal_candidate p gargs with
        | Some cs -> Some (carry p cs)
        | None -> None)
  with Refuse -> []

(** the input with each [w.pred] of [ws] defined as its [w.body] and every other
    unknown still declared: the input restricted to the solutions that give
    those unknowns these definitions, so a solution of it, with the definitions
    added, is one of the input (each body mentions only universals in its
    unknown's dependency set, as [carried_all] checks) *)
let define_preds_sexps (ws : witness list) sexps =
  List.fold ws ~init:sexps ~f:(fun sexps w -> define_pred_sexps w sexps)
