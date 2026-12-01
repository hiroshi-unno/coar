(* Relational verification of transition systems by constraint solving.

   The encodings are those of Unno, Terauchi and Koskinen, "Constraint-based
   Relational Verification", CAV 2021 (Definitions 4-7: k-safety,
   co-termination, and termination-insensitive and -sensitive generalized
   non-interference), generalised from their two programs to k copies, each
   quantified universally or existentially (the universal ones first) and
   each termination-insensitive or -sensitive.  The property of a
   specification is: for every tuple of runs of the universal copies from a
   state satisfying [pre] that all reach final states, there are runs of the
   existential copies such that the final states satisfy [post], where an
   existential copy's run must reach a final state when the copy is
   sensitive and may instead diverge when it is insensitive; and every
   sensitive universal copy terminates on every run whenever every
   insensitive universal copy has terminated.

   The input is a [.rel] specification (S-expressions; the formulas are
   SMT-LIB terms):
     (property ksafety|coterm|tigni|tsgni)      ; optional, fills the modes
     (copies (NAME "file.t2" forall|exists insensitive|sensitive) ...)
     (pre FORMULA)                               ; optional, default true
     (post FORMULA)                              ; optional, default true
   A copy's file is a transition system in T2's format, read relative to the
   specification's directory; variable [v] of copy [i] (1-based) is [v_i].
   Under a [property] the modes may be omitted and must agree when given:
   [ksafety] makes every copy forall/insensitive, [coterm] is
   forall/insensitive then forall/sensitive with no [post], [tigni]
   forall/insensitive then exists/insensitive, [tsgni] forall/insensitive
   then exists/sensitive.

   A copy's file may instead be a C program ([.c], [.i]) or LLVM IR ([.ll],
   [.bc]), which the caller's translator turns into T2 (clang and llvm2lts,
   which translate the program's [main] only).  Such a copy is one program
   per file, and its inputs and outputs are global variables: a global [x]
   is the variable [x] (llvm2lts's [g_x], renamed); a global declared only
   ([extern int x;]) is an input, whose value at the start [pre] reads; a
   global [main] writes is an output, whose final value [post] reads.

   A copy's state is a program counter [pc_i] and its variables.  A location
   is final when no transition leaves it; a final state self-loops, as the
   paper assumes.  The generated constraints, over the unknowns [Inv], one
   scheduler [Sch<TF..>] per non-empty set of copies (the [T]s are the
   copies that move), and the kinds the names give ([FN_*] functional in
   their last argument, [WF_*] well-founded):
   - k-safety (Definition 4): initiation, the post condition on final
     states, consecution of [Inv] under each scheduler, and the scheduler's
     fairness (clauses (4) and (5));
   - for each sensitive copy [s] and each other copy [i], a lag [d]
     (steps of [i] minus steps of [s] while neither is final) bounded by [b]
     chosen at the start by [FN_DB], and [WF_R<s>] on [s]'s steps once every
     insensitive universal copy is final (Definition 5);
   - when an existential copy exists, prophecy variables [pr_v_i] for the
     final value of each variable of a universal copy that [post] reads, and
     for each existential copy [j] and each nondeterministic value [r] of its
     program a functional [FN_R<j>_<r>] choosing [r] from the prophecies and
     [j]'s state (Definitions 6 and 7).  Its choice among several
     transitions is a head disjunction (the paper's Remark 3), and a choice
     that enables no transition makes the clause demand that the state is
     not reached; a sensitive existential copy's choice among transitions is
     made by a functional [FN_R<j>_sel] instead, since its
     well-foundedness clause must read the same choice.  With sensitive
     copies a universal copy counts as final only when its prophecy is
     correct (Definition 7's (m3')).
   - with two or more existential copies, a frozen copy [w_v_j] of each
     existential copy's start state, an argument of every unknown above but
     [FN_DB], so that one copy's choices may depend on another's inputs.

   The encoding assumes that no copy other than an insensitive universal one
   reaches a state that is not final and has no successor (a blocked state);
   a specification whose copy may is refused (see [nb_check]).

   With k = 2 and the four properties this is the paper's encoding up to the
   representation of the control (a counter here) and the head disjunction
   for branching; it is not syntactically the hand-written encodings, which
   specialise and prune.  Choices the generalisation needed (one lag per
   pair of copies with a sensitive member, prophecies only for the variables
   [post] reads) are stated where they are made below. *)
open Core
open Common.Ext
open Common.Combinator
open Ast
open Ast.LogicOld

let refuse fmt = Common.Refusal.refuse fmt

type quant = Forall | Exists
type tmode = Insensitive | Sensitive

let equal_quant q1 q2 =
  match (q1, q2) with Forall, Forall | Exists, Exists -> true | _ -> false

let equal_tmode t1 t2 =
  match (t1, t2) with
  | Insensitive, Insensitive | Sensitive, Sensitive -> true
  | _ -> false

type copy_spec = {
  cname : string;
  file : string;
      (** as written, resolved against the specification's directory *)
  quant : quant;
  tmode : tmode;
}

type spec = {
  copies : copy_spec list;
  pre : Sexp.t option;
  post : Sexp.t option;
}

(* ------------------------------------------------------------------ *)
(* Reading the specification                                            *)
(* ------------------------------------------------------------------ *)

let quant_of = function
  | "forall" -> Some Forall
  | "exists" -> Some Exists
  | _ -> None

let tmode_of = function
  | "insensitive" -> Some Insensitive
  | "sensitive" -> Some Sensitive
  | _ -> None

(* the modes a property alias gives to copy [i] of [k]; [None] for an
   unknown alias.  Refuses a copy count the alias does not admit. *)
let alias_modes alias k =
  let two modes =
    if k <> 2 then
      refuse "property %s relates exactly two copies, not %d" alias k
    else modes
  in
  match alias with
  | "ksafety" -> List.init k ~f:(fun _ -> (Forall, Insensitive))
  | "coterm" -> two [ (Forall, Insensitive); (Forall, Sensitive) ]
  | "tigni" -> two [ (Forall, Insensitive); (Exists, Insensitive) ]
  | "tsgni" -> two [ (Forall, Insensitive); (Exists, Sensitive) ]
  | _ ->
      refuse "unknown property %s (expected ksafety, coterm, tigni or tsgni)"
        alias

(* [spec_of_sexps ~dir sexps]: the specification the top-level forms state.
   Guarantees: at least one copy, every copy has both modes, the universal
   copies come first, and [coterm] has no [post].  Refuses anything else,
   naming the form. *)
let spec_of_sexps ~dir sexps =
  List.iter sexps ~f:(function
    | Sexp.List (Sexp.Atom ("property" | "copies" | "pre" | "post") :: _) -> ()
    | s ->
        refuse
          "cannot read the form %s: a specification has (property ...), \
           (copies ...), (pre ...) and (post ...)"
          (Sexp.to_string s));
  (* the arguments of the one form named [name], if it is given *)
  let form name =
    match
      List.filter_map sexps ~f:(function
        | Sexp.List (Sexp.Atom n :: args) when String.equal n name -> Some args
        | _ -> None)
    with
    | [] -> None
    | [ args ] -> Some args
    | _ -> refuse "the form (%s ...) is given twice" name
  in
  let one name =
    Option.map (form name) ~f:(function
      | [ x ] -> x
      | _ -> refuse "the form (%s ...) takes one argument" name)
  in
  let alias =
    Option.map (one "property") ~f:(function
      | Sexp.Atom a -> a
      | s -> refuse "cannot read the property %s" (Sexp.to_string s))
  in
  let pre = one "pre" and post = one "post" in
  let cs =
    match form "copies" with
    | None | Some [] -> refuse "the specification names no copies"
    | Some cs -> cs
  in
  let k = List.length cs in
  let modes = Option.map alias ~f:(fun a -> alias_modes a k) in
  let copies =
    List.mapi cs ~f:(fun i c ->
        let name, file, rest =
          match c with
          | Sexp.List (Sexp.Atom name :: Sexp.Atom file :: rest) ->
              (name, file, rest)
          | _ ->
              refuse "cannot read the copy %s: expected (NAME \"file\" ...)"
                (Sexp.to_string c)
        in
        let given_q, given_t =
          List.fold rest ~init:(None, None) ~f:(fun (q, t) -> function
            | Sexp.Atom a when Option.is_some (quant_of a) && Option.is_none q
              ->
                (quant_of a, t)
            | Sexp.Atom a when Option.is_some (tmode_of a) && Option.is_none t
              ->
                (q, tmode_of a)
            | s ->
                refuse
                  "copy %s: cannot read %s (expected forall, exists, \
                   insensitive or sensitive, each at most once)"
                  name (Sexp.to_string s))
        in
        let quant, tmode =
          match (modes, given_q, given_t) with
          | None, Some q, Some t -> (q, t)
          | None, _, _ ->
              refuse "copy %s states no %s and no (property ...) gives it" name
                (if Option.is_none given_q then "quantifier"
                 else "termination mode")
          | Some ms, _, _ ->
              let q, t = List.nth_exn ms i in
              (match given_q with
              | Some q' when not (equal_quant q q') ->
                  refuse "copy %s: its quantifier contradicts the property" name
              | _ -> ());
              (match given_t with
              | Some t' when not (equal_tmode t t') ->
                  refuse
                    "copy %s: its termination mode contradicts the property"
                    name
              | _ -> ());
              (q, t)
        in
        let file =
          if Filename.is_relative file then Filename.concat dir file else file
        in
        { cname = name; file; quant; tmode })
  in
  (* the universal copies first: an existential copy's choice may then
     depend on every universal copy's final state through the prophecies;
     an alternating prefix would restrict that dependency, which prophecies
     do not express *)
  ignore
    (List.fold copies ~init:false ~f:(fun seen_exists c ->
         match c.quant with
         | Forall when seen_exists ->
             refuse
               "copy %s is universal after an existential copy: only a prefix \
                forall...exists... is supported"
               c.cname
         | Forall -> seen_exists
         | Exists -> true));
  (match (alias, post) with
  | Some "coterm", Some _ -> refuse "property coterm states no (post ...)"
  | _ -> ());
  { copies; pre; post }

let spec_of_file filename =
  let sexps =
    try Sexp.scan_sexps (Lexing.from_string (In_channel.read_all filename))
    with exn_ when not (Common.Timer.is_async exn_) ->
      refuse "cannot read %s: %s" filename (Exn.to_string exn_)
  in
  spec_of_sexps ~dir:(Filename.dirname filename) sexps

(* ------------------------------------------------------------------ *)
(* One copy of a transition system                                      *)
(* ------------------------------------------------------------------ *)

(* A path is one way through one transition: from location [src] to [dst],
   enabled when [cond] holds, with each assigned variable's new value in
   [post] (a variable [post] does not map keeps its value).  [cond] and
   [post] are over the copy's current variables and its nondeterministic
   values [nds]. *)
type path = {
  src : string;
  dst : string;
  cond : Formula.t;
  post : (Ident.tvar, Term.t) Map.Poly.t;
  nds : Ident.tvar list;
}

(* A copy, after its transition system is simplified (below).

   [loc_index] numbers the locations the program counter [pc_i] ranges
   over; [pc] is [None] when only one location is reachable, which is then
   [only_loc].  When [fold_start], no transition enters the start location
   and every copy's first step is taken in the initial clause: [start_paths]
   are the start's paths and [paths] the others.  [finals] are the forms of
   the final states: a reachable location with no outgoing transition, where
   the final values are the variables', and the exits, each a transition
   into such a location that reads no nondeterministic value and excludes
   every other transition from its source, folded into the final states: at
   the source, where the exit's condition holds, the copy is final and its
   final values are the exit's assignments applied (the paper's final
   states self-loop, and such a state has one move, after which it would
   self-loop with those values).  [vars] are the program variables
   renamed to [v_i], [nondets] the nondeterministic values renamed to
   [nd<n>_i], in the order their FN_R unknowns are numbered. *)
type final_form = {
  f_loc : string;
  f_cond : Formula.t;  (** over the current variables *)
  f_post : (Ident.tvar, Term.t) Map.Poly.t;  (** the final values' assignments *)
}

type prog = {
  idx : int;  (** 1-based *)
  quant : quant;
  tmode : tmode;
  pc : Ident.tvar option;
  loc_index : (string, int) Map.Poly.t;
  only_loc : string;
  start : string;
  fold_start : bool;
  start_paths : path list;
  paths : path list;
  finals : final_form list;
  vars : sort_env_list;
  all_vars : sort_env_list;
      (** every program variable, renamed, before [project] removes any: the
          variables [pre] and [post] may name.  A variable of [all_vars] that
          [post] names and [vars] lacks is assigned by every final form *)
  init_vars : sort_env_list;
      (** the variables of [vars] that the start state's future reads (every
          one of [vars] until [project] computes it): two start states that
          agree on them have the same runs, up to the other variables, and the
          same final values of what [post] reads *)
  nondets : sort_env_list;
}

let max_paths_per_transition = 4096

(* [exec c states]: the symbolic executions of command [c] from each of
   [states], a state being the path condition (conjuncts, newest first) and
   the current value of every assigned variable.  [Choice] doubles the
   states.  Assumes [c] has no binder over its variables. *)
let rec exec c states =
  match c with
  | LTS.Problem.Skip -> states
  | Assume phi ->
      List.map states ~f:(fun (conds, sub) ->
          (Formula.subst sub phi :: conds, sub))
  | Subst ((x, _), t) ->
      List.map states ~f:(fun (conds, sub) ->
          (conds, Map.Poly.set sub ~key:x ~data:(Term.subst sub t)))
  | Seq (c1, c2) -> exec c2 (exec c1 states)
  | Choice (c1, c2) ->
      let states = exec c1 states @ exec c2 states in
      if List.length states > max_paths_per_transition then
        refuse "a transition has more than %d paths through its choices"
          max_paths_per_transition
      else states

let rec rename_command ren = function
  | LTS.Problem.Skip -> LTS.Problem.Skip
  | Assume phi -> Assume (Formula.subst ren phi)
  | Subst ((x, s), t) ->
      let x =
        match Map.Poly.find ren x with Some t -> Term.tvar_of t | None -> x
      in
      Subst ((x, s), Term.subst ren t)
  | Seq (c1, c2) -> Seq (rename_command ren c1, rename_command ren c2)
  | Choice (c1, c2) -> Choice (rename_command ren c1, rename_command ren c2)

let is_nondet x =
  String.is_prefix (Ident.name_of_tvar x) ~prefix:LTS.Problem.nondet_prefix

let suffixed i name = Ident.Tvar (sprintf "%s_%d" name i)

let check_unsat phi =
  match Z3Smt.Z3interface.check_sat ~id:None (get_fenv ()) [ phi ] with
  | `Unsat -> true
  | _ -> false

(* the locations reachable from [roots] along [paths] *)
let reachable roots paths =
  let rec go seen = function
    | [] -> seen
    | l :: rest ->
        if Set.mem seen l then go seen rest
        else
          go (Set.add seen l)
            (List.filter_map paths ~f:(fun q ->
                 if String.equal q.src l then Some q.dst else None)
            @ rest)
  in
  go Set.Poly.empty roots

(* [program_order ~start paths locs]: [start] and the locations [locs] in the
   order a breadth-first search from [start] along [paths] first meets them
   (the paths in their order; a location it does not meet after, by name).
   The program counter numbers the locations in this order: which distinct
   integers stand for the locations is a renaming of the counter's values,
   so every answer is unchanged, but the solver's search is not (an
   invariant over two copies relates their counters by comparisons and
   equalities, and a numbering in program order lets a loop that comes later
   have a larger value).  Numbering by name made the second loop of a
   translated C program [0] and the start [2] (llvm2lts names blocks [b4],
   [b15], [start]), and that problem timed out where the same problem with
   the second loop numbered after the first answered. *)
let program_order ~start (paths : path list) locs =
  let rec bfs seen order = function
    | [] -> List.rev order
    | l :: rest ->
        let next =
          List.filter_map paths ~f:(fun q ->
              if
                String.equal q.src l
                && not (List.mem seen q.dst ~equal:String.equal)
              then Some q.dst
              else None)
          |> List.stable_dedup ~compare:String.compare
        in
        bfs (seen @ next) (List.rev_append next order) (rest @ next)
  in
  let met = bfs [ start ] [ start ] [ start ] in
  let met =
    List.filter met ~f:(fun l ->
        String.equal l start || List.mem locs l ~equal:String.equal)
  in
  met
  @ List.filter (List.dedup_and_sort ~compare:String.compare locs) ~f:(fun l ->
      not (List.mem met l ~equal:String.equal))

(* The prefix llvm2lts gives a C global's name. *)
let global_prefix = "g_"

(* [of_translated ~cname ~file lts]: [lts], llvm2lts's translation of the C
   program or IR [file], read with the conventions of a copy written in C.

   (1) Every global [g_x] is renamed [x], so that [pre] and [post] name a
   global as the C program does.  Refused when [x] is already a variable of
   [lts] (a register [v2] beside a global [v2]).
   (2) A global declared only gets an arbitrary initial value: llvm2lts
   assigns [g_x := nondet()] on a transition out of the start.  When no
   transition enters the start, every such assignment that comes before any
   other mention of [x] on its transition is removed, so that the value of
   [x] at the start is the one the rest of the run reads; [pre], which reads
   the start, then constrains the input.  The runs are those of [lts] with
   the start's value of [x], which nothing read, replaced by the assigned
   one: the same runs, and the same final states, from each start.  Only the
   leading sequence of a transition is scanned, and a choice ends the scan
   (its variables count as mentioned). *)
let of_translated ~cname ~file
    ((start, types, error, cut, trans, buchi) : LTS.Problem.lts) =
  let tvs =
    Set.union
      (Set.Poly.of_list (List.map types ~f:fst))
      (LTS.Problem.tvs_of (start, types, error, cut, trans, buchi))
  in
  let sort_of =
    Map.Poly.of_alist_reduce ~f:(fun s _ -> s)
    @@ types
    @ Set.to_list
        (LTS.Problem.term_sort_env_of (start, types, error, cut, trans, buchi))
  in
  let names = Set.Poly.map tvs ~f:Ident.name_of_tvar in
  let renamed =
    List.filter_map (Set.to_list tvs) ~f:(fun x ->
        let n = Ident.name_of_tvar x in
        match String.chop_prefix n ~prefix:global_prefix with
        | None -> None
        | Some "" ->
            refuse "copy %s: %s has a global with an empty name" cname file
        | Some m ->
            if Set.mem names m then
              refuse
                "copy %s: the global %s of %s has the name of another variable \
                 of its translation"
                cname m file
            else Some (x, Ident.Tvar m))
  in
  let ren =
    Map.Poly.of_alist_exn
    @@ List.map renamed ~f:(fun (x, y) ->
        let s = Option.value (Map.Poly.find sort_of x) ~default:T_int.SInt in
        (x, Term.mk_var y s))
  in
  let new_name = Map.Poly.of_alist_exn renamed in
  let enters_start =
    match start with
    | None -> true
    | Some s -> List.exists trans ~f:(fun (_, _, t) -> String.equal t s)
  in
  let is_global_havoc seen = function
    | LTS.Problem.Subst ((x, _), Term.Var (v, _, _)) ->
        String.is_prefix (Ident.name_of_tvar x) ~prefix:global_prefix
        && (not (Set.mem seen x))
        && is_nondet v
    | _ -> false
  in
  (* the leading sequence of [c] as a list, a choice kept whole *)
  let rec spine = function
    | LTS.Problem.Seq (c1, c2) -> spine c1 @ spine c2
    | c -> [ c ]
  in
  let drop_havocs c =
    let _, kept =
      List.fold (spine c) ~init:(Set.Poly.empty, []) ~f:(fun (seen, kept) c ->
          if is_global_havoc seen c then (seen, kept)
          else (Set.union seen (LTS.Problem.tvs_of_command c), c :: kept))
    in
    (* [kept] is newest first *)
    match kept with
    | [] -> LTS.Problem.Skip
    | c :: cs -> List.fold cs ~init:c ~f:(fun acc c -> LTS.Problem.Seq (c, acc))
  in
  let trans =
    List.map trans ~f:(fun (f, c, t) ->
        let c =
          match start with
          | Some s when String.equal f s && not enters_start -> drop_havocs c
          | _ -> c
        in
        (f, rename_command ren c, t))
  in
  let types =
    List.map types ~f:(fun (x, s) ->
        (Option.value (Map.Poly.find new_name x) ~default:x, s))
  in
  (start, types, error, cut, trans, buchi)

(* [split_exits ~sink paths]: the exits among [paths], as final forms, and
   the other paths.  An exit is a path into a location where the copy is
   final whenever it is there ([sink], a location with no outgoing
   transition), that reads no nondeterministic value and excludes every
   other path of [paths] from its source; its final form is: at the source,
   where the exit's condition holds, final with the exit's assignments as
   the final values.  The copy then stops at the source instead of taking
   the exit: the same final states are reached, with the same final values,
   from the same runs, one step earlier, and no other move was possible
   there. *)
let split_exits ~sink paths =
  let exits, rest =
    List.partition_tf paths ~f:(fun q ->
        sink q.dst
        && List.is_empty q.nds
        && List.for_all paths ~f:(fun q' ->
            phys_equal q q'
            || (not (String.equal q'.src q.src))
            || check_unsat (Formula.mk_and q.cond q'.cond)))
  in
  ( List.map exits ~f:(fun q ->
        { f_loc = q.src; f_cond = q.cond; f_post = q.post }),
    rest )

(* [free_comparison nd phi]: [phi] is a comparison ([=], [<>], [<=], [>=],
   [<], [>], or the negation of one) of the integer variable [nd] with a term
   that does not read [nd], so that some value of [nd] satisfies [phi]
   whatever the other variables are. *)
let free_comparison nd phi =
  let is_nd = function
    | Term.Var (x, s, _) -> Ident.tvar_equal x nd && Term.is_int_sort s
    | _ -> false
  in
  let atom_ok = function
    | Atom.App
        ( Predicate.Psym
            ( T_bool.Eq | T_bool.Neq | T_int.Leq | T_int.Geq | T_int.Lt
            | T_int.Gt ),
          [ t1; t2 ],
          _ ) ->
        (is_nd t1 && not (Set.mem (Term.tvs_of t2) nd))
        || (is_nd t2 && not (Set.mem (Term.tvs_of t1) nd))
    | _ -> false
  in
  match phi with
  | Formula.Atom (a, _) | Formula.UnaryOp (Not, Formula.Atom (a, _), _) ->
      atom_ok a
  | _ -> false

(* [drop_free_nondets ~shared q]: path [q] with fewer conjuncts in its
   condition, and the number dropped.  A conjunct is dropped when it is
   ground and simplifies to true, or when it is a [free_comparison] of a
   nondeterministic value [nd] that no other conjunct reads, that no
   assignment of [q] reads and that is not in [shared] (llvm2lts reads
   [while (__VERIFIER_nondet_int())] as a value [nd] and a guard [nd <> 0] on
   the loop's path, [nd = 0] on the exit's).
   Guarantee: the path relates the same pairs of states.  A step along [q]
   chooses its nondeterministic values afresh, and its target state does
   not depend on [nd]; so it is enabled at a state exactly when some value
   of [nd] satisfies the condition, and with [nd] in one conjunct alone that
   is the condition without that conjunct, which holds for some value of
   [nd] whatever the rest.  Several conjuncts dropped at once each have
   their own [nd], read by no other conjunct, so the values are chosen one
   after another.  [shared] changes nothing in that argument; it keeps a
   guard that, under one name with a sibling path's assignment
   ([unify_nondets]), tells an existential copy's choice of the value which
   path it enables.  Assumes the condition has no binder. *)
let drop_free_nondets ~shared (q : path) =
  let conjs = Formula.conjuncts_list_of q.cond in
  let post_fvs =
    Set.Poly.union_list (List.map (Map.Poly.data q.post) ~f:Term.tvs_of)
  in
  let tvs = List.map conjs ~f:(fun phi -> (phi, Formula.tvs_of phi)) in
  let droppable (phi, fvs) =
    (Set.is_empty fvs
    && Formula.is_true
         (try Evaluator.simplify phi
          with exn_ when not (Common.Timer.is_async exn_) -> phi))
    || List.exists q.nds ~f:(fun nd ->
        Set.mem fvs nd
        && (not (Set.mem post_fvs nd))
        && (not (Set.mem shared nd))
        && free_comparison nd phi
        && List.count tvs ~f:(fun (_, fvs') -> Set.mem fvs' nd) = 1)
  in
  let kept = List.filter tvs ~f:(Fn.non droppable) in
  let n = List.length tvs - List.length kept in
  if n = 0 then (q, 0)
  else
    let cond = Formula.and_of (List.map kept ~f:fst) in
    let fvs = Set.union (Formula.tvs_of cond) post_fvs in
    ({ q with cond; nds = List.filter q.nds ~f:(Set.mem fvs) }, n)

(* [drop_free_nondets_all qs]: [drop_free_nondets] on each path of [qs],
   [shared] being the nondeterministic values the assignments of the paths
   of [qs] from the same source read; and the total number dropped *)
let drop_free_nondets_all qs =
  let shared_of (q : path) =
    Set.Poly.union_list
    @@ List.concat_map qs ~f:(fun (q' : path) ->
        if String.equal q'.src q.src then
          List.map (Map.Poly.data q'.post) ~f:Term.tvs_of
        else [])
  in
  let qs, ns =
    List.unzip
      (List.map qs ~f:(fun q -> drop_free_nondets ~shared:(shared_of q) q))
  in
  (qs, List.sum (module Int) ns ~f:Fn.id)

(* [unify_nondets ~order qs]: each path of [qs] with its nondeterministic
   values renamed: the [i]-th value of a path (in [order]) becomes the [i]-th
   of all the values the paths of [qs] from the same source read.  llvm2lts
   gives one C call [x = __VERIFIER_nondet_int()] a value per branch that
   reads it, so an existential copy would choose one value per branch;
   under one name it chooses one value, which decides the branch, as for a
   T2 copy.  Guarantee: each path relates the same pairs of states, since a
   path's nondeterministic values are bound by its own step and the
   renaming is injective on each path (alpha conversion).  A path whose
   values or whose siblings' values are not all integers is left alone. *)
let unify_nondets ~(order : sort_env_list) qs =
  let pos x =
    Option.value ~default:Int.max_value
      (List.findi order ~f:(fun _ (y, _) -> Ident.tvar_equal x y)
      |> Option.map ~f:fst)
  in
  let is_int x =
    List.exists order ~f:(fun (y, s) ->
        Ident.tvar_equal x y && Term.is_int_sort s)
  in
  let sorted l =
    List.sort l ~compare:(fun x y -> Int.compare (pos x) (pos y))
  in
  List.map qs ~f:(fun (q : path) ->
      let canon =
        sorted
        @@ List.dedup_and_sort ~compare:Ident.tvar_compare
        @@ List.concat_map qs ~f:(fun (q' : path) ->
            if String.equal q'.src q.src then q'.nds else [])
      in
      let own = sorted q.nds in
      if
        List.is_empty own
        || (not (List.for_all canon ~f:is_int))
        || List.length own > List.length canon
      then q
      else
        let pairs = List.zip_exn own (List.take canon (List.length own)) in
        if List.for_all pairs ~f:(fun (x, y) -> Ident.tvar_equal x y) then q
        else
          let ren =
            Map.Poly.of_alist_exn
            @@ List.map pairs ~f:(fun (x, y) -> (x, Term.mk_var y T_int.SInt))
          in
          {
            q with
            cond = Formula.subst ren q.cond;
            post = Map.Poly.map q.post ~f:(Term.subst ren);
            nds = List.map pairs ~f:snd;
          })

(* the file extensions of a copy written in C or LLVM IR, which the caller's
   translator reads *)
let translated_extensions = [ "c"; "i"; "ll"; "bc" ]

(* [load_prog ?translate ?blocks ~idx copy]: copy [idx] of [copy]'s transition system.

   The transition system is first simplified as every LTS mode of this tool
   simplifies it ([LTS.Problem.simplify_by_mode], keeping the start and the
   final locations):
   parallel transitions become one choice and pass-through locations are
   contracted.  That preserves which final states a run reaches, with
   which values, and which runs are infinite; it changes only how many
   steps a run takes, which no property here observes.  Then the start's
   transitions are taken into the initial clause when no transition enters
   the start, exits are folded into the final states, and the program
   counter is dropped when one location is left.

   A copy written in C or LLVM IR is first translated by [translate] and
   read as [of_translated] says.

   Refuses a file that does not read or translate, has no START location,
   or names a variable that could meet a generated name. *)
let is_translated file =
  match snd (Filename.split_extension file) with
  | Some ext -> List.mem translated_extensions ext ~equal:String.equal
  | None -> false

let load_prog ?translate ?(blocks = LTS.Problem.Sequential) ~idx
    (c : copy_spec) =
  let ((start, _, _, _, trans, _) as lts) =
    if is_translated c.file then
      let text =
        match translate with
        | None ->
            refuse "copy %s: %s is C or LLVM IR, and no translator is given"
              c.cname c.file
        | Some f -> (
            match f c.file with
            | Ok text -> text
            | Error e ->
                refuse "copy %s: cannot translate %s: %s" c.cname c.file
                  (Error.to_string_hum e))
      in
      match
        LTS.Parser.from_string ~fold_wraps:false
          ~integers:Ast.IntegerReading.Mathematical text
      with
      | Ok lts -> of_translated ~cname:c.cname ~file:c.file lts
      | Error e ->
          refuse "copy %s: cannot read the translation of %s: %s" c.cname
            c.file (Error.to_string_hum e)
    else
      match
        LTS.Parser.from_file ~blocks ~fold_wraps:false
          ~integers:Ast.IntegerReading.Mathematical c.file
      with
      | Ok lts -> lts
      | Error e ->
          refuse "copy %s: cannot read %s: %s" c.cname c.file
            (Error.to_string_hum e)
  in
  let start =
    match start with
    | Some s -> s
    | None -> refuse "copy %s: %s has no START location" c.cname c.file
  in
  let senv =
    List.dedup_and_sort ~compare:(fun (x, _) (y, _) -> Ident.tvar_compare x y)
    @@ Set.to_list
    @@ LTS.Problem.term_sort_env_of lts
  in
  (* the generated variables are pc_i, sel_i, nd<n>_i, pr_*, w_*, d, b, d_*,
     b_*, and a program variable v becomes v_i: refuse the names that could
     meet one of them *)
  List.iter senv ~f:(fun (x, _) ->
      let n = Ident.name_of_tvar x in
      if
        (not (is_nondet x))
        && (List.mem [ "pc"; "sel" ] n ~equal:String.equal
           || List.exists [ "pr_"; "w_"; "d_"; "b_" ] ~f:(fun prefix ->
               String.is_prefix n ~prefix)
           || String.length n > 2
              && String.is_prefix n ~prefix:"nd"
              && String.for_all (String.drop_prefix n 2) ~f:Char.is_digit)
      then
        refuse
          "copy %s: the program variable %s clashes with a generated name (pc, \
           sel, nd<n>, pr_*, w_*, d_*, b_* are reserved)"
          c.cname n);
  let nondets0, vars0 = List.partition_tf senv ~f:(fst >> is_nondet) in
  let ren_vars =
    List.map vars0 ~f:(fun (x, s) ->
        ((x, s), (suffixed idx (Ident.name_of_tvar x), s)))
  in
  let ren_nds =
    List.mapi nondets0 ~f:(fun n (x, s) ->
        ((x, s), (suffixed idx (sprintf "nd%d" (n + 1)), s)))
  in
  let ren =
    Map.Poly.of_alist_exn
    @@ List.map (ren_vars @ ren_nds) ~f:(fun ((x, _), (y, s)) ->
        (x, Term.mk_var y s))
  in
  let trans =
    if List.is_empty trans then trans
    else
      (* the final locations are kept as well as the start: the contractions
         preserve the infinite runs, and a location with no successor, which
         ends no infinite run, would otherwise be contracted away with the
         transitions into it, and with it every final state *)
      let sinks =
        Set.Poly.of_list
          (List.filter_map trans ~f:(fun (_, _, t) ->
               if List.exists trans ~f:(fun (f, _, _) -> String.equal f t) then
                 None
               else Some t))
      in
      LTS.Problem.of_graph
      @@ LTS.Problem.simplify_by_mode
           ~print:(fun _ -> ())
           (fun v -> String.equal v start || Set.mem sinks v)
      @@ LTS.Problem.graph_of trans
  in
  let all_paths =
    List.concat_map trans ~f:(fun (f, cmd, t) ->
        let cmd = rename_command ren cmd in
        List.map
          (exec cmd [ ([], Map.Poly.empty) ])
          ~f:(fun (conds, sub) ->
            let cond = Formula.and_of (List.rev conds) in
            let fvs =
              Set.union (Formula.tvs_of cond)
                (Set.Poly.union_list
                @@ List.map (Map.Poly.data sub) ~f:Term.tvs_of)
            in
            {
              src = f;
              dst = t;
              cond;
              post = sub;
              nds =
                List.filter_map ren_nds ~f:(fun (_, (y, _)) ->
                    if Set.mem fvs y then Some y else None);
            }))
  in
  let has_out l = List.exists all_paths ~f:(fun q -> String.equal q.src l) in
  let fold_start =
    has_out start
    && not (List.exists all_paths ~f:(fun q -> String.equal q.dst start))
  in
  let start_paths, paths =
    if fold_start then
      List.partition_tf all_paths ~f:(fun q -> String.equal q.src start)
    else ([], all_paths)
  in
  let exits, paths = split_exits ~sink:(Fn.non has_out) paths in
  let roots =
    if fold_start then List.map start_paths ~f:(fun q -> q.dst) else [ start ]
  in
  let reach = reachable roots paths in
  let paths = List.filter paths ~f:(fun q -> Set.mem reach q.src) in
  let exits = List.filter exits ~f:(fun f -> Set.mem reach f.f_loc) in
  let locs = List.sort ~compare:String.compare (Set.to_list reach) in
  let final_locs = List.filter locs ~f:(Fn.non has_out) in
  {
    idx;
    quant = c.quant;
    tmode = c.tmode;
    pc =
      (if List.length locs > 1 then Some (Ident.Tvar (sprintf "pc_%d" idx))
       else None);
    loc_index =
      Map.Poly.of_alist_exn
      @@ List.mapi
           (program_order ~start all_paths locs)
           ~f:(fun i l -> (l, i));
    only_loc = (match locs with [ l ] -> l | _ -> start);
    start;
    fold_start;
    start_paths;
    paths;
    finals =
      List.map final_locs ~f:(fun l ->
          { f_loc = l; f_cond = Formula.mk_true (); f_post = Map.Poly.empty })
      @ exits;
    vars = List.map ren_vars ~f:snd;
    all_vars = List.map ren_vars ~f:snd;
    init_vars = List.map ren_vars ~f:snd;
    nondets = List.map ren_nds ~f:snd;
  }

(* [simplify_by_pre ~pre ~vars start_paths paths finals]: a copy's paths
   and final forms with the facts [pre] fixes about its frozen variables
   applied to their conditions.  A variable of [p]
   is frozen when no path, start path or final form assigns it, so in every
   state of every run it holds the value it had at the start, which [pre]
   constrains.  Let [K] be the projection of [pre] onto the copy's frozen
   variables (the other copies' variables and its own other variables
   existentially quantified): every reachable state of the copy satisfies
   [K].  For a conjunct [c] of a path's or a final form's condition that
   reads only frozen variables (so no nondeterministic value), [pre /\ c]
   unsatisfiable says [K /\ c] is, so the path is never enabled, or the
   final form never holds, in a reachable state, and it is dropped; [pre =>
   c] valid says [K => c], so [c] holds in every reachable state and is
   dropped from the condition.  Returns the paths, the final forms and the
   two counts.
   Guarantee: every path relates the same reachable states as before, and
   the copy is final in the same reachable states with the same final values;
   the runs from the states [pre] admits are the same, so the relational
   property is the same, every choice function of an existential copy and
   every ranking of a sensitive copy carries over in both directions, and no
   answer can become wrong.  What changes is that the clauses no longer
   mention branches no run from [pre] takes, which a hand encoding leaves
   out by specialising the program to [pre] (a copy whose secret input [pre]
   fixes to false has no branch for it), and which otherwise give every
   unknown cases to cover that only the invariant excludes.
   Assumes [pre] is over the copies' renamed variables ([v_i]). *)
let simplify_by_pre ~pre ~(vars : sort_env_list) start_paths paths finals =
  let assigned x =
    List.exists (start_paths @ paths) ~f:(fun (q : path) -> Map.Poly.mem q.post x)
    || List.exists finals ~f:(fun f -> Map.Poly.mem f.f_post x)
  in
  let frozen =
    Set.Poly.of_list
    @@ List.filter_map vars ~f:(fun (x, _) ->
        if assigned x then None else Some x)
  in
  let pre_vars = Formula.tvs_of pre in
  if Formula.is_true pre || Set.is_empty (Set.inter frozen pre_vars) then
    (start_paths, paths, finals, 0, 0)
  else
    let memo = Hashtbl.create (module String) in
    (* [`Valid], [`Unsat] or [`Open] for a conjunct over frozen variables *)
    let decide c =
      let fvs = Formula.tvs_of c in
      if Set.is_empty fvs || not (Set.is_subset fvs ~of_:frozen) then `Open
      else
        let key = Formula.str_of c in
        match Hashtbl.find memo key with
        | Some r -> r
        | None ->
            let r =
              try
                if check_unsat (Formula.mk_and pre c) then `Unsat
                else if check_unsat (Formula.mk_and pre (Formula.mk_neg c))
                then `Valid
                else `Open
              with exn_ when not (Common.Timer.is_async exn_) -> `Open
            in
            Hashtbl.set memo ~key ~data:r;
            r
    in
    let n_dropped = ref 0 and n_true = ref 0 in
    (* [Some cond'] with the decided conjuncts removed, [None] when one is
       unsatisfiable under [pre] *)
    let simplify cond =
      let cs = Formula.conjuncts_list_of cond in
      if List.exists cs ~f:(fun c -> Stdlib.( = ) (decide c) `Unsat) then (
        incr n_dropped;
        None)
      else
        let kept =
          List.filter cs ~f:(fun c ->
              match decide c with
              | `Valid ->
                  incr n_true;
                  false
              | _ -> true)
        in
        Some (Formula.and_of kept)
    in
    let on_path (q : path) =
      Option.map (simplify q.cond) ~f:(fun cond -> { q with cond })
    in
    let start_paths = List.filter_map start_paths ~f:on_path in
    let paths = List.filter_map paths ~f:on_path in
    let finals =
      List.filter_map finals ~f:(fun f ->
          Option.map (simplify f.f_cond) ~f:(fun f_cond -> { f with f_cond }))
    in
    (start_paths, paths, finals, !n_dropped, !n_true)

(* [compose_start ~block_nonterminating ~start start_paths paths finals]: the
   start's paths, the other paths and the number of locations composed into
   the start, for a copy whose start is taken in the initial clause.

   A location [l] (not the start) is composed when every path into it is a
   start path, the paths from it read no nondeterministic value and are
   pairwise exclusive, and no state at [l] is stuck (some final form at [l]
   or some path from [l] is enabled in every state), or, when
   [block_nonterminating], whatever its stuck states.  Each start path [s]
   into [l] is replaced by [s] followed by each path [q] from [l] (the
   condition [cond_s /\ cond_q[post_s]], the assignments of [q] read after
   those of [s], the nondeterministic values of [s]) and, when [l] has final
   forms, by [s] restricted to the states where one of them holds
   ([cond_s /\ \/ f_cond[post_s]], into [l]); the paths from [l] are
   dropped.  Repeated while a location not composed yet qualifies, at most
   [max_composed_start_paths] start paths in all.

   Why the copy is the same.  At [l] the final forms and the paths are
   pairwise exclusive (a final form is a sink's, where no path leaves, or an
   exit's, which excludes every other path from its source), so a state at
   [l] that a start path reaches has exactly one continuation: final there,
   the one path enabled, or none (stuck).  The runs of the composed copy are
   the runs of the copy with the state at [l] skipped: the same start
   states, the same final states with the same final values, and the same
   divergent runs, each one step shorter; a stuck run is dropped only with
   [block_nonterminating], where a run that reaches no final state is never
   looked at.  The choices are the same: [l] offers none (exclusive paths,
   no nondeterministic value), and the start's nondeterministic values are
   still chosen from the start state.  The step counts differ, which only
   the lags and the rankings read: a ranking of the composed copy extends to
   the copy by putting every step from [l] in it (no step enters [l] but a
   start step, which no ranking contains, so a chain can take a step from
   [l] only first and stays finite), and conversely a ranking restricts.
   This is the composition the C translator makes of a C block, where the
   T2 form writes the same program as two transitions (a nondeterministic
   assignment, then its comparison), so that the two forms of a program
   give the same problem. *)
let max_composed_start_paths = 16

let compose_start ~block_nonterminating ~start start_paths paths finals =
  let n_start = List.length start_paths in
  let qualifies start_paths paths l =
    (not (String.equal l start))
    && List.exists start_paths ~f:(fun (s : path) -> String.equal s.dst l)
    && (not (List.exists paths ~f:(fun (q : path) -> String.equal q.dst l)))
    &&
    let out = List.filter paths ~f:(fun (q : path) -> String.equal q.src l) in
    let fs = List.filter finals ~f:(fun f -> String.equal f.f_loc l) in
    List.for_all out ~f:(fun q -> List.is_empty q.nds)
    && List.for_alli out ~f:(fun n q ->
           List.for_alli out ~f:(fun m q' ->
               m <= n || check_unsat (Formula.mk_and q.cond q'.cond)))
    &&
    let never_stuck =
      check_unsat
        (Formula.and_of
           (List.map out ~f:(fun q -> Formula.mk_neg q.cond)
           @ List.map fs ~f:(fun f -> Formula.mk_neg f.f_cond)))
    in
    (* only a change counts: a location with no path from it and no stuck
       state is composed already *)
    ((not (List.is_empty out)) && (never_stuck || block_nonterminating))
    || (List.is_empty out && (not never_stuck) && block_nonterminating)
  in
  let compose_one start_paths paths l =
    let out = List.filter paths ~f:(fun (q : path) -> String.equal q.src l) in
    let fs = List.filter finals ~f:(fun f -> String.equal f.f_loc l) in
    let after (s : path) phi = Formula.subst s.post phi in
    let seq (s : path) (q : path) =
      {
        src = s.src;
        dst = q.dst;
        cond = Formula.mk_and s.cond (after s q.cond);
        post =
          Map.Poly.fold q.post ~init:s.post ~f:(fun ~key ~data acc ->
              Map.Poly.set acc ~key ~data:(Term.subst s.post data));
        nds = s.nds;
      }
    in
    let stop (s : path) =
      {
        s with
        cond =
          Formula.mk_and s.cond
            (Formula.or_of (List.map fs ~f:(fun f -> after s f.f_cond)));
      }
    in
    let start_paths =
      List.concat_map start_paths ~f:(fun (s : path) ->
          if not (String.equal s.dst l) then [ s ]
          else
            List.map out ~f:(seq s)
            @ if List.is_empty fs then [] else [ stop s ])
      |> List.filter ~f:(fun (s : path) -> not (check_unsat s.cond))
    in
    ( start_paths,
      List.filter paths ~f:(fun (q : path) -> not (String.equal q.src l)) )
  in
  (* each location at most once: a composed location keeps no path from it,
     and restricting the start's paths into it again would change nothing *)
  let rec go n composed start_paths paths =
    let cands =
      List.dedup_and_sort ~compare:String.compare
        (List.map start_paths ~f:(fun (s : path) -> s.dst))
      |> List.filter ~f:(fun l -> not (List.mem composed l ~equal:String.equal))
    in
    match List.find cands ~f:(qualifies start_paths paths) with
    | None -> (start_paths, paths, n)
    | Some l ->
        let start_paths', paths' = compose_one start_paths paths l in
        if List.length start_paths' > max_composed_start_paths then
          (start_paths, paths, n)
        else go (n + 1) (l :: composed) start_paths' paths'
  in
  if n_start = 0 then (start_paths, paths, 0) else go 0 [] start_paths paths

(* [project ~print ~init_reads ~block_nonterminating ~observed ~pre_reads p]:
   copy [p] with its state cut down to what the property can observe.  Made
   first for the copies translated from C or LLVM IR, whose translation keeps
   every register: registers written on one block and never read after it,
   copies of the inputs taken on the first step, a register beside the
   global it is copied into (a local variable and the global result),
   nondeterministic values read only as a branch's guard, and conditions
   that are constantly false, all of which would otherwise be arguments of
   every generated unknown or functional unknowns of their own.
   [observed] are the copy's variables [post] reads, [pre_reads] those
   [pre] reads.  [init_reads] says whether the variables the start's paths
   read must stay in the state: they must when an unknown reads the state
   before the first step (the bounds [FN_DB] chosen from the initial
   variables, and an existential copy's [FN_R] choosing its first step), and
   need not otherwise, since the initial clause reads them as its own
   variables, as [pre] does.  [block_nonterminating] holds for a universal
   insensitive copy, where a run that reaches no final state is never looked
   at, whether it diverges or stops.

   The steps, in this order:
   (0) [unify_nondets], then [drop_free_nondets] on every path: the
       nondeterministic values of the paths from one source are renamed to
       one list, and a conjunct of a path's condition that compares a
       nondeterministic value that nothing else on the path and no
       assignment of a path from the same source reads ([nd <> 0] guarding
       a [while (__VERIFIER_nondet_int())] loop), or that is ground and
       true, is dropped.  Then a path that has become
       an exit into a location where the copy is always final is folded into
       the final forms, as [load_prog] folds exits ([split_exits]).
   (1) A copy of a frozen value.  When the start's paths are taken in the
       initial clause ([fold_start]), a variable [v] that every start path
       assigns the same variable [x] (or the same integer), that no other path
       and no exit assigns, and that [observed] does not name, equals [x] in
       every state after the first step, provided [x] is frozen: no path,
       start path or exit assigns it.  [v] is replaced by [x] in every path
       after the start and in the final forms.  No transition enters the
       start, so every state these read comes after the first step.
   (1') [simplify_by_pre]: a conjunct over frozen variables that [pre]
       implies is dropped, and a path or final form with one that [pre]
       contradicts is dropped (its guarantee is that function's).
   (2) A path whose condition simplifies to false is dropped, and with the
       paths the locations no longer reachable (and their final forms).  The
       final forms were fixed before this, so a location left with no path
       stays a non-final location where the copy is stuck, as it was.
   (2') With [block_nonterminating], a path into a location from which no
       final form's location is reachable is dropped too (llvm2lts sends a
       failed [__VERIFIER_assume] to such a location, which loops forever):
       the runs that reach a final state are unchanged, and the others stop
       instead of diverging, which a universal insensitive copy cannot tell
       apart: its runs count only when they reach a final state, as a
       premise of co-termination too.
   (2'') [compose_start]: a location that only the start's paths enter, with
       exclusive paths that read no nondeterministic value and no stuck
       state (any stuck state, with [block_nonterminating]), is composed
       into the start's paths.
   (3) Liveness.  [live l] is the least solution of: [live l] contains, for
       each final form at [l], the variables of its condition and, for each
       observed [x], those of its assignment to [x] ([x] itself when it has
       none); and, for each path
       from [l] to [l'], the variables of its condition and, for each [y] of
       [live l'], those of its assignment to [y] ([y] itself when it has
       none).  An assignment to a variable not live at the path's target is
       dropped, then (0)'s nondeterministic conjuncts again (a value only a
       dead assignment read is now free), and liveness is taken again.
       [pre] makes nothing live: a variable that only [pre] reads (an input
       that the specialisation (1') left unread, such as a secret the
       pruned branches alone compared) is not part of the state, and the
       initial clause, which reads [pre], reads it as a variable of its own,
       existentially.
   (4) Coalescing.  Two variables interfere when some location (the start
       included) has both live.  Along each assignment [y := t] whose term
       reads exactly one variable [z] (pure copies first, then those that
       involve an observed variable, then by name), the classes of [y] and
       [z] are merged when no member of one interferes with a member of the
       other, at most one member of the union is observed or read by [pre],
       and every member is an integer.  A class is named by its observed or
       [pre]-read member, else by its first member in [p.vars]; each member
       is renamed to it in every condition and assignment, an assignment to
       a member goes to the name, and one that became [r := r] is dropped.
       The state keeps the names of the classes with a member live at a
       reachable location (or at the start when [init_reads]).

   Guarantee: the program counter and the kept variables are a state of a
   transition system with the same runs as [p]'s up to the dropped
   variables (with (2'), the same runs that reach a final state), the same
   final states and the same final values of the
   [observed] variables.  For (0): each path relates the same pairs of
   states ([unify_nondets], [drop_free_nondets]), and the folded exits
   are [load_prog]'s.
   For (3) and (4): call two states at location [l] related when they agree
   on [live l], read through the renaming (the name of a class holds the
   value of its member live at [l], and at most one member is).  The
   conditions and the kept assignments of a path from [l] read only
   [live l], and its assignments give every variable of [live l'] the same
   value on both sides, so two related states enable the same paths with
   the same nondeterministic values and step to related states, and agree
   on being final and on the observed final values; the relation is a
   bisimulation that respects finality and the observed values, which are
   all the property reads.  [pre] reads the start: a variable it reads
   that is live there keeps its name ((4) never renames two of them into one
   class); one that is not live is read by no path, final form or [post],
   so two start states that differ only in it have the same runs, and
   reading [pre] with it existentially quantified admits the same runs as
   reading it over the full state.  The functions [FN_DB] and [FN_R] read
   the start state: they may read its live part only, by the same argument
   as for the choice functions below.  For (1): every
   state after the first step satisfies [v = x], so the replaced paths are
   enabled and assign exactly as before on every reachable state.  For (2):
   the dropped paths are never enabled; for (2') and (2''), as said there
   (a run of (2'') is one step shorter, which the property does not read,
   and the rankings carry over as [compose_start] says).  Hence the
   relational property is the same, every choice function of an existential
   copy (it may read a state's kept part only, since the runs from two
   related states are the same) and every ranking of a sensitive
   copy carry over in both directions, and since the generated problem is
   sound for the copies it is built from, no answer can become wrong; what
   changes is the arity of the unknowns, and with it the solver's search. *)
let project ~print ~init_reads ~block_nonterminating ~observed ~pre ~pre_reads
    (p : prog) =
  let is_var x = List.exists p.vars ~f:(fun (y, _) -> Ident.tvar_equal x y) in
  (* (0) nondeterministic values read only in a free comparison, ground
     conjuncts that hold, and the exits this leaves *)
  let n_nd0, p =
    let sp, n1 =
      drop_free_nondets_all (unify_nondets ~order:p.nondets p.start_paths)
    in
    let ps, n2 =
      drop_free_nondets_all (unify_nondets ~order:p.nondets p.paths)
    in
    (n1 + n2, { p with start_paths = sp; paths = ps })
  in
  let n_exits, p =
    let has_out l =
      List.exists (p.start_paths @ p.paths) ~f:(fun q -> String.equal q.src l)
    in
    let sink l =
      (not (has_out l))
      && List.exists p.finals ~f:(fun f ->
          String.equal f.f_loc l && Formula.is_true f.f_cond
          && Map.Poly.is_empty f.f_post)
    in
    let exits, paths = split_exits ~sink p.paths in
    (List.length exits, { p with paths; finals = p.finals @ exits })
  in
  let assigned_in (q : path) x = Map.Poly.mem q.post x in
  let all_paths = p.start_paths @ p.paths in
  let frozen x =
    (not (List.exists all_paths ~f:(fun q -> assigned_in q x)))
    && not (List.exists p.finals ~f:(fun f -> Map.Poly.mem f.f_post x))
  in
  (* (1) copies of a frozen variable or of a constant, taken on the start's
     paths *)
  let copies =
    if (not p.fold_start) || List.is_empty p.start_paths then []
    else
      List.filter_map p.vars ~f:(fun (v, _) ->
          if
            Set.mem observed v
            || List.exists p.paths ~f:(fun q -> assigned_in q v)
            || List.exists p.finals ~f:(fun f -> Map.Poly.mem f.f_post v)
          then None
          else
            let value q =
              match Map.Poly.find q.post v with
              | Some (Term.Var (x, _, _) as t)
                when (not (Ident.tvar_equal x v)) && is_var x && frozen x
                ->
                  Some (`Var x, t)
              | Some (Term.FunApp (T_int.Int n, [], _) as t) -> Some (`Int n, t)
              | _ -> None
            in
            match List.map p.start_paths ~f:value with
            | Some (key, t) :: rest
              when List.for_all rest ~f:(function
                     | Some (key', _) -> (
                         match (key, key') with
                         | `Var x, `Var y -> Ident.tvar_equal x y
                         | `Int n, `Int m -> Z.equal n m
                         | _ -> false)
                     | None -> false) ->
                Some (v, t)
            | _ -> None)
  in
  let csub = Map.Poly.of_alist_exn copies in
  let paths, finals =
    if List.is_empty copies then (p.paths, p.finals)
    else
      ( List.map p.paths ~f:(fun q ->
            {
              q with
              cond = Formula.subst csub q.cond;
              post = Map.Poly.map q.post ~f:(Term.subst csub);
            }),
        List.map p.finals ~f:(fun f ->
            {
              f with
              f_cond = Formula.subst csub f.f_cond;
              f_post = Map.Poly.map f.f_post ~f:(Term.subst csub);
            }) )
  in
  (* (1') the facts of [pre] on the frozen variables ([simplify_by_pre]),
     after (1) so that a frozen value's copy reads as the value itself *)
  let start_paths0, paths, finals, n_pre_dropped, n_pre_true =
    simplify_by_pre ~pre ~vars:p.vars p.start_paths paths finals
  in
  let p = { p with start_paths = start_paths0 } in
  (* (2) paths that are never enabled, and the locations they alone reach *)
  let never (q : path) =
    Formula.is_false
      (try Evaluator.simplify q.cond
       with exn_ when not (Common.Timer.is_async exn_) -> q.cond)
  in
  let start_paths = List.filter p.start_paths ~f:(Fn.non never) in
  let paths = List.filter paths ~f:(Fn.non never) in
  let n_false =
    List.length p.start_paths + List.length p.paths - List.length start_paths
    - List.length paths
  in
  let roots =
    if p.fold_start then List.map start_paths ~f:(fun q -> q.dst)
    else [ p.start ]
  in
  let reach = reachable roots paths in
  let paths = List.filter paths ~f:(fun q -> Set.mem reach q.src) in
  let finals = List.filter finals ~f:(fun f -> Set.mem reach f.f_loc) in
  (* (2') with [block_nonterminating], the paths into a location from which
     no final form's location is reachable *)
  let start_paths, paths, reach, n_doomed =
    if not block_nonterminating then (start_paths, paths, reach, 0)
    else
      let rec back seen = function
        | [] -> seen
        | l :: rest ->
            if Set.mem seen l then back seen rest
            else
              back (Set.add seen l)
                (List.filter_map paths ~f:(fun q ->
                     if String.equal q.dst l then Some q.src else None)
                @ rest)
      in
      let live = back Set.Poly.empty (List.map finals ~f:(fun f -> f.f_loc)) in
      let start_paths' =
        List.filter start_paths ~f:(fun q -> Set.mem live q.dst)
      in
      let paths' =
        List.filter paths ~f:(fun q -> Set.mem live q.src && Set.mem live q.dst)
      in
      let roots =
        if p.fold_start then List.map start_paths' ~f:(fun q -> q.dst)
        else [ p.start ]
      in
      let reach = reachable roots paths' in
      let paths' = List.filter paths' ~f:(fun q -> Set.mem reach q.src) in
      ( start_paths',
        paths',
        reach,
        List.length start_paths + List.length paths - List.length start_paths'
        - List.length paths' )
  in
  (* (2'') a location entered only from the start, composed into it *)
  let start_paths, paths, reach, n_composed =
    if not p.fold_start then (start_paths, paths, reach, 0)
    else
      let finals = List.filter finals ~f:(fun f -> Set.mem reach f.f_loc) in
      let start_paths, paths, n =
        compose_start ~block_nonterminating ~start:p.start start_paths paths
          finals
      in
      if n = 0 then (start_paths, paths, reach, 0)
      else
        let reach =
          reachable (List.map start_paths ~f:(fun (q : path) -> q.dst)) paths
        in
        ( start_paths,
          List.filter paths ~f:(fun (q : path) -> Set.mem reach q.src),
          reach,
          n )
  in
  let finals = List.filter finals ~f:(fun f -> Set.mem reach f.f_loc) in
  (* (3) the variables each location's future reads *)
  let vars_of_term t = Set.filter (Term.tvs_of t) ~f:is_var in
  let vars_of_formula phi = Set.filter (Formula.tvs_of phi) ~f:is_var in
  let observed_vars = Set.filter observed ~f:is_var in
  let all_locs =
    List.dedup_and_sort ~compare:String.compare (p.start :: Set.to_list reach)
  in
  let final_reads l =
    Set.Poly.union_list
    @@ List.filter_map finals ~f:(fun f ->
        if not (String.equal f.f_loc l) then None
        else
          Some
            (Set.Poly.union_list
            @@ vars_of_formula f.f_cond
               :: List.map (Set.to_list observed_vars) ~f:(fun x ->
                   match Map.Poly.find f.f_post x with
                   | Some t -> vars_of_term t
                   | None -> Set.Poly.singleton x)))
  in
  let reads_into (q : path) live_dst =
    Set.Poly.union_list
    @@ vars_of_formula q.cond
       :: List.map (Set.to_list live_dst) ~f:(fun y ->
           match Map.Poly.find q.post y with
           | Some t -> vars_of_term t
           | None -> Set.Poly.singleton y)
  in
  (* [pre] seeds nothing: a variable it reads that nothing after the start
     reads stays out of the state (see (3)) *)
  let liveness qs =
    let base =
      Map.Poly.of_alist_exn
      @@ List.map all_locs ~f:(fun l -> (l, final_reads l))
    in
    let rec fix live =
      let live' =
        List.fold qs ~init:live ~f:(fun acc (q : path) ->
            Map.Poly.update acc q.src ~f:(fun s ->
                Set.union
                  (Option.value s ~default:Set.Poly.empty)
                  (reads_into q
                     (Option.value (Map.Poly.find live q.dst)
                        ~default:Set.Poly.empty))))
      in
      if Map.Poly.equal Set.equal live live' then live else fix live'
    in
    fix base
  in
  let live_at live l =
    Option.value (Map.Poly.find live l) ~default:Set.Poly.empty
  in
  (* an assignment to a variable the target does not read is dropped *)
  let drop_dead live (q : path) =
    let post = Map.Poly.filter_keys q.post ~f:(Set.mem (live_at live q.dst)) in
    let fvs =
      Set.union (Formula.tvs_of q.cond)
        (Set.Poly.union_list @@ List.map (Map.Poly.data post) ~f:Term.tvs_of)
    in
    { q with post; nds = List.filter q.nds ~f:(Set.mem fvs) }
  in
  let live = liveness (start_paths @ paths) in
  let start_paths = List.map start_paths ~f:(drop_dead live) in
  let paths = List.map paths ~f:(drop_dead live) in
  (* a nondeterministic value read only by a dead assignment may now be free *)
  let start_paths, n1 = drop_free_nondets_all start_paths in
  let paths, n2 = drop_free_nondets_all paths in
  let n_nd = n_nd0 + n1 + n2 in
  let live = liveness (start_paths @ paths) in
  let start_paths = List.map start_paths ~f:(drop_dead live) in
  let paths = List.map paths ~f:(drop_dead live) in
  (* (4) coalescing *)
  let protected_vars = Set.filter (Set.union observed pre_reads) ~f:is_var in
  let live_sets = List.map all_locs ~f:(live_at live) in
  let sort_of x =
    List.Assoc.find_exn p.vars ~equal:Ident.tvar_equal x
  in
  let affinity =
    let of_assign y t =
      match Set.to_list (vars_of_term t) with
      | [ z ] when is_var y && not (Ident.tvar_equal y z) ->
          let w = match t with Term.Var _ -> 2 | _ -> 1 in
          [ (y, z, w) ]
      | _ -> []
    in
    List.concat_map (start_paths @ paths) ~f:(fun q ->
        List.concat_map (Map.Poly.to_alist q.post) ~f:(fun (y, t) ->
            of_assign y t))
    @ List.concat_map finals ~f:(fun f ->
        List.concat_map (Set.to_list observed_vars) ~f:(fun x ->
            match Map.Poly.find f.f_post x with
            | Some t -> of_assign x t
            | None -> []))
    |> List.dedup_and_sort ~compare:(fun (y1, z1, w1) (y2, z2, w2) ->
        let obs y z = Set.mem observed_vars y || Set.mem observed_vars z in
        match Int.compare w2 w1 with
        | 0 -> (
            match Bool.compare (obs y2 z2) (obs y1 z1) with
            | 0 ->
                List.compare String.compare
                  [ Ident.name_of_tvar y1; Ident.name_of_tvar z1 ]
                  [ Ident.name_of_tvar y2; Ident.name_of_tvar z2 ]
            | c -> c)
        | c -> c)
  in
  let classes =
    List.fold affinity
      ~init:(List.map p.vars ~f:(fun (x, _) -> Set.Poly.singleton x))
      ~f:(fun classes (y, z, _) ->
        let c1 = List.find_exn classes ~f:(Fn.flip Set.mem y) in
        let c2 = List.find_exn classes ~f:(Fn.flip Set.mem z) in
        let c = Set.union c1 c2 in
        if
          Set.mem c1 z
          || Set.length (Set.inter c protected_vars) > 1
          || (not (Set.for_all c ~f:(sort_of >> Term.is_int_sort)))
          || List.exists live_sets ~f:(fun s ->
              Set.exists c1 ~f:(Set.mem s) && Set.exists c2 ~f:(Set.mem s))
        then classes
        else
          c
          :: List.filter classes ~f:(fun c' ->
              not (phys_equal c' c1 || phys_equal c' c2)))
  in
  let rep_of =
    Map.Poly.of_alist_exn
    @@ List.concat_map classes ~f:(fun c ->
        let r =
          match Set.to_list (Set.inter c protected_vars) with
          | [ x ] -> x
          | _ ->
              fst (List.find_exn p.vars ~f:(fun (x, _) -> Set.mem c x))
        in
        List.map (Set.to_list c) ~f:(fun x -> (x, r)))
  in
  let rep x = Map.Poly.find_exn rep_of x in
  let merged =
    List.filter_map p.vars ~f:(fun (x, _) ->
        let r = rep x in
        if Ident.tvar_equal r x then None else Some (x, r))
  in
  let ren =
    Map.Poly.of_alist_exn
    @@ List.map merged ~f:(fun (x, r) -> (x, Term.mk_var r (sort_of r)))
  in
  let identity r = function
    | Term.Var (y, _, _) -> Ident.tvar_equal y r
    | _ -> false
  in
  let rename_path (q : path) =
    let post =
      Map.Poly.fold q.post ~init:Map.Poly.empty ~f:(fun ~key ~data acc ->
          let r = rep key and t = Term.subst ren data in
          if identity r t then acc else Map.Poly.set acc ~key:r ~data:t)
    in
    { q with cond = Formula.subst ren q.cond; post }
  in
  let start_paths = List.map start_paths ~f:rename_path in
  let paths = List.map paths ~f:rename_path in
  let finals =
    List.map finals ~f:(fun f ->
        {
          f with
          f_cond = Formula.subst ren f.f_cond;
          f_post =
            Map.Poly.filter_mapi f.f_post ~f:(fun ~key ~data ->
                let t = Term.subst ren data in
                if Set.mem observed_vars key && not (identity key t) then
                  Some t
                else None);
        })
  in
  let state_locs =
    if init_reads then Set.add reach p.start else reach
  in
  let kept =
    Set.Poly.of_list
    @@ List.concat_map (Set.to_list state_locs) ~f:(fun l ->
        List.map (Set.to_list (live_at live l)) ~f:rep)
  in
  let vars = List.filter p.vars ~f:(fun (x, _) -> Set.mem kept x) in
  let init_vars =
    let at_start = Set.Poly.map (live_at live p.start) ~f:rep in
    List.filter vars ~f:(fun (x, _) -> Set.mem at_start x)
  in
  let used_nds =
    Set.Poly.of_list (List.concat_map (start_paths @ paths) ~f:(fun q -> q.nds))
  in
  let nondets = List.filter p.nondets ~f:(fun (x, _) -> Set.mem used_nds x) in
  let locs = List.sort ~compare:String.compare (Set.to_list reach) in
  print
  @@ lazy
       (sprintf
          "ltsrel: copy %d projected: %d of %d variables kept (dropped: %s; \
           merged: %s); copies replaced: %s; %d free nondeterministic \
           comparisons dropped; %d exits folded; %d paths or final forms \
           that pre excludes dropped; %d conjuncts that pre implies \
           dropped; %d paths never enabled dropped; %d paths to no final \
           state dropped; %d locations composed into the start; %d \
           locations reachable; %d of %d nondeterministic values kept"
          p.idx (List.length vars) (List.length p.vars)
          (String.concat_map_list ~sep:","
             (List.filter p.vars ~f:(fun (x, _) ->
                  (not (Set.mem kept x))
                  && not (List.Assoc.mem merged ~equal:Ident.tvar_equal x)))
             ~f:(fst >> Ident.name_of_tvar))
          (if List.is_empty merged then "none"
           else
             String.concat_map_list ~sep:"," merged ~f:(fun (x, r) ->
                 Ident.name_of_tvar x ^ "->" ^ Ident.name_of_tvar r))
          (if List.is_empty copies then "none"
           else
             String.concat_map_list ~sep:"," copies ~f:(fun (v, t) ->
                 Ident.name_of_tvar v ^ ":=" ^ Term.str_of t))
          n_nd n_exits n_pre_dropped n_pre_true n_false n_doomed n_composed
          (List.length locs)
          (List.length nondets) (List.length p.nondets));
  {
    p with
    pc =
      (if List.length locs > 1 then Some (Ident.Tvar (sprintf "pc_%d" p.idx))
       else None);
    loc_index =
      Map.Poly.of_alist_exn
      @@ List.mapi
           (program_order ~start:p.start (start_paths @ paths) locs)
           ~f:(fun i l -> (l, i));
    only_loc = (match locs with [ l ] -> l | _ -> p.start);
    start_paths;
    paths;
    finals;
    vars;
    init_vars;
    nondets;
  }

(* ------------------------------------------------------------------ *)
(* The no-blocking precondition                                         *)
(* ------------------------------------------------------------------ *)

(* how long a quantified validity question of [nb_blocked] may take *)
let nb_timeout_ms = 2000

(* [nb_blocked ~pre p]: the locations of copy [p] where a state that is not
   final may have no successor, each with [`Blocked] (such a state exists)
   or [`Undecided] (Z3 decided neither way within [nb_timeout_ms]).  A
   location is fine when the disjunction of its paths' conditions and of its
   final forms' conditions, each path's nondeterministic values
   existentially quantified, is valid; at the start, when no path enters it
   (so every state there is a start state), under [pre].  The other states
   at a location are not restricted to the reachable ones, so a location
   listed may still have no reachable blocked state: the check is sufficient
   for no blocking, not necessary.  The quantified question is asked only
   when the condition is not valid with the values free (a valid
   quantifier-free disjunction is valid for every choice of them). *)
let nb_blocked ~pre (p : prog) =
  let all = p.start_paths @ p.paths in
  let locs =
    List.dedup_and_sort ~compare:String.compare
      (p.start :: Map.Poly.keys p.loc_index)
  in
  List.filter_map locs ~f:(fun l ->
      let out = List.filter all ~f:(fun (q : path) -> String.equal q.src l) in
      let fs = List.filter p.finals ~f:(fun f -> String.equal f.f_loc l) in
      let d =
        Formula.or_of
          (List.map out ~f:(fun (q : path) -> q.cond)
          @ List.map fs ~f:(fun f -> f.f_cond))
      in
      let hyp =
        if
          String.equal l p.start
          && not (List.exists all ~f:(fun (q : path) -> String.equal q.dst l))
        then pre
        else Formula.mk_true ()
      in
      let nds =
        let fvs = Formula.tvs_of d in
        List.filter p.nondets ~f:(fun (x, _) -> Set.mem fvs x)
      in
      if Formula.is_true d then None
      else if check_unsat (Formula.and_of [ hyp; Formula.mk_neg d ]) then None
      else if List.is_empty nds then Some (l, `Blocked)
      else
        match
          Z3Smt.Z3interface.check_valid ~timeout:(Some nb_timeout_ms) ~id:None
            (get_fenv ())
            (Formula.mk_imply hyp (Formula.exists nds d))
        with
        | `Valid -> None
        | `Invalid _ -> Some (l, `Blocked)
        | _ -> Some (l, `Undecided)
        | exception exn_ when not (Common.Timer.is_async exn_) ->
            Some (l, `Undecided))

(* [nb_check ~print ~pre progs]: [nb_blocked] for every copy of [progs],
   printed (one line per copy with a listed location); a listed location of
   a copy that is not an insensitive universal one refuses the
   specification.

   Which form of a copy it reads.  [progs] are the copies as [load_prog]
   reads them, before [project]: the program's transitions (pass-through
   locations contracted, parallel transitions merged, exits and the start's
   transitions folded), which have the program's blocked states, each at the
   location the program has it.  The encoding is built from the projected
   copies, and the proofs need no blocked state there; for a copy that is not
   exempt, [project] keeps the same runs from the same reachable states (its
   steps relate the same pairs of reachable states, the composition into the
   start composes only locations where no state is stuck, and only an exempt
   copy loses diverging paths), so a copy with no blocked reachable state
   keeps none.  The projected form is the worse one to read with a check that
   looks at every state of a location: the composition into the start leaves
   at a composed location a final form and no path, reached only by start
   paths restricted to the states where that form holds, so every reachable
   state there is final while the location's condition is not valid.

   Why the insensitive universal copies are exempt.  The encoding's
   soundness and completeness proofs use the absence of blocked states for
   the other copies only: a run of an insensitive universal copy counts only
   when it reaches a final state (as a premise of the property, and of
   co-termination), so the soundness argument follows such runs and never a
   blocked one, and the completeness argument's invariant has no step from
   a state where such a copy is blocked, which no clause demands.  A blocked
   state of a sensitive universal copy, or of any existential copy, is where
   the encoding and the property part: scheduling a blocked sensitive
   universal copy forever satisfies every step clause vacuously, so the
   encoding accepts a diverging sensitive copy beside it; a blocked
   insensitive existential copy need never be scheduled while another
   existential copy diverges, so the encoding accepts a property whose
   witnesses do not exist; and a sensitive existential copy blocked at its
   start can never be scheduled, so a diverging universal copy beside it is
   scheduled alone and their lag grows past every bound, and the encoding
   has no solution although the property holds.  Which reading a blocked run should have is
   not settled; until it is, such a specification is declined.  (The
   projection makes insensitive universal copies stop where they would
   diverge without reaching a final state, which this exemption admits.) *)
let nb_check ~print ~pre (progs : prog array) =
  let modes p =
    sprintf "%s %s"
      (match p.quant with Forall -> "forall" | Exists -> "exists")
      (match p.tmode with Insensitive -> "insensitive" | Sensitive -> "sensitive")
  in
  let exempt p = equal_quant p.quant Forall && equal_tmode p.tmode Insensitive in
  let found =
    List.filter_map (Array.to_list progs) ~f:(fun p ->
        match nb_blocked ~pre p with [] -> None | bad -> Some (p, bad))
  in
  List.iter found ~f:(fun (p, bad) ->
      print
      @@ lazy
           (sprintf "ltsrel: NB copy %d (%s)%s: %s" p.idx (modes p)
              (if exempt p then " exempt" else "")
              (String.concat_map_list ~sep:", " bad ~f:(fun (l, r) ->
                   sprintf "%s %s" l
                     (match r with
                     | `Blocked -> "blocked"
                     | `Undecided -> "undecided")))));
  match List.find found ~f:(fun (p, _) -> not (exempt p)) with
  | None -> ()
  | Some (p, bad) ->
      let l, r = List.hd_exn bad in
      refuse
        "not supported: copy %d (%s) %s at location %s: a state that is not \
         final may have no successor there, and -p ltsrel assumes that no copy \
         other than an insensitive universal one has such a state"
        p.idx (modes p)
        (match r with
        | `Blocked -> "blocks"
        | `Undecided -> "may block (undecided)")
        l

(* ------------------------------------------------------------------ *)
(* The constraints                                                      *)
(* ------------------------------------------------------------------ *)

(* A clause [body => head], the body a conjunction and the head a
   disjunction. *)
type clause = { head : Formula.t list; body : Formula.t list }

let prime x = Ident.Tvar (Ident.name_of_tvar x ^ "'")
let var (x, s) = Term.mk_var x s
let int n = T_int.from_int n

(* The state of one copy as terms: its program counter, when it has one,
   and its variables, in [prog.vars]'s order. *)
type cstate = { pct : Term.t option; vts : Term.t list }

let terms_of st = Option.to_list st.pct @ st.vts
let loc_term p l = int (Map.Poly.find_exn p.loc_index l)

let cur_state p =
  {
    pct = Option.map p.pc ~f:(fun x -> var (x, T_int.SInt));
    vts = List.map p.vars ~f:var;
  }

let primed_state p =
  {
    pct = Option.map p.pc ~f:(fun x -> var (prime x, T_int.SInt));
    vts = List.map p.vars ~f:(fun (x, s) -> var (prime x, s));
  }

(* the state before the first step: at the start, with the current
   variables *)
let initial_state p =
  {
    pct = Option.map p.pc ~f:(fun _ -> loc_term p p.start);
    vts = List.map p.vars ~f:var;
  }

(* the state after path [q] taken from the current variables *)
let post_state p q =
  {
    pct = Option.map p.pc ~f:(fun _ -> loc_term p q.dst);
    vts =
      List.map p.vars ~f:(fun (x, s) ->
          match Map.Poly.find q.post x with Some t -> t | None -> var (x, s));
  }

let state_eqs (a : cstate) (b : cstate) =
  (match (a.pct, b.pct) with
    | Some t1, Some t2 -> [ Formula.eq t1 t2 ]
    | _ -> [])
  @ List.map2_exn a.vts b.vts ~f:Formula.eq

(* the copy is at location [l].  Without a program counter the copy is
   always at its one location, or, before its first step, at its start *)
let at p (st : cstate) l =
  match st.pct with
  | Some (Term.FunApp (T_int.Int n, [], _)) ->
      Formula.mk_bool (Z.equal n (Z.of_int (Map.Poly.find_exn p.loc_index l)))
  | Some t -> Formula.eq t (loc_term p l)
  | None -> Formula.mk_bool (String.equal l p.only_loc || String.equal l p.start)

(* a formula over the current variables, read at state [st] *)
let at_state p (st : cstate) phi =
  Formula.subst
    (Map.Poly.of_alist_exn
    @@ List.map2_exn p.vars st.vts ~f:(fun (x, _) t -> (x, t)))
    phi

(* F_i: the copy is in a final state *)
let in_form p (st : cstate) f =
  Formula.mk_and (at p st f.f_loc) (at_state p st f.f_cond)

let final p (st : cstate) = Formula.or_of (List.map p.finals ~f:(in_form p st))

(* the final value of variable [x] in form [f], read at state [st] *)
let final_value p (st : cstate) f (x, s) =
  let t =
    match Map.Poly.find f.f_post x with Some t -> t | None -> var (x, s)
  in
  Term.subst
    (Map.Poly.of_alist_exn
    @@ List.map2_exn p.vars st.vts ~f:(fun (y, _) u -> (y, u)))
    t

(* A lag of a sensitive copy: the copy [s], the other copy [i], its counter
   and bound, and the functional unknown that chooses the bound. *)
type lag = { li : int; ls : int; d : Ident.tvar; b : Ident.tvar; fndb : string }

type ctx = {
  progs : prog array;  (** 0-based *)
  k : int;
  prophs : (int * (Ident.tvar * Ident.tvar * Sort.t) list) list;
      (** per universal copy: (prophecy, the variable it predicts, sort) *)
  frozen : (Ident.tvar * Ident.tvar * Sort.t) list;
      (** with two or more existential copies: per variable of an existential
          copy's start state, (its frozen copy [w_v_j], the variable, sort);
          empty otherwise *)
  lags : lag list;
  final_needs_prophecy : bool;
      (** Definition 7's (m3'): a universal copy is final only when its prophecy
          is correct *)
}

let prophecy_terms ctx =
  List.concat_map ctx.prophs ~f:(fun (_, l) ->
      List.map l ~f:(fun (pr, _, s) -> var (pr, s)))

(* the frozen copies of the existential copies' start states *)
let frozen_terms ctx = List.map ctx.frozen ~f:(fun (w, _, s) -> var (w, s))

(* the prophecies of copy [i] (0-based) are right in form [f] at [st] *)
let prophecy_right ctx i (st : cstate) f =
  match List.Assoc.find ctx.prophs ~equal:Int.equal i with
  | None -> []
  | Some l ->
      let p = ctx.progs.(i) in
      List.map l ~f:(fun (pr, x, s) ->
          Formula.eq (var (pr, s)) (final_value p st f (x, s)))

(* F'_i: final, and, under Definition 7's (m3'), with right prophecies *)
let final' ctx i st =
  let p = ctx.progs.(i) in
  if ctx.final_needs_prophecy then
    Formula.or_of
      (List.map p.finals ~f:(fun f ->
           Formula.and_of (in_form p st f :: prophecy_right ctx i st f)))
  else final p st

let inv_name = "Inv"

(* the arguments of Inv and of the schedulers: pr.., w.., d.., b.., then
   each copy's program counter and variables *)
let inv_args ctx ~ds (states : cstate array) =
  prophecy_terms ctx @ frozen_terms ctx @ ds
  @ List.map ctx.lags ~f:(fun l -> var (l.b, T_int.SInt))
  @ List.concat_map (Array.to_list states) ~f:terms_of

let app name args =
  Formula.mk_atom
  @@ Atom.mk_pvar_app (Ident.Pvar name) (List.map args ~f:Term.sort_of) args

let inv_atom ctx ~ds states = app inv_name (inv_args ctx ~ds states)
let cur_ds ctx = List.map ctx.lags ~f:(fun l -> var (l.d, T_int.SInt))
let cur_states ctx = Array.map ctx.progs ~f:cur_state

let sch_name a =
  "Sch"
  ^ String.concat
      (Array.to_list (Array.map a ~f:(fun b -> if b then "T" else "F")))

let sch_atom ctx a =
  app (sch_name a) (inv_args ctx ~ds:(cur_ds ctx) (cur_states ctx))

(* the non-empty subsets of the copies, as membership arrays, in the order
   of their binary numbering with copy 1 the most significant *)
let subsets k =
  List.init
    ((1 lsl k) - 1)
    ~f:(fun n ->
      let n = n + 1 in
      Array.init k ~f:(fun i -> n land (1 lsl (k - 1 - i)) <> 0))

let fn_r_prefix ctx j =
  let exis =
    List.filter (Array.to_list ctx.progs) ~f:(fun p ->
        equal_quant p.quant Exists)
  in
  "FN_R" ^ if List.length exis = 1 then "" else string_of_int ctx.progs.(j).idx

let fn_r_name ctx j n =
  fn_r_prefix ctx j
  ^ if List.length ctx.progs.(j).nondets = 1 then "" else sprintf "_%d" n

(* the functional unknown choosing a sensitive existential copy's
   transition, and the variable holding its choice *)
let fn_sel_name ctx j = fn_r_prefix ctx j ^ "_sel"
let sel_var p = Ident.Tvar (sprintf "sel_%d" p.idx)

(* An FN atom [name(prophecies, frozen start states, state of copy j, out)] *)
let fn_atom ctx ~prophecy (st : cstate) name out =
  let args =
    (if prophecy then prophecy_terms ctx else [])
    @ frozen_terms ctx @ terms_of st @ [ out ]
  in
  app name args

(* FN_R atoms choosing the nondeterministic values [nds] of copy [j] at
   state [st] from the prophecies and that state *)
let fn_r_atoms ctx ~prophecy j st nds =
  let p = ctx.progs.(j) in
  List.map nds ~f:(fun x ->
      let n, (_, s) =
        Option.value_exn
          (List.findi p.nondets ~f:(fun _ (y, _) -> Ident.tvar_equal x y))
      in
      fn_atom ctx ~prophecy st (fn_r_name ctx j (n + 1)) (var (x, s)))

(* the relation of [paths] from state [st] to the primed state, with the
   final self-loop when [stutter]; T_i(x_i, x_i') for the copy's [paths] *)
let trans_rel ~stutter p st paths =
  let nxt = primed_state p in
  Formula.or_of
  @@ List.map paths ~f:(fun q ->
      Formula.and_of (at p st q.src :: q.cond :: state_eqs nxt (post_state p q)))
  @ if stutter then [ Formula.and_of (final p st :: state_eqs nxt st) ] else []

(* ---- head disjunctions guarded by conditions ---- *)

let max_guarded_branches = 6

(* [guarded_clauses ~body branches]: clauses equivalent to
   [body => \/_p (cond_p /\ atom_p)].  When every condition is [true] this
   is one clause.  When the conditions are pairwise exclusive it is one Horn
   clause [body /\ cond_p => atom_p] per branch and, unless the conditions
   cover every state, [body => \/_p cond_p].  Otherwise it is the
   distribution of the disjunction over the conjunctions, one clause per set
   [S] of branches whose conditions move to the body negated, omitting a set
   whose negated conditions are unsatisfiable.  [enabledness:false] omits,
   in the exclusive case, the clause demanding that some condition holds,
   for a caller whose other clauses demand it already.  Refuses more than
   [max_guarded_branches] guarded branches. *)
let guarded_clauses ?(enabledness = true) ~body branches =
  if List.for_all branches ~f:(fun (c, _) -> Formula.is_true c) then
    [ { head = List.map branches ~f:snd; body } ]
  else
    let arr = Array.of_list branches in
    let n = Array.length arr in
    let exclusive =
      List.for_all (List.init n ~f:Fn.id) ~f:(fun p ->
          List.for_all (List.init n ~f:Fn.id) ~f:(fun q ->
              p >= q || check_unsat (Formula.mk_and (fst arr.(p)) (fst arr.(q)))))
    in
    if exclusive then
      let covering =
        check_unsat
          (Formula.and_of
             (List.map branches ~f:(fun (c, _) -> Formula.mk_neg c)))
      in
      List.map branches ~f:(fun (c, a) -> { head = [ a ]; body = body @ [ c ] })
      @
      if covering || not enabledness then []
      else [ { head = List.map branches ~f:fst; body } ]
    else if n > max_guarded_branches then
      refuse
        "an existential copy's step has %d guarded branches that are not \
         exclusive (at most %d are expanded)"
        n max_guarded_branches
    else
      List.filter_map
        (List.init (1 lsl n) ~f:Fn.id)
        ~f:(fun set ->
          let moved =
            List.filter (List.init n ~f:Fn.id) ~f:(fun p ->
                set land (1 lsl p) <> 0)
          in
          let kept =
            List.filter (List.init n ~f:Fn.id) ~f:(fun p ->
                set land (1 lsl p) = 0)
          in
          let negs =
            List.map moved ~f:(fun p -> Formula.mk_neg (fst arr.(p)))
          in
          if List.exists moved ~f:(fun p -> Formula.is_true (fst arr.(p))) then
            None
          else if
            (not (List.is_empty moved)) && check_unsat (Formula.and_of negs)
          then None
          else
            Some
              {
                head = List.map kept ~f:(fun p -> snd arr.(p));
                body = body @ negs;
              })

(* The ways an existential copy [j] can be stepped from state [st], grouped
   by its location: the group's body (the location, not final there, and the
   FN atoms choosing the nondeterministic values its paths read), its
   branches (condition, successor state), and whether it is the final
   states', where the copy stays.

   The choice among a location's branches is angelic.  For an insensitive
   copy it is the head disjunction of the paper's Remark 3, which the clauses
   of the scheduled steps alone read.  A sensitive copy's choice is read
   also by its well-foundedness clause, and two head disjunctions in two
   clauses choose independently: a run that the step clause continues could
   be one the well-foundedness clause sees end, so a diverging copy would be
   accepted.  Its choice is therefore made by a functional unknown
   [FN_R<j>_sel] of the prophecies and the copy's state, the branch's index
   being the value chosen, as the paper's [U_j] makes every choice explicit;
   both clauses read the same function. *)
type group = {
  g_body : Formula.t list;
  g_branches : (Formula.t * cstate) list;  (** condition, successor *)
  g_final : bool;
}

let exis_groups ctx ~prophecy ?(with_final = true) j (st : cstate) paths =
  let p = ctx.progs.(j) in
  let srcs =
    List.dedup_and_sort ~compare:String.compare
      (List.map paths ~f:(fun q -> q.src))
  in
  List.map srcs ~f:(fun l ->
      let qs = List.filter paths ~f:(fun q -> String.equal q.src l) in
      let nds =
        List.dedup_and_sort ~compare:Ident.tvar_compare
          (List.concat_map qs ~f:(fun q -> q.nds))
      in
      (* a choice exists only among branches that can be enabled together;
         pairwise exclusive branches are taken as the state (and the chosen
         values) decide *)
      let exclusive =
        List.for_alli qs ~f:(fun n q ->
            List.for_alli qs ~f:(fun m q' ->
                m <= n || check_unsat (Formula.mk_and q.cond q'.cond)))
      in
      let selected =
        equal_tmode p.tmode Sensitive && List.length qs >= 2 && not exclusive
      in
      let sel = var (sel_var p, T_int.SInt) in
      let not_exit =
        List.filter_map p.finals ~f:(fun f ->
            if String.equal l f.f_loc && not (Formula.is_true f.f_cond) then
              Some (Formula.mk_neg (at_state p st f.f_cond))
            else None)
      in
      {
        g_body =
          (((at p st l :: not_exit) @ fn_r_atoms ctx ~prophecy j st nds)
          @
          if selected then [ fn_atom ctx ~prophecy st (fn_sel_name ctx j) sel ]
          else []);
        g_branches =
          List.mapi qs ~f:(fun n q ->
              ( (if selected then Formula.mk_and (Formula.eq sel (int n)) q.cond
                 else q.cond),
                post_state p q ));
        g_final = false;
      })
  @
  if with_final && not (Formula.is_false (final p st)) then
    [
      {
        g_body = [ final p st ];
        g_branches = [ (Formula.mk_true (), st) ];
        g_final = true;
      };
    ]
  else []

let rec cartesian = function
  | [] -> [ [] ]
  | xs :: rest ->
      let tails = cartesian rest in
      List.concat_map xs ~f:(fun x -> List.map tails ~f:(fun t -> x :: t))

(* [stepped_clauses ctx ~body ~ds ~univ_next exis] -- the clauses of one
   step in which the existential copies [exis] (each with its groups) move
   and the other copies are at [univ_next]: for every combination of the
   moving copies' groups, [body] with the groups' bodies implies the head
   disjunction of Inv at every combination of their branches *)
let stepped_clauses ctx ~body ~ds ~univ_next exis =
  let combos =
    cartesian
      (List.map exis ~f:(fun (j, gs) -> List.map gs ~f:(fun g -> (j, g))))
  in
  List.concat_map combos ~f:(fun combo ->
      let body = body @ List.concat_map combo ~f:(fun (_, g) -> g.g_body) in
      let branches =
        List.map
          (cartesian
             (List.map combo ~f:(fun (j, g) ->
                  List.map g.g_branches ~f:(fun b -> (j, b)))))
          ~f:(fun choice ->
            let states = Array.copy univ_next in
            List.iter choice ~f:(fun (j, (_, st)) -> states.(j) <- st);
            ( Formula.and_of (List.map choice ~f:(fun (_, (c, _)) -> c)),
              inv_atom ctx ~ds states ))
      in
      guarded_clauses ~body branches)

(* Clause (3) of Definition 4 for the scheduled set [a], with the lag
   updates of Definition 5's (3a)-(3c) and the existential copies stepped
   through their FN_R choices (Definition 6's (m6)). *)
let step_clauses ctx ~prophecy a =
  let k = ctx.k in
  let cur = cur_states ctx in
  let lag_terms, lag_conds =
    List.unzip
    @@ List.map ctx.lags ~f:(fun l ->
        let delta = (if a.(l.li) then 1 else 0) - if a.(l.ls) then 1 else 0 in
        let d = var (l.d, T_int.SInt) in
        if delta = 0 then (d, [])
        else
          let d' = var (prime l.d, T_int.SInt) in
          ( d',
            [
              Formula.or_of
                [
                  final' ctx l.li cur.(l.li);
                  final' ctx l.ls cur.(l.ls);
                  Formula.eq d' (T_int.mk_add d (int delta));
                ];
            ] ))
  in
  let idxs = List.init k ~f:Fn.id in
  let univ_in =
    List.filter idxs ~f:(fun i ->
        a.(i) && equal_quant ctx.progs.(i).quant Forall)
  in
  let exis_in =
    List.filter idxs ~f:(fun i ->
        a.(i) && equal_quant ctx.progs.(i).quant Exists)
  in
  let body =
    [ inv_atom ctx ~ds:(cur_ds ctx) cur; sch_atom ctx a ]
    @ List.map univ_in ~f:(fun i ->
        let p = ctx.progs.(i) in
        trans_rel ~stutter:true p cur.(i) p.paths)
    @ List.concat lag_conds
  in
  let univ_next =
    Array.mapi cur ~f:(fun i st ->
        if List.mem univ_in i ~equal:Int.equal then primed_state ctx.progs.(i)
        else st)
  in
  stepped_clauses ctx ~body ~ds:lag_terms ~univ_next
    (List.map exis_in ~f:(fun j ->
         (j, exis_groups ctx ~prophecy j cur.(j) ctx.progs.(j).paths)))

let wf_name p = sprintf "WF_R%d" p.idx

(* [WF_R<s>(pr.., x_s, pr.., x_s')]: the sensitive copy's step, with the
   prophecies on both sides.  The prophecies do not change along a run, so
   an infinite run of the copy is an infinite chain of the relation however
   they are read, and the relation may depend on them: a copy whose angelic
   choices count up to a predicted final value (while ( * ) x++, reaching the
   other copy's result) terminates by a ranking that reads the prediction,
   which no relation over the copy's own state alone has.  The frozen start
   states, when there are any, are read on both sides for the same reason *)
let wf_atom ctx p (a : cstate) (b : cstate) =
  let pr = prophecy_terms ctx @ frozen_terms ctx in
  app (wf_name p) (pr @ terms_of a @ pr @ terms_of b)

(* [generate ?prophecy ~pre ~post progs]: the constraints of the
   specification whose copies are [progs], over [pre] and [post].
   [prophecy:false] leaves the prophecy variables out (the FN_R unknowns
   then see only their copy's state), which is the paper's incomplete
   encoding kept for comparison. *)
let generate ?(prophecy = true) ~pre ~post (progs : prog array) =
  let k = Array.length progs in
  let idxs = List.init k ~f:Fn.id in
  let univ =
    List.filter idxs ~f:(fun i -> equal_quant progs.(i).quant Forall)
  in
  let exis =
    List.filter idxs ~f:(fun i -> equal_quant progs.(i).quant Exists)
  in
  let sens =
    List.filter idxs ~f:(fun i -> equal_tmode progs.(i).tmode Sensitive)
  in
  let premise =
    List.filter univ ~f:(fun i -> equal_tmode progs.(i).tmode Insensitive)
  in
  let use_prophecy = prophecy && not (List.is_empty exis) in
  (* prophecies for the variables [post] reads only: two final states that
     agree on them make [post] agree, so a choice good for one is good for
     the other, and the choice functions need no more *)
  let post_fvs = Formula.fvs_of post in
  let prophs =
    if not use_prophecy then []
    else
      List.filter_map univ ~f:(fun i ->
          let l =
            List.filter_map progs.(i).all_vars ~f:(fun (x, s) ->
                if Set.mem post_fvs x then
                  Some (Ident.Tvar ("pr_" ^ Ident.name_of_tvar x), x, s)
                else None)
          in
          if List.is_empty l then None else Some (i, l))
  in
  (* one lag per pair of a sensitive copy and another copy: with k = 2 the
     paper's single lag.  A single lag against a set of copies would let one
     copy of the set, or a diverging copy outside it, be scheduled forever
     while another never reaches its final state, so the well-foundedness
     clause would never be reached *)
  let pairs =
    List.concat_map sens ~f:(fun s ->
        List.filter_map idxs ~f:(fun i ->
            if i = s then None
            else if List.mem sens i ~equal:Int.equal && i > s then None
              (* a pair of sensitive copies is counted once *)
            else Some (i, s)))
  in
  let lags =
    let one = List.length pairs = 1 in
    List.map pairs ~f:(fun (i, s) ->
        if one then
          {
            li = i;
            ls = s;
            d = Ident.Tvar "d";
            b = Ident.Tvar "b";
            fndb = "FN_DB";
          }
        else
          let tag = sprintf "%d_%d" (i + 1) (s + 1) in
          {
            li = i;
            ls = s;
            d = Ident.Tvar ("d_" ^ tag);
            b = Ident.Tvar ("b_" ^ tag);
            fndb = "FN_DB_" ^ tag;
          })
  in
  (* E+: with two or more existential copies, a frozen copy [w] of their
     start states is an argument of Inv, of the schedulers, of every choice
     function and of every well-foundedness unknown, equal to the start
     states in the initial clause and unchanged by every step.  Without it
     the encoding is incomplete: two existential copies running [y := *] over
     an input [a], with [post] [y_2 = a_3 /\ y_3 = a_2], hold (each picks the
     other's input), but a choice function of a copy's prophecies and own
     state never sees the other copy's input, which no prophecy carries.  A
     choice function keyed by the prophecies and [w] can follow one fixed
     tuple of witness runs from [w] for each key, which makes the encoding
     complete for any number of existential copies; it stays sound because
     [w], like the prophecies, is fixed along a run.  With at most one
     existential copy the choice functions need only the prophecies and the
     copy's own state, and [w] is left out.  [w] copies [init_vars]: the
     witness runs depend on the start state only through them *)
  let frozen =
    if List.length exis < 2 then []
    else
      List.concat_map exis ~f:(fun j ->
          List.map progs.(j).init_vars ~f:(fun (x, s) ->
              (Ident.Tvar ("w_" ^ Ident.name_of_tvar x), x, s)))
  in
  let ctx =
    {
      progs;
      k;
      prophs;
      frozen;
      lags;
      final_needs_prophecy = use_prophecy && not (List.is_empty sens);
    }
  in
  let cur = cur_states ctx in
  let inv_cur = inv_atom ctx ~ds:(cur_ds ctx) cur in
  let not_final' i = Formula.mk_neg (final' ctx i cur.(i)) in
  (* (1) initiation: the bounds chosen by FN_DB from the initial variables;
     every copy whose start no transition enters takes its first step here,
     universally or through its choices *)
  let init =
    let prog_vars =
      List.concat_map (Array.to_list progs) ~f:(fun p -> List.map p.vars ~f:var)
    in
    let folded i = progs.(i).fold_start in
    let body =
      pre
      :: List.map lags ~f:(fun l ->
          app l.fndb (prog_vars @ [ var (l.b, T_int.SInt) ]))
      @ List.filter_map univ ~f:(fun i ->
          let p = progs.(i) in
          if folded i then
            Some (trans_rel ~stutter:false p (initial_state p) p.start_paths)
          else None)
    in
    let univ_next =
      Array.map progs ~f:(fun p ->
          if p.fold_start && equal_quant p.quant Forall then primed_state p
          else initial_state p)
    in
    (* the frozen start states are the start states themselves *)
    let at_start =
      Map.Poly.of_alist_exn
      @@ List.map frozen ~f:(fun (w, x, s) -> (w, var (x, s)))
    in
    stepped_clauses ctx ~body
      ~ds:(List.map lags ~f:(fun _ -> int 0))
      ~univ_next
      (List.filter_map exis ~f:(fun j ->
           let p = progs.(j) in
           if folded j then
             Some
               ( j,
                 exis_groups ctx ~prophecy:use_prophecy ~with_final:false j
                   (initial_state p) p.start_paths )
           else None))
    |> List.map ~f:(fun c ->
        if Map.Poly.is_empty at_start then c
        else
          {
            head = List.map c.head ~f:(Formula.subst at_start);
            body = List.map c.body ~f:(Formula.subst at_start);
          })
  in
  (* (2) the post condition on final states, where the prophecies were
     right: one clause per combination of the copies' final forms, [post]
     read at their final values *)
  let post_clause =
    if Formula.is_true post then []
    else
      List.map
        (cartesian
           (List.map idxs ~f:(fun i ->
                List.map progs.(i).finals ~f:(fun f -> (i, f)))))
        ~f:(fun forms ->
          let values =
            Map.Poly.of_alist_exn
            @@ List.concat_map forms ~f:(fun (i, f) ->
                let p = progs.(i) in
                List.filter_map p.all_vars ~f:(fun (x, s) ->
                    if Set.mem post_fvs x then
                      Some (x, final_value p cur.(i) f (x, s))
                    else None))
          in
          {
            head = [ Formula.subst values post ];
            body =
              inv_cur
              :: List.concat_map forms ~f:(fun (i, f) ->
                  in_form progs.(i) cur.(i) f :: prophecy_right ctx i cur.(i) f);
          })
  in
  let sets = subsets k in
  (* (3) consecution under each scheduler *)
  let steps =
    List.concat_map sets ~f:(step_clauses ctx ~prophecy:use_prophecy)
  in
  (* (4) a scheduled set moves an unfinished copy when there is one *)
  let fairness =
    List.filter_map sets ~f:(fun a ->
        let outside = List.filter idxs ~f:(fun i -> not a.(i)) in
        if List.is_empty outside then None
        else
          Some
            {
              head =
                List.filter_map idxs ~f:(fun i ->
                    if a.(i) then Some (not_final' i) else None);
              body =
                [
                  inv_cur;
                  sch_atom ctx a;
                  Formula.or_of (List.map outside ~f:not_final');
                ];
            })
  in
  (* (5) some scheduler applies while a copy is unfinished *)
  let totality =
    {
      head = List.map sets ~f:(sch_atom ctx);
      body = [ inv_cur; Formula.or_of (List.map idxs ~f:not_final') ];
    }
  in
  (* Definition 5's (2): each lag bounded while neither copy is final *)
  let bounds =
    List.map lags ~f:(fun l ->
        let d = var (l.d, T_int.SInt) and b = var (l.b, T_int.SInt) in
        {
          head =
            [
              Formula.and_of
                [
                  Formula.leq (T_int.mk_neg b) d;
                  Formula.leq d b;
                  Formula.geq b (int 0);
                ];
            ];
          body = [ inv_cur; not_final' l.li; not_final' l.ls ];
        })
  in
  (* Definition 5's (6): a sensitive copy's steps are well-founded once every
     insensitive universal copy is final.  A step into a location that no
     path leaves (a sink, where the copy only stutters) is not given to the
     relation: a chain of steps that ends in a sink ends there, so the copy
     has an infinite run exactly when the steps between non-sink locations
     have an infinite chain.  Exactly: a solution [W] of the clauses without
     the sink steps gives the solution [W'] of the clauses with them, [W']
     being [W] restricted to sources outside the sinks together with the sink
     steps; a chain of [W'] that takes a sink step cannot continue, since no
     pair of [W'] has its source in a sink, so [W'] is well-founded, and it
     still contains every other step (their sources are not sinks); the
     relation is read in no premise.  Kept, such a step must decrease a
     ranking although nothing follows it, which a ranking of the loop it
     leaves need not do (the exit of [while ( * ) x++] once [x] reached its
     target, where the natural ranking is [0]) *)
  let wfs =
    List.concat_map sens ~f:(fun s ->
        let p = progs.(s) in
        let sinks =
          match p.pc with
          | None -> []
          | Some _ ->
              List.filter (Map.Poly.keys p.loc_index) ~f:(fun l ->
                  (not (String.equal l p.start))
                  && not
                       (List.exists p.paths ~f:(fun q -> String.equal q.src l)))
        in
        let into_sink (st : cstate) =
          match st.pct with
          | Some t ->
              List.exists sinks ~f:(fun l ->
                  String.equal (Term.str_of t) (Term.str_of (loc_term p l)))
          | None -> false
        in
        let ranked_paths =
          List.filter p.paths ~f:(fun q ->
              not (List.mem sinks q.dst ~equal:String.equal))
        in
        let body =
          inv_cur :: List.map premise ~f:(fun i -> final' ctx i cur.(i))
        in
        match p.quant with
        | Forall ->
            if List.is_empty ranked_paths then []
            else
              [
                {
                  head = [ wf_atom ctx p cur.(s) (primed_state p) ];
                  body =
                    body @ [ trans_rel ~stutter:false p cur.(s) ranked_paths ];
                };
              ]
        | Exists ->
            List.concat_map
              (exis_groups ctx ~prophecy:use_prophecy ~with_final:false s
                 cur.(s) p.paths)
              ~f:(fun g ->
                (* a sink step's atom is [true]: the step is in [W'] *)
                guarded_clauses ~enabledness:false ~body:(body @ g.g_body)
                  (List.map g.g_branches ~f:(fun (c, st) ->
                       ( c,
                         if into_sink st then Formula.mk_true ()
                         else wf_atom ctx p cur.(s) st )))
                |> List.filter ~f:(fun cl ->
                    not (List.exists cl.head ~f:Formula.is_true))))
  in
  (init @ post_clause) @ steps @ fairness @ (totality :: bounds) @ wfs

(* ------------------------------------------------------------------ *)
(* Reading pre and post, and the entry points                           *)
(* ------------------------------------------------------------------ *)

let formula_of_sexp ~print (progs : prog array) sexp =
  let uni_senv =
    Map.Poly.of_alist_exn
    @@ List.concat_map (Array.to_list progs) ~f:(fun p -> p.all_vars)
  in
  let envs : SMT.Problem.envs =
    {
      decl_reading = SMT.Problem.Uninterpreted;
      candidates = Map.Poly.empty;
      lifted_universals = Map.Poly.empty;
      uni_sort = Set.Poly.empty;
      uni_senv;
      exi_senv = Map.Poly.empty;
      dep_map = Map.Poly.empty;
      kind_map = Map.Poly.empty;
      fenv = Map.Poly.empty;
      dtenv = Map.Poly.empty;
    }
  in
  let phi =
    try
      (* the reader leaves a numeral whose sort it cannot see as a generic
         number; the copies' variables are integers, as are such numerals *)
      Typeinf.typeinf_formula ~print ~default:(Some T_int.SInt)
      @@ SMT.Smtlib2.of_formula ~print ~inline:true envs sexp
    with exn_ when not (Common.Timer.is_async exn_) ->
      refuse "cannot read the formula %s over the copies' variables: %s"
        (Sexp.to_string sexp) (Exn.to_string exn_)
  in
  let unknown = Set.diff (Formula.fvs_of phi) (Map.Poly.key_set uni_senv) in
  if not (Set.is_empty unknown) then
    refuse "the formula %s names %s, which no copy has" (Sexp.to_string sexp)
      (String.concat_map_set ~sep:", " unknown ~f:Ident.name_of_tvar);
  phi

(* [clauses_of_file ~print ?prophecy ?projection ?translate ?blocks filename]: the
   constraints of the specification in [filename], with the names of the
   generated unknowns ([Inv], [Sch*], [FN_DB*], [FN_R*], [WF_R*]) in clause
   order.  [translate path] gives the T2 text of a copy written in C or LLVM
   IR ([translated_extensions]); without it such a copy is refused.  Such a
   copy's state is cut down by [project] unless [projection] is false (the
   property is the same either way; only the unknowns' arities differ).  Refuses an
   unreadable or ill-formed specification or copy. *)
let clauses_of_file ~print ?prophecy ?(projection = true) ?translate
    ?(blocks = LTS.Problem.Sequential) filename =
  let spec = spec_of_file filename in
  let progs =
    Array.of_list
      (List.mapi spec.copies ~f:(fun i c ->
           load_prog ?translate ~blocks ~idx:(i + 1) c))
  in
  (* pre and post are read over every variable of the copies, before the
     projection removes any *)
  let read =
    Option.value_map ~default:(Formula.mk_true ())
      ~f:(formula_of_sexp ~print progs)
  in
  let pre = read spec.pre and post = read spec.post in
  (* the copies as read: [project] keeps every state that is not blocked
     unblocked in every copy it does not exempt (see [nb_check]) *)
  nb_check ~print ~pre progs;
  let progs =
    if not projection then progs
    else
      let init_reads =
        List.exists spec.copies ~f:(fun c ->
            equal_quant c.quant Exists || equal_tmode c.tmode Sensitive)
      in
      let observed = Formula.fvs_of post in
      let pre_reads = Formula.fvs_of pre in
      (* every copy, T2 or translated: the rewrites are proved for the copy
         model, whatever wrote it *)
      Array.map2_exn progs (Array.of_list spec.copies) ~f:(fun p c ->
          project ~print ~init_reads ~pre
            ~block_nonterminating:
              (equal_quant c.quant Forall && equal_tmode c.tmode Insensitive)
            ~observed ~pre_reads p)
  in
  Array.iter progs ~f:(fun p ->
      print
      @@ lazy
           (sprintf "ltsrel: copy %d: %s%s, %d paths%s, final forms: %s%s" p.idx
              (match p.pc with
              | Some _ ->
                  sprintf "locations %s"
                    (String.concat ~sep:"," (Map.Poly.keys p.loc_index))
              | None -> sprintf "one location %s" p.only_loc)
              (if p.fold_start then
                 sprintf ", start %s taken in the initial clause" p.start
               else "")
              (List.length p.paths)
              (if p.fold_start then
                 sprintf " (+%d from the start)" (List.length p.start_paths)
               else "")
              (String.concat_map_list ~sep:"; " p.finals ~f:(fun f ->
                   sprintf "%s if %s" f.f_loc (Formula.str_of f.f_cond)))
              (if List.is_empty p.finals then
                 " (none: the copy never terminates)"
               else "")));
  generate ?prophecy ~pre ~post progs

(* the constraint problem; the unknowns' kinds come from their names, as a
   [.clp] file's do *)
let problem_of_clauses ~print clauses =
  Parser.of_clp_clauses ~print
  @@ List.map clauses ~f:(fun c ->
      (Formula.or_of c.head, Formula.and_of c.body))

(* ------------------------------------------------------------------ *)
(* Printing as .clp                                                     *)
(* ------------------------------------------------------------------ *)

(* The [.clp] syntax of the formulas the generator builds: integer and
   Boolean variables, integer constants, [+ - *], comparisons, the
   connectives and unknowns applied to terms.  Refuses anything else
   (bit-vectors, division, whose [.clp] reading is Euclidean, arrays). *)
let clp_name x =
  let n = Ident.name_of_tvar x in
  if
    String.length n > 0
    && (Char.is_lowercase n.[0] || Char.equal n.[0] '_')
    && String.for_all n ~f:(fun c ->
        Char.is_alphanum c || Char.equal c '_' || Char.equal c '\'')
  then n
  else refuse "the variable %s has no .clp spelling" n

let rec clp_term = function
  | Term.Var (x, s, _) ->
      if Term.is_bool_sort s then clp_name x ^ " : bool" else clp_name x
  | Term.FunApp (T_int.Int n, [], _) ->
      if Z.(lt n zero) then sprintf "(-%s)" (Z.to_string (Z.neg n))
      else Z.to_string n
  | Term.FunApp ((T_int.Add | T_num.NAdd _), [ t1; t2 ], _) ->
      sprintf "(%s + %s)" (clp_term t1) (clp_term t2)
  | Term.FunApp ((T_int.Sub | T_num.NSub _), [ t1; t2 ], _) ->
      sprintf "(%s - %s)" (clp_term t1) (clp_term t2)
  | Term.FunApp ((T_int.Mul | T_num.NMul _), [ t1; t2 ], _) ->
      sprintf "(%s * %s)" (clp_term t1) (clp_term t2)
  | Term.FunApp ((T_int.Neg | T_num.NNeg _), [ t ], _) ->
      sprintf "(- %s)" (clp_term t)
  | Term.FunApp (T_num.Value (v, _), [], _) -> v
  | Term.FunApp (T_bool.Formula phi, [], _) when Formula.is_true phi -> "true"
  | Term.FunApp (T_bool.Formula phi, [], _) when Formula.is_false phi -> "false"
  | t -> refuse "the term %s has no .clp spelling" (Term.str_of t)

let clp_cmp = function
  | T_bool.Eq -> Some "="
  | T_bool.Neq -> Some "<>"
  | T_int.Leq | T_num.NLeq _ -> Some "<="
  | T_int.Geq | T_num.NGeq _ -> Some ">="
  | T_int.Lt | T_num.NLt _ -> Some "<"
  | T_int.Gt | T_num.NGt _ -> Some ">"
  | _ -> None

let rec clp_formula phi =
  match phi with
  | Formula.Atom (Atom.True _, _) -> "top"
  | Formula.Atom (Atom.False _, _) -> "bot"
  | Formula.Atom (Atom.App (Predicate.Var (Ident.Pvar p, _), args, _), _) ->
      sprintf "%s(%s)" p (String.concat_map_list ~sep:", " args ~f:clp_term)
  | Formula.Atom (Atom.App (Predicate.Psym sym, [ t1; t2 ], _), _)
    when Option.is_some (clp_cmp sym) ->
      sprintf "%s %s %s" (clp_term t1)
        (Option.value_exn (clp_cmp sym))
        (clp_term t2)
  | Formula.UnaryOp (Not, phi, _) -> sprintf "not (%s)" (clp_formula phi)
  | Formula.BinaryOp (And, _, _, _) ->
      "("
      ^ String.concat_map_list ~sep:" and "
          (Formula.conjuncts_list_of phi)
          ~f:clp_formula
      ^ ")"
  | Formula.BinaryOp (Or, _, _, _) ->
      "("
      ^ String.concat_map_list ~sep:" or "
          (Formula.disjuncts_list_of phi)
          ~f:clp_formula
      ^ ")"
  | Formula.BinaryOp (Imply, p1, p2, _) ->
      clp_formula (Formula.mk_or (Formula.mk_neg p1) p2)
  | _ -> refuse "the formula %s has no .clp spelling" (Formula.str_of phi)

let clp_of_clause c =
  let head = List.filter c.head ~f:(Fn.non Formula.is_false) in
  let body = List.filter c.body ~f:(Fn.non Formula.is_true) in
  let body_str =
    if List.is_empty body then "top"
    else String.concat_map_list ~sep:",\n  " body ~f:clp_formula
  in
  if List.is_empty head then sprintf "?- %s." body_str
  else
    sprintf "%s :-\n  %s."
      (String.concat_map_list ~sep:",\n" head ~f:clp_formula)
      body_str

(* the clauses as a [.clp] file that [-p pcsp] reads back to the same
   problem, headed by a comment naming the specification *)
let clp_of_clauses ~source clauses =
  sprintf "(* generated by -p ltsrel from %s *)\n\n%s\n" source
    (String.concat_map_list ~sep:"\n\n" clauses ~f:clp_of_clause)
