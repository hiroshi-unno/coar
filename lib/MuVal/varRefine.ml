(* Vocabulary refinement for safety problems: solve the problem restricted to a
   set of variables, and widen the set when the restricted problem's
   counterexample is spurious.  The scheme follows counterexample-guided
   abstraction refinement over the variables an invariant may read, in the
   spirit of Gupta, Popeea and Rybalchenko, "Predicate Abstraction and
   Refinement for Verifying Multi-Threaded Programs" (POPL 2011), which starts
   from a small per-thread vocabulary and adds what a spurious counterexample
   needs; here the unit added is a variable, not a predicate.

   Setting.  [p] is a safety problem in the sense of [Violation.is_safety_shape]:
   every predicate a greatest fixpoint, universal binders only.  A KEPT set [V]
   of variable names restricts it: every predicate [P(x, y)], with [x] its
   parameters in [V] and [y] the others, becomes

     P'(x) =nu forall y. body_P [Q(a, b) := Q'(a)]

   (each application keeps the arguments at its target's kept positions), and
   the query likewise.  [P'] keeps [P]'s name, so a path of the restricted
   problem names the original predicates.

   Soundness of a restricted YES.  If [I'] is a post-fixpoint of the restricted
   system, then [I(x, y) := I'(x)] is one of the original: for any [x, y] with
   [I'(x)], the restricted body holds at [x], in particular at this [y], and
   its applications [Q'(a)] are [Q(a, b)] read through [I].  Greatest fixpoints
   contain every post-fixpoint, so a restricted query that is valid makes the
   original query valid.  A restricted NO says nothing about the original.

   Refinement.  A refutation tree of the restricted problem (found by the
   path search on it) is checked on the ORIGINAL problem along its shape:
   fresh variables for every node's parameters and binders, the kept
   parameters and the original binders pinned to the tree's own values (so
   the question is whether THIS counterexample is spurious, as in predicate
   abstraction refinement), every application's kept positions equated with
   the child's parameters, and each dropped position [v] equated under a
   tracking literal of its own (one per variable name).  With every literal
   asserted this is the original problem's unfolding along the tree:

   - satisfiable: the model is a refutation tree of the original, which is
     replayed by ground evaluation ([Violation.replay]) before it is believed:
     a real NO;
   - unsatisfiable: literals are dropped one at a time while the question
     stays unsatisfiable; the variables of the literals left are added.
     Keeping them makes the same counterexample infeasible in the next
     restricted problem (a kept position is exactly an asserted literal), so
     it does not come back.  With no literal asserted the question is the
     restricted problem's own unfolding, which the restricted tree
     satisfies, so an empty set means the question was not the one intended,
     and refinement gives up.

   Termination: each round adds a variable or gives up, and the full set is
   the original problem. *)
open Core
open Common.Ext
open Ast
open Ast.LogicOld

(* -- Variables ------------------------------------------------------------ *)

(* [is_worker_param x]: [x] belongs to a thread other than main, by the naming
   the LLVM frontend uses for its concurrent encodings ([t<k>_pc] is thread
   [k]'s position, [t<k>_*] its locals, main is thread 0); every other name is
   main's or shared.  The classification only chooses the first vocabulary;
   soundness never depends on it. *)
let is_worker_param x =
  let s = Ident.name_of_tvar x in
  let n = String.length s in
  if n < 3 || not (Char.equal s.[0] 't') then false
  else
    let rec digits i =
      if i < n && Char.is_digit s.[i] then digits (i + 1) else i
    in
    let j = digits 1 in
    j > 1 && j < n
    && Char.equal s.[j] '_'
    && not (String.equal (String.sub s ~pos:1 ~len:(j - 1)) "0")

(* every parameter name of every predicate *)
let params (p : MuCLP.Problem.t) =
  Set.Poly.of_list
  @@ List.concat_map p.preds ~f:(fun (q : MuCLP.Pred.t) ->
      List.map q.args ~f:fst)

(* the first vocabulary: shared variables and main's locals *)
let initial_vocabulary p = Set.filter (params p) ~f:(Fn.non is_worker_param)

(* [applies p]: [p] is a safety problem (the restriction strengthens only
   greatest fixpoints) with a parameter of a thread other than main (by the
   naming above); the loop is run on such a problem only, so a sequential
   program or any other problem never sees it *)
let applies p =
  Violation.is_safety_shape p && Set.exists (params p) ~f:is_worker_param

(* -- The restriction ------------------------------------------------------ *)

(* [restrict p keep]: [Some p'] as in the header, [None] when [p] is not a
   safety problem (the restriction is a strengthening only for greatest
   fixpoints) or [keep] covers every parameter (nothing to restrict).
   Guarantees: [p'] has the same predicate names, each with the parameters of
   [p] that are in [keep] in their order; a YES of [p'] is a YES of [p]. *)
let restrict (p : MuCLP.Problem.t) keep =
  if not (Violation.is_safety_shape p) then None
  else if Set.is_subset (params p) ~of_:keep then None
  else
    let mask =
      Map.Poly.of_alist_exn
      @@ List.map p.preds ~f:(fun (q : MuCLP.Pred.t) ->
          (q.name, List.map q.args ~f:(fun (x, _) -> Set.mem keep x)))
    in
    let filter m l =
      List.filter_mapi l ~f:(fun i a ->
          if List.nth_exn m i then Some a else None)
    in
    let rewrite =
      Formula.map_atom ~f:(function
        | Atom.App (Predicate.Var (q, sorts), args, info) as a -> (
            match Map.Poly.find mask q with
            | Some m when List.length m = List.length args ->
                Formula.mk_atom
                  (Atom.mk_pvar_app ~info q (filter m sorts) (filter m args))
            | _ -> Formula.mk_atom a)
        | a -> Formula.mk_atom a)
    in
    let preds =
      List.map p.preds ~f:(fun (q : MuCLP.Pred.t) ->
          let m = Map.Poly.find_exn mask q.name in
          let dropped =
            List.filter q.args ~f:(fun (x, _) -> not (Set.mem keep x))
          in
          (* the dropped parameters become binders of fresh names, so no binder
             of the body can capture them *)
          let fresh =
            List.map dropped ~f:(fun (x, s) -> (x, Ident.mk_fresh_tvar (), s))
          in
          let sub =
            Map.Poly.of_alist_exn
            @@ List.map fresh ~f:(fun (x, x', s) -> (x, Term.mk_var x' s))
          in
          let body =
            Formula.mk_forall_if_bounded
              (List.map fresh ~f:(fun (_, x', s) -> (x', s)))
              (Formula.subst sub (rewrite q.body))
          in
          let arg_original_names =
            if List.length q.arg_original_names = List.length q.args then
              filter m q.arg_original_names
            else []
          in
          MuCLP.Pred.make q.kind q.name (filter m q.args) ~arg_original_names
            body)
    in
    Some (MuCLP.Problem.make preds (rewrite p.query))

(* -- The abstract counterexample ------------------------------------------ *)

(* A clause of a body: the binders met on the way, the conditions that hold on
   the path to the head, and the head (an application read as false), or
   [None] when the path ends in a predicate-free formula that is false. *)
type clause = {
  cbinders : (Ident.tvar * Sort.t) list;
  cpath : Formula.t list;
  chead : (Ident.pvar * Term.t list) option;
}

exception Not_path of string

(* Parameter names are shared between predicates in the concurrent encodings
   this pass reads.  Their sorts must agree extensionally.  In particular,
   an [SPoly] sort contains a [Set.Poly] comparator closure, so polymorphic
   equality is partial on this otherwise ordinary comparison.  Structural
   sort keys make the supported comparison exact; an unsupported extensible
   sort is conservatively treated as different. *)
let equal_sort s1 s2 =
  phys_equal s1 s2
  ||
  try
    Sexp.equal
      (Datatype.structural_sort_key s1)
      (Datatype.structural_sort_key s2)
  with exn_ when not (Common.Timer.is_async exn_) -> false

(* [default_value x s]: a value for a variable the model leaves free (any
   value does, the model holding for all of them): 0, false, or the dummy of
   the sort, which for an array is a constant array (main's array of thread
   handles is one); the candidate is replayed before it is believed, so a
   wrong choice costs the candidate, never the answer *)
let default_value x s =
  match s with
  | T_int.SInt -> Value.Int Z.zero
  | T_bool.SBool -> Value.Bool false
  | _ -> (
      try Evaluator.eval_term (Term.mk_dummy s)
      with exn_ when not (Common.Timer.is_async exn_) ->
        raise (Not_path ("no value for " ^ Ident.name_of_tvar x)))

(* [decide ~id phi ~on_sat]: one satisfiability question, asked in a forked
   copy of this process that is killed after [Violation.query_timeout_ms] (and
   a second of slack): [`Sat (on_sat model)], [`Unsat], or [`Undecided] (no
   answer in time, an error, or [on_sat] raising).  Why a copy: Z3's own
   timeout was not honoured on these questions (a 10 s budget still running
   after 37 s, likely nonlinear integer arithmetic from multiplications in the
   program), and a call into Z3 cannot be interrupted from OCaml; killing the
   copy is the bound that holds.  [on_sat] runs in the copy and its result
   crosses [Marshal], so it must be plain data (a candidate tree is: names,
   values and maps).  The copy still passes Z3 its timeout, although Z3's
   timer thread is not copied by [fork]: Z3 chooses its strategy by whether a
   timeout is set, and the same question without one ran to the kill where it
   is answered at once with one.  When no copy can be made (another domain is
   running), the question is asked here under Z3's timeout. *)
let decide ?(ms = Violation.query_timeout_ms) ~id phi ~on_sat =
  let in_copy ~timeout () =
    match
      try
        Z3Smt.Z3interface.check_sat ~id ~timeout (LogicOld.get_fenv ()) [ phi ]
      with exn_ when not (Common.Timer.is_async exn_) ->
        `Unknown (Exn.to_string exn_)
    with
    | `Sat model -> (
        try `Sat (on_sat model)
        with exn_ when not (Common.Timer.is_async exn_) -> `Undecided)
    | `Unsat -> `Unsat
    | _ -> `Undecided
  in
  match
    PCSatCommon.ForkedQuery.run_forked ~ms:(ms + 1000)
      (in_copy ~timeout:(Some ms))
  with
  | `Value v -> v
  | `Lost -> `Undecided
  | `Not_forked -> in_copy ~timeout:(Some ms) ()

(* [clauses phi]: [phi] is false (with its applications read as false exactly
   at the head of the clause chosen) iff, for some clause and some values of
   its binders, every condition of the clause holds and its head is false.
   Defined on conjunctions, disjunctions and implications with a
   predicate-free side, universal binders and lets; anything else (two
   applications under a disjunction, which needs a tree) raises [Not_path]. *)
let rec clauses phi =
  let add_path c f = { c with cpath = f :: c.cpath } in
  let pure f = not (Violation.has_pvar f) in
  let leaf f =
    [ { cbinders = []; cpath = [ Formula.mk_neg f ]; chead = None } ]
  in
  (* the cases follow [Violation.falsify], which replays the result: a
     predicate-free formula is descended like any other, so that a binder of
     it (the restriction puts [forall y. false] in a leaf body) gets a value *)
  match phi with
  | Formula.Atom (Atom.App (Predicate.Var (q, _), args, _), _) ->
      [ { cbinders = []; cpath = []; chead = Some (q, args) } ]
  | Formula.Atom (Atom.False _, _) ->
      [ { cbinders = []; cpath = []; chead = None } ]
  | Formula.Atom _
  | Formula.UnaryOp (Not, _, _)
  | Formula.BinaryOp ((Iff | Xor), _, _, _)
    when pure phi ->
      leaf phi
  | Formula.BinaryOp (And, a, b, _) -> clauses a @ clauses b
  | Formula.BinaryOp (Or, a, b, _) when pure a ->
      List.map (clauses b) ~f:(fun c -> add_path c (Formula.mk_neg a))
  | Formula.BinaryOp (Or, a, b, _) when pure b ->
      List.map (clauses a) ~f:(fun c -> add_path c (Formula.mk_neg b))
  | Formula.BinaryOp (Or, _, _, _) ->
      raise
        (Not_path ("two applications under a disjunction: " ^ Formula.str_of phi))
  | Formula.BinaryOp (Imply, a, b, _) when pure a ->
      List.map (clauses b) ~f:(fun c -> add_path c a)
  | Formula.Bind (Forall, xs, b, _) ->
      List.map (clauses b) ~f:(fun c -> { c with cbinders = xs @ c.cbinders })
  | Formula.LetFormula (x, s, def, b, _) ->
      List.map (clauses b) ~f:(fun c ->
          {
            c with
            cbinders = (x, s) :: c.cbinders;
            cpath = Formula.eq (Term.mk_var x s) def :: c.cpath;
          })
  | phi -> raise (Not_path ("the shape of " ^ Formula.str_of phi))

(* [abstract_path ~id ~print r]: a refutation tree of the restricted problem
   [r], checked by replay on [r] before it is returned.

   The tree is searched for as a PATH by bounded model checking: when no body
   needs two applications false at once ([clauses] succeeds), a refutation
   tree of a safety problem can be taken to be a chain, one child per node.
   Step [i] has a predicate selector and one variable per parameter NAME of
   the problem (a parameter keeps its name across predicates in the
   encodings this serves; a parameter outside the current predicate is
   unconstrained) and one per binder name; a step either follows a clause
   with a head to the next step or ends in a leaf clause.  The encoding is
   linear in the depth, where the unfolding of [Violation.search] is a tree:
   on a two-thread lost-update counter the depth-9 unfolding already exceeded
   [Violation.max_instances].  Depths 1, 2, 4, ... up to
   [Violation.search_max_depth] are asked, one Z3 question each; with
   [deadline] (a [gettimeofday] instant), no question is started after it, so
   the search overruns it by at most one question's budget. *)
let abstract_path ?deadline ?question_ms ~id ~print (r : MuCLP.Problem.t) =
  try
    let preds = Array.of_list r.preds in
    let index = Hashtbl.Poly.create () in
    Array.iteri preds ~f:(fun i (q : MuCLP.Pred.t) ->
        Hashtbl.Poly.set index ~key:q.name ~data:i);
    let pcls = Array.map preds ~f:(fun (q : MuCLP.Pred.t) -> clauses q.body) in
    let qcls = clauses r.query in
    let sorts = Hashtbl.Poly.create () in
    let note_sort (x, s) =
      match Hashtbl.Poly.find sorts x with
      | Some s' when not (equal_sort s s') ->
          raise (Not_path ("two sorts for " ^ Ident.name_of_tvar x))
      | _ -> Hashtbl.Poly.set sorts ~key:x ~data:s
    in
    Array.iter preds ~f:(fun (q : MuCLP.Pred.t) ->
        List.iter q.args ~f:note_sort);
    let pnames = Set.Poly.of_list (Hashtbl.Poly.keys sorts) in
    let bsorts = Hashtbl.Poly.create () in
    let all_cls = List.concat (Array.to_list pcls) @ qcls in
    List.iter all_cls ~f:(fun c ->
        List.iter c.cbinders ~f:(fun (x, s) ->
            if Set.mem pnames x then
              raise
                (Not_path
                   ("a binder named like a parameter: " ^ Ident.name_of_tvar x));
            Hashtbl.Poly.set bsorts ~key:x ~data:s));
    let sel i = Term.mk_var (Ident.Tvar (sprintf "vr_sel_%d" i)) T_int.SInt in
    let st i x = Ident.Tvar (sprintf "vr_s%d_%s" i (Ident.name_of_tvar x)) in
    let bv i x = Ident.Tvar (sprintf "vr_b%d_%s" i (Ident.name_of_tvar x)) in
    let sub i =
      Map.Poly.of_alist_exn
      @@ List.map (Hashtbl.Poly.to_alist sorts) ~f:(fun (x, s) ->
          (x, Term.mk_var (st i x) s))
      @ List.map (Hashtbl.Poly.to_alist bsorts) ~f:(fun (x, s) ->
          (x, Term.mk_var (bv i x) s))
    in
    let is_sel i k = Formula.eq (sel i) (T_int.mk_int (Z.of_int k)) in
    (* entering step [j] at [Q(args)], [args] read under [sb] *)
    let enter j sb q args =
      match Hashtbl.Poly.find index q with
      | None -> Formula.mk_false ()
      | Some k ->
          Formula.and_of
          @@ is_sel j k
             :: List.map2_exn preds.(k).args args ~f:(fun (x, s) a ->
                 Formula.eq (Term.mk_var (st j x) s) (Term.subst sb a))
    in
    (* With a deadline (the search run for its own sake), a step offers only
       the predicates a path can be at then: those some path from the query
       reaches in exactly that many steps.  The disjuncts left out are
       unsatisfiable in every unfolding, so the question is the same one,
       smaller: a program's straight-line start has one predicate a step. *)
    let succs =
      Array.map pcls ~f:(fun cls ->
          List.dedup_and_sort ~compare:Int.compare
          @@ List.filter_map cls ~f:(fun c ->
              Option.bind c.chead ~f:(fun (q, _) -> Hashtbl.Poly.find index q)))
    in
    let at_step = Hashtbl.Poly.create () in
    let rec reached i =
      match Hashtbl.Poly.find at_step i with
      | Some s -> s
      | None ->
          let s =
            if i = 0 then
              List.dedup_and_sort ~compare:Int.compare
              @@ List.filter_map qcls ~f:(fun c ->
                  Option.bind c.chead ~f:(fun (q, _) ->
                      Hashtbl.Poly.find index q))
            else
              List.dedup_and_sort ~compare:Int.compare
              @@ List.concat_map (reached (i - 1)) ~f:(fun k -> succs.(k))
          in
          Hashtbl.Poly.set at_step ~key:i ~data:s;
          s
    in
    let offered i k =
      Option.is_none deadline || List.mem (reached i) k ~equal:Int.equal
    in
    let step_of i ~leaf =
      let sb = sub i in
      Formula.or_of
      @@ List.concat_mapi (Array.to_list pcls) ~f:(fun k cls ->
          if not (offered i k) then []
          else
            List.filter_map cls ~f:(fun c ->
                match (c.chead, leaf) with
                | None, true ->
                    Some
                      (Formula.and_of
                         (is_sel i k :: List.map c.cpath ~f:(Formula.subst sb)))
                | Some (q, args), false ->
                    Some
                      (Formula.and_of
                         ((is_sel i k :: List.map c.cpath ~f:(Formula.subst sb))
                         @ [ enter (i + 1) sb q args ]))
                | _ -> None))
    in
    let qsub = sub (-1) in
    let init =
      Formula.or_of
      @@ List.filter_map qcls ~f:(fun c ->
          Option.map c.chead ~f:(fun (q, args) ->
              Formula.and_of
                (List.map c.cpath ~f:(Formula.subst qsub)
                @ [ enter 0 qsub q args ])))
    in
    let done_ i = Formula.of_bool_var (Ident.Tvar (sprintf "vr_e_%d" i)) in
    let bmc depth =
      (* e_i: a leaf was reached at a step <= i; before that every step moves *)
      Formula.and_of
      @@ init
         :: Formula.mk_iff (done_ 0) (step_of 0 ~leaf:true)
         :: done_ depth
         :: List.concat_map (List.init depth ~f:Fn.id) ~f:(fun i ->
             [
               Formula.mk_imply
                 (Formula.mk_neg (done_ i))
                 (step_of i ~leaf:false);
               Formula.mk_iff
                 (done_ (i + 1))
                 (Formula.mk_or (done_ i) (step_of (i + 1) ~leaf:true));
             ])
    in
    let read model depth : Violation.cand_root =
      let value (x, s) =
        match LogicOld.model_find model (x, s) with
        | Some (Some t) -> Evaluator.eval_term t
        | _ -> default_value x s
      in
      let truth i =
        match value (Ident.Tvar (sprintf "vr_e_%d" i), T_bool.SBool) with
        | Value.Bool b -> b
        | _ -> false
      in
      let last = List.find_exn (List.init (depth + 1) ~f:Fn.id) ~f:truth in
      let binders i =
        Map.Poly.of_alist_exn
        @@ List.map (Hashtbl.Poly.to_alist bsorts) ~f:(fun (x, s) ->
            (x, value (bv i x, s)))
      in
      let rec node i : Violation.cand =
        let k =
          match value (Ident.Tvar (sprintf "vr_sel_%d" i), T_int.SInt) with
          | Value.Int z -> Z.to_int z
          | _ -> raise (Not_path "selector")
        in
        let q = preds.(k) in
        {
          cpred = q.name;
          cvals = List.map q.args ~f:(fun (x, s) -> value (st i x, s));
          binders = binders i;
          children = (if i < last then [ node (i + 1) ] else []);
        }
      in
      { qbinders = binders (-1); roots = [ node 0 ] }
    in
    let late () =
      match deadline with
      | None -> false
      | Some d -> Float.( > ) (Core_unix.gettimeofday ()) d
    in
    let rec go depth =
      if depth > Violation.search_max_depth || late () then None
      else
        match
          Common.PhaseTime.with_phase "vr-path-bmc" (fun () ->
              decide ?ms:question_ms ~id (bmc depth) ~on_sat:(fun model ->
                  read model depth))
        with
        | `Sat cand ->
            print @@ lazy (sprintf "var-refine search: depth %d: found" depth);
            Some cand
        | `Unsat ->
            print @@ lazy (sprintf "var-refine search: depth %d: none" depth);
            go (depth * 2)
        | `Undecided ->
            print
            @@ lazy (sprintf "var-refine search: depth %d: undecided" depth);
            (* without a deadline, a deeper question is larger: give up
               rather than ask it.  With one, go on: a depth with no path is
               the hard question (every shorter path is to be excluded),
               while a depth that has one can be answered by finding it *)
            if Option.is_some deadline then go (depth * 2) else None
    in
    match go 1 with
    | None -> Error "no refutation path of the restricted problem was found"
    | Some cand -> (
        match
          Common.PhaseTime.with_phase "vr-path-replay" (fun () ->
              Violation.replay ~source:"var-refine" r cand)
        with
        | Ok _ -> Ok cand
        | Error why -> Error ("the restricted path did not replay: " ^ why))
  with Not_path why -> Error why

(* -- Concretisation ------------------------------------------------------- *)

type outcome =
  | Real of Witness.violation  (** a replayed refutation tree of the original *)
  | Spurious of Ident.tvar list  (** the variables the unsat core names *)
  | Undecided of string

(* a node of the shaped unfolding: the original predicate, a fresh variable per
   parameter, the body's binders (name, fresh variable, sort), and the nodes
   of the abstract node's children *)
type snode = {
  sfalse : Ident.tvar;  (** a Boolean that implies the node's body is false *)
  spred : MuCLP.Pred.t;
  svars : (Ident.tvar * Sort.t) list;
  mutable sbinders : (Ident.tvar * Ident.tvar * Sort.t) list;
  mutable sformula : Formula.t;
  skids : snode list;
}

exception Not_original of string

let track_var x = Ident.Tvar ("vr_b_" ^ Ident.name_of_tvar x)

(* [concretise ~id original ~dropped abs]: see the header *)
let concretise ~id (original : MuCLP.Problem.t) ~dropped
    (abs : Violation.cand_root) =
  let used = (* global-ok: local to one call *) Hash_set.Poly.create () in
  (* the abstract counterexample's own values: every node's kept parameters
     and the values of the binders the original body has (nondeterministic
     values); the dropped variables' binders of the restricted bodies have
     fresh names and are not pinned.  Pinning makes the question ask whether
     THIS counterexample is spurious, as in predicate abstraction refinement,
     rather than whether any of its shape is; without it the shaped unfolding
     of a 16-step weaver counterexample was not decided in 10 s *)
  let pins = (* global-ok: local to one call *) ref [] in
  let pin x' s v =
    pins := Formula.eq (Term.mk_var x' s) (Violation.term_of_value v) :: !pins
  in
  let pin_binders binders (vals : (Ident.tvar, Value.t) Map.Poly.t) =
    List.iter binders ~f:(fun (x, x', s) ->
        Option.iter (Map.Poly.find vals x) ~f:(pin x' s))
  in
  let rec node (c : Violation.cand) =
    let spred =
      match Violation.find_pred original c.cpred with
      | Some q -> q
      | None -> raise (Not_original (Ident.name_of_pvar c.cpred))
    in
    let svars =
      List.map spred.args ~f:(fun (_, s) -> (Ident.mk_fresh_tvar (), s))
    in
    let n =
      {
        sfalse = Ident.mk_fresh_tvar ();
        spred;
        svars;
        sbinders = [];
        sformula = Formula.mk_true ();
        skids = List.map c.children ~f:node;
      }
    in
    let sub =
      Map.Poly.of_alist_exn
      @@ List.map2_exn spred.args svars ~f:(fun (x, _) (x', s) ->
          (x, Term.mk_var x' s))
    in
    let binders, phi = formula sub n.skids spred.body in
    (* the abstract node's values are those of the kept parameters, in the
       original order *)
    ignore
      (List.fold2_exn spred.args svars ~init:c.cvals
         ~f:(fun vals (x, _) (x', s) ->
           if Set.mem dropped x then vals
           else
             match vals with
             | v :: rest ->
                 pin x' s v;
                 rest
             | [] -> raise (Not_original "arity"))
        : Value.t list);
    pin_binders binders c.binders;
    n.sbinders <- binders;
    n.sformula <- phi;
    (* the body once, behind its own literal, so that a parent applying the
       node's predicate several times refers to the literal instead of
       copying the body each time (copies nest, so the size was exponential
       in the depth) *)
    pins :=
      Formula.mk_imply (Formula.of_bool_var n.sfalse) (Formula.mk_neg phi)
      :: !pins;
    n
  (* [formula sub kids phi]: [phi] under [sub], binders renamed apart, and an
     application [Q(t)] read as false exactly when one of [kids] of predicate
     [Q] is false at [t] *)
  and formula sub kids phi =
    let binders = ref [] in
    let edge (q : MuCLP.Pred.t) args k =
      Formula.and_of
      @@ List.map3_exn q.args args k.svars ~f:(fun (x, _) a (x', s) ->
          let eq = Formula.eq a (Term.mk_var x' s) in
          if Set.mem dropped x then (
            Hash_set.add used x;
            Formula.mk_imply (Formula.of_bool_var (track_var x)) eq)
          else eq)
    in
    let rec go sub = function
      | Formula.Atom (Atom.App (Predicate.Var (q, _), args, _), _) -> (
          let args = List.map args ~f:(Term.subst sub) in
          match Violation.find_pred original q with
          | None -> Formula.mk_true ()
          | Some qp ->
              Formula.and_of
              @@ List.filter_map kids ~f:(fun k ->
                  if Ident.pvar_equal k.spred.name q then
                    Some
                      (Formula.mk_or
                         (Formula.mk_neg (Formula.of_bool_var k.sfalse))
                         (Formula.mk_neg (edge qp args k)))
                  else None))
      | Formula.Atom (_, _) as a -> Formula.subst sub a
      | Formula.UnaryOp (op, a, info) -> Formula.mk_unop ~info op (go sub a)
      | Formula.BinaryOp (op, a, b, info) ->
          Formula.mk_binop ~info op (go sub a) (go sub b)
      | Formula.Bind (Forall, xs, body, _) ->
          let sub =
            List.fold xs ~init:sub ~f:(fun sub (x, s) ->
                let x' = Ident.mk_fresh_tvar () in
                binders := (x, x', s) :: !binders;
                Map.Poly.set sub ~key:x ~data:(Term.mk_var x' s))
          in
          go sub body
      | Formula.LetFormula (x, s, def, body, _) ->
          let x' = Ident.mk_fresh_tvar () in
          let def = Term.subst sub def in
          Formula.mk_and
            (Formula.eq (Term.mk_var x' s) def)
            (go (Map.Poly.set sub ~key:x ~data:(Term.mk_var x' s)) body)
      | phi -> raise (Not_original ("the shape of " ^ Formula.str_of phi))
    in
    let phi = go sub phi in
    (List.rev !binders, phi)
  in
  match
    Common.PhaseTime.with_phase "vr-shape-build" @@ fun () ->
    let roots = List.map abs.roots ~f:node in
    let qbinders, qphi = formula Map.Poly.empty roots original.query in
    pin_binders qbinders abs.qbinders;
    (roots, qbinders, qphi)
  with
  | exception Not_original why -> Undecided why
  | roots, qbinders, qphi -> (
      (* one plain satisfiability question per call, under [Violation]'s
         budget: Z3's unsat-core interface did not honour its timeout on
         these questions (a 10 s budget was still running after 37 s on a
         17-variable weaver task), so the core is found by deletion instead:
         with every tracking literal of [on] asserted and the others free
         (free reads as "no equation", the restricted semantics) *)
      (* the candidate tree of the original problem a model gives (built in
         the forked copy, so it is plain data when it comes back) *)
      let cand_of model : Violation.cand_root =
        let value_of (x, s) =
          match LogicOld.model_find model (x, s) with
          | Some (Some t) -> Evaluator.eval_term t
          | _ -> default_value x s
        in
        let bmap bs =
          Map.Poly.of_alist_reduce ~f:(fun a _ -> a)
          @@ List.map bs ~f:(fun (x, x', s) -> (x, value_of (x', s)))
        in
        let rec cand n : Violation.cand =
          {
            cpred = n.spred.name;
            cvals = List.map n.svars ~f:value_of;
            binders = bmap n.sbinders;
            children = List.map n.skids ~f:cand;
          }
        in
        { qbinders = bmap qbinders; roots = List.map roots ~f:cand }
      in
      (* one question with every tracking literal of [on] asserted and the
         others free (free reads as "no equation", the restricted semantics).
         The core is found by deletion with such questions rather than through
         Z3's unsat-core interface, which did not honour its timeout here *)
      let ask on =
        let phi =
          Formula.and_of
          @@ (Formula.mk_neg qphi :: !pins)
          @ List.map on ~f:(fun x -> Formula.of_bool_var (track_var x))
        in
        Common.PhaseTime.with_phase "vr-shape-check" @@ fun () ->
        decide ~id phi ~on_sat:cand_of
      in
      let all_used = Hash_set.to_list used in
      (* [minimise core]: drop each variable whose equations are not needed
         for unsatisfiability; the result is 1-minimal when every question is
         decided (an undecided question keeps the variable) *)
      let minimise core =
        List.fold core ~init:core ~f:(fun kept x ->
            let trial =
              List.filter kept ~f:(fun y -> not (Ident.tvar_equal x y))
            in
            match ask trial with `Unsat -> trial | _ -> kept)
      in
      match ask all_used with
      | `Unsat ->
          let vars = minimise all_used in
          if List.is_empty vars then
            Undecided "the unsat core names no variable"
          else Spurious vars
      | `Sat c -> (
          match
            Common.PhaseTime.with_phase "vr-concrete-replay" (fun () ->
                Violation.replay ~source:"var-refine" original c)
          with
          | Ok v -> Real v
          | Error why -> Undecided ("the concrete tree did not replay: " ^ why))
      | `Undecided -> Undecided "the shaped unfolding was not decided in time")
