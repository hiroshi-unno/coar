(* Linear-time properties of a transition system in T2's format: the
   [(ltl ...)], [(buchi ...)] and [(automaton ...)] forms of a [-p ltsmucal]
   specification, reduced to a Buechi condition on a transition system that
   the Buechi modes' encoder ([-p ltsbuchi], [-p ltsexbuchi]) then states as
   muCLP, or to a parity condition on an automaton product, stated by
   [MuCLP.Util.parity_of_lts] (the same encoder with any number of
   priorities).  The program may also be C or LLVM IR, translated by
   llvm2lts ([problem_of_file]).

   [(buchi forall|exists (at l ...))] states that every run (some run) of
   the program visits one of the locations [l ...] infinitely often: the
   program itself is the transition system, with those locations as its
   Buechi set, exactly as a T2 file with a [BUCHI] line is under
   [-p ltsbuchi] ([-p ltsexbuchi]).

   [(ltl "phi")] states that every run of the program from an initial state
   satisfies the LTL formula [phi], each state of the run one letter (a step
   is one T2 transition; atoms are read in the state before the step).  Two
   reductions, both exact, chosen by [route]:
   - [Existential_negation]: a nondeterministic Buechi automaton of [!phi]
     (LTL3BA, as [-p cltl] builds it), the product of the program with it,
     and the question whether some run of the product visits an accepting
     state infinitely often.  The property holds iff that question is
     invalid, so the muCLP problem returned is the dual of the existential
     one.  Program and automaton choices are both existential, so a choice
     of the automaton may depend on the whole run: exact for any automaton
     (Vardi and Wolper's automata-theoretic model checking).
   - [Universal_deterministic]: a deterministic, complete parity automaton
     of [phi] (Spot's [ltl2tgba -D -P]), the product, and the question
     whether every run of the product satisfies the parity condition, with
     any number of priorities ([parity_product]).  Exact because the
     automaton's run on a word is unique, so fixing its choice from the past
     loses nothing; determinism and completeness are checked over the
     automaton's propositions, and an automaton that fails the check takes
     the existential route, with a line on standard error.
   The product's location [(l, q)] steps along a program transition
   [(l, c, l')] and an automaton edge [(q, g, q')] with the command
   [assume g; c] to [(l', q')]: the automaton reads the state before [c].
   [at(l)] in [g] is decided by the product location.

   Runs.  A location of the program without outgoing transitions steps to
   itself before the product is taken (a terminating run repeats its final
   state for ever); a state whose transitions are all disabled has no
   successor, so no run passes it.  A product location whose automaton
   state has no edge goes to a non-accepting sink: the automaton's run ends,
   which accepts nothing.

   Initial states.  [(init phi)], and a T2 [PRE] line, restrict the initial
   states and are no step: the first letter is the program's start
   location.  Every initial state must satisfy the property.

   The LTL syntax: [phi ::= phi -> phi | phi || phi | phi && phi |
   phi U phi | phi W phi | phi R phi | ! phi | G phi | F phi | X phi |
   [] phi | <> phi | ( phi ) | true | false | at(LOC) | t op t], [->]
   loosest and right-associative, then [||], [&&], the binary temporal
   operators (right-associative), the prefix operators tightest; [W] is the
   weak until ([p W q = (p U q) || G p]) and [R] the release.  Terms are
   T2's: integer constants, program variables, [+ - *] and unary minus;
   [op] is one of [< > <= >= = == !=]. *)
open Core
open Ast
open Ast.LogicOld
open CSyntax

let refuse fmt = Common.Refusal.refuse fmt

(* What the fixpoint backend is handed: a muCLP problem (a modal
   mu-calculus or CTL property), or a transition system with a Buechi set
   and the Buechi mode that states its question, whose muCLP problem is to
   be dualised when [dual] holds. *)
type t =
  | Muclp of MuCLP.Problem.t
  | Product of { lts : LTS.Problem.lts; mode : LTS.Problem.mode; dual : bool }
  | Parity of {
      lts : LTS.Problem.lts;
      priority : (string, int) Map.Poly.t;
      top : int;
    }
      (** the question whether every run of [lts] meets the min-even parity
          condition giving each location of [priority] its value and every
          other location [top]; [lts]'s Buechi field names the locations of
          [priority] *)

(* ------------------------------------------------------------------ *)
(* The LTL formula                                                       *)
(* ------------------------------------------------------------------ *)

(* [at(l)] is read as a nullary predicate variable [at__l]; the product
   replaces it by the truth of "the current location is l" *)
let at_prefix = "at__"
let at_atom l = Formula.mk_atom (Atom.mk_pvar_app (Ident.Pvar (at_prefix ^ l)) [] [])

type token = TNum of Z.t | TId of string | TOp of string | TLp | TRp

let keywords = [ "G"; "F"; "X"; "U"; "W"; "R"; "true"; "false"; "at" ]

let tokenize s =
  let n = String.length s in
  let is_id_start c = Char.is_alpha c || Char.equal c '_' in
  let is_id c = Char.is_alphanum c || Char.equal c '_' || Char.equal c '.' in
  let rec go i acc =
    if i >= n then List.rev acc
    else
      let c = s.[i] in
      let rest k = String.sub s ~pos:i ~len:(Int.min k (n - i)) in
      if Char.is_whitespace c then go (i + 1) acc
      else if Char.equal c '(' then go (i + 1) (TLp :: acc)
      else if Char.equal c ')' then go (i + 1) (TRp :: acc)
      else if String.equal (rest 3) "==>" then go (i + 3) (TOp "->" :: acc)
      else if
        List.mem ~equal:String.equal
          [ "&&"; "||"; "<="; ">="; "=="; "!="; "->"; "=>"; "[]"; "<>" ]
          (rest 2)
      then
        go (i + 2)
          (TOp (if String.equal (rest 2) "=>" then "->" else rest 2) :: acc)
      else if String.mem "<>=!+-*" c then go (i + 1) (TOp (String.of_char c) :: acc)
      else if Char.is_digit c then (
        let j = ref i in
        while !j < n && Char.is_digit s.[!j] do incr j done;
        go !j (TNum (Z.of_string (String.sub s ~pos:i ~len:(!j - i))) :: acc))
      else if is_id_start c then (
        let j = ref i in
        while !j < n && is_id s.[!j] do incr j done;
        go !j (TId (String.sub s ~pos:i ~len:(!j - i)) :: acc))
      else refuse "the LTL formula has the unexpected character %c at %d" c i
  in
  go 0 []

exception Backtrack

(* [ltl_of_string ~var ~loc s]: the LTL formula [s]; [var x] gives the term
   of program variable [x] (refusing an unknown one) and [loc l] checks that
   [l] is a location of the program *)
let ltl_of_string ~var ~loc s =
  let toks = Array.of_list (tokenize s) in
  let pos = ref 0 in
  let peek () = if !pos < Array.length toks then Some toks.(!pos) else None in
  let advance () = incr pos in
  let expect t =
    match peek () with
    | Some t' when Stdlib.( = ) t t' -> advance ()
    | _ -> raise Backtrack
  in
  let rec term () =
    let t = ref (factor ()) in
    let go_on = ref true in
    while !go_on do
      match peek () with
      | Some (TOp "+") ->
          advance ();
          t := T_int.mk_add !t (factor ())
      | Some (TOp "-") ->
          advance ();
          t := T_int.mk_sub !t (factor ())
      | _ -> go_on := false
    done;
    !t
  and factor () =
    let t = ref (unary ()) in
    let go_on = ref true in
    while !go_on do
      match peek () with
      | Some (TOp "*") ->
          advance ();
          t := T_int.mk_mul !t (unary ())
      | _ -> go_on := false
    done;
    !t
  and unary () =
    match peek () with
    | Some (TOp "-") ->
        advance ();
        T_int.mk_neg (unary ())
    | Some (TNum n) ->
        advance ();
        T_int.mk_int n
    | Some (TId x) when not (List.mem ~equal:String.equal keywords x) ->
        advance ();
        var x
    | Some TLp ->
        advance ();
        let t = term () in
        expect TRp;
        t
    | _ -> raise Backtrack
  in
  let atom () =
    let t1 = term () in
    let op =
      match peek () with
      | Some (TOp (("<" | ">" | "<=" | ">=" | "=" | "==" | "!=") as op)) ->
          advance ();
          op
      | _ -> raise Backtrack
    in
    let t2 = term () in
    Formula.mk_atom
    @@
    match op with
    | "<" -> T_int.mk_lt t1 t2
    | ">" -> T_int.mk_gt t1 t2
    | "<=" -> T_int.mk_leq t1 t2
    | ">=" -> T_int.mk_geq t1 t2
    | "!=" -> T_bool.mk_neq t1 t2
    | _ -> T_bool.mk_eq t1 t2
  in
  let rec impl () =
    let f = disj () in
    match peek () with
    | Some (TOp "->") ->
        advance ();
        Ltl.mk_or (Ltl.mk_neg f) (impl ())
    | _ -> f
  and disj () =
    let f = ref (conj ()) in
    while Stdlib.( = ) (peek ()) (Some (TOp "||")) do
      advance ();
      f := Ltl.mk_or !f (conj ())
    done;
    !f
  and conj () =
    let f = ref (until ()) in
    while Stdlib.( = ) (peek ()) (Some (TOp "&&")) do
      advance ();
      f := Ltl.mk_and !f (until ())
    done;
    !f
  and until () =
    let f = prefix () in
    match peek () with
    | Some (TId "U") ->
        advance ();
        Ltl.mk_u f (until ())
    | Some (TId "W") ->
        advance ();
        Ltl.mk_wu f (until ())
    | Some (TId "R") ->
        advance ();
        Ltl.mk_r f (until ())
    | _ -> f
  and paren () =
    expect TLp;
    let f = impl () in
    expect TRp;
    f
  and prefix () =
    match peek () with
    | Some (TOp "!") ->
        advance ();
        Ltl.mk_neg (prefix ())
    | Some (TId "G") | Some (TOp "[]") ->
        advance ();
        Ltl.mk_g (prefix ())
    | Some (TId "F") | Some (TOp "<>") ->
        advance ();
        Ltl.mk_f (prefix ())
    | Some (TId "X") ->
        advance ();
        Ltl.mk_x (prefix ())
    | Some (TId "true") ->
        advance ();
        Ltl.mk_p (Formula.mk_true ())
    | Some (TId "false") ->
        advance ();
        Ltl.mk_p (Formula.mk_false ())
    | Some (TId "at") -> (
        advance ();
        expect TLp;
        match peek () with
        | Some (TNum n) ->
            advance ();
            expect TRp;
            Ltl.mk_p (at_atom (loc (Z.to_string n)))
        | Some (TId l) ->
            advance ();
            expect TRp;
            Ltl.mk_p (at_atom (loc l))
        | _ -> raise Backtrack)
    | _ -> (
        (* an atom, or a parenthesised formula: an atom is tried first, as
           its left term may itself begin with a parenthesis *)
        let start = !pos in
        try Ltl.mk_p (atom ())
        with Backtrack ->
          pos := start;
          paren ())
  in
  let f = try impl () with Backtrack -> refuse "cannot read the LTL formula %s" s in
  if !pos <> Array.length toks then
    refuse "cannot read the LTL formula %s: unexpected text after token %d" s
      !pos;
  f

(* ------------------------------------------------------------------ *)
(* Products                                                              *)
(* ------------------------------------------------------------------ *)

(* [g] at a location [l] of the program: every [at__l'] replaced by the
   truth of [l = l'].  Ensures: no [at__] predicate variable is left. *)
let at_location l g =
  let psub =
    Map.Poly.of_alist_exn
    @@ List.filter_map (Set.to_list (Formula.pvs_of g)) ~f:(fun pv ->
           let name = Ident.name_of_pvar pv in
           match String.chop_prefix name ~prefix:at_prefix with
           | Some l' -> Some (pv, ([], Formula.mk_bool (String.equal l l')))
           | None -> None)
  in
  Evaluator.simplify (Formula.subst_preds psub g)

(* [prepare ~init lts]: the program with its [PRE] start folded into the
   initial condition, and a [Skip] self-loop at every location without
   outgoing transitions.  T2's reader states a [PRE] line as a fresh start
   location [__preN] with one transition [assume pre] into the start; that
   location, and an [(init ...)], restrict the initial states and are no
   step of a run.  Returns the start, the initial condition and the
   transitions. *)
let prepare ~init ((start, _, _, _, trans, _) : LTS.Problem.lts) =
  let start =
    match start with
    | Some s -> s
    | None -> refuse "the program has no START location"
  in
  let start, init, trans =
    match
      ( String.is_prefix start ~prefix:"__pre",
        List.filter trans ~f:(fun (s, _, _) -> String.equal s start),
        List.exists trans ~f:(fun (_, _, d) -> String.equal d start) )
    with
    | true, [ ((_, LTS.Problem.Assume pre, s0) as t) ], false ->
        ( s0,
          Formula.mk_and init pre,
          List.filter trans ~f:(fun t' -> not (phys_equal t t')) )
    | _ -> (start, init, trans)
  in
  let sources = String.Set.of_list (List.map trans ~f:(fun (s, _, _) -> s)) in
  let dead =
    Set.to_list
    @@ Set.filter
         (String.Set.of_list (start :: List.map trans ~f:(fun (_, _, d) -> d)))
         ~f:(Fn.non (Set.mem sources))
  in
  (start, init, trans @ List.map dead ~f:(fun l -> (l, LTS.Problem.Skip, l)))

let product_init = "__ltl_init"
let product_sink = "__ltl_sink"
let ploc l q = sprintf "%s__q%d" l q

(* [product ~types ~start ~init ~trans ~q0 ~edges ~accepting]: the product of
   the program (start [start], initial condition [init], transitions
   [trans], every location with a transition) with an automaton (initial
   state [q0], [edges q] the guarded successors of [q], [accepting q] its
   acceptance), restricted to the locations reachable from [(start, q0)]
   along transitions whose guard is not false at its location.  The start
   is a fresh location [__ltl_init] with the one transition [assume init]
   into [(start, q0)]; a location whose automaton state has no edge steps to
   a non-accepting sink [__ltl_sink] that loops.  The Buechi set is the
   reachable [(l, q)] with [accepting q].  Also returns the reachable
   pairs [(l, q)]. *)
let product ~types ~start ~init ~trans ~q0 ~edges ~accepting :
    LTS.Problem.lts * (string * int) list =
  let out =
    List.fold trans ~init:String.Map.empty ~f:(fun m (s, c, d) ->
        Map.add_multi m ~key:s ~data:(c, d))
    |> Map.map ~f:List.rev
  in
  let seen = Hash_set.Poly.create () in
  let result = ref [] in
  let sink_used = ref false in
  let queue = Queue.create () in
  let visit lq =
    if not (Hash_set.mem seen lq) then (
      Hash_set.add seen lq;
      Queue.enqueue queue lq)
  in
  visit (start, q0);
  while not (Queue.is_empty queue) do
    let l, q = Queue.dequeue_exn queue in
    let src = ploc l q in
    match edges q with
    | [] ->
        sink_used := true;
        result := (src, LTS.Problem.Skip, product_sink) :: !result
    | es ->
        List.iter (Option.value ~default:[] (Map.find out l)) ~f:(fun (c, l') ->
            List.iter es ~f:(fun (g, q') ->
                let g = at_location l g in
                if not (Formula.is_false g) then (
                  visit (l', q');
                  let c =
                    if Formula.is_true g then c
                    else LTS.Problem.seq [ LTS.Problem.Assume g; c ]
                  in
                  result := (src, c, ploc l' q') :: !result)))
  done;
  let trans =
    ((product_init, LTS.Problem.Assume init, ploc start q0) :: List.rev !result)
    @
    if !sink_used then [ (product_sink, LTS.Problem.Skip, product_sink) ]
    else []
  in
  let buchi =
    List.filter_map (Hash_set.to_list seen) ~f:(fun (l, q) ->
        if accepting q then Some (ploc l q) else None)
    |> List.sort ~compare:String.compare
  in
  ( (Some product_init, types, None, None, trans, Some buchi),
    Hash_set.to_list seen )

(* [abstract ltl]: [ltl] with each distinct atom (an arithmetic formula or an
   [at__l]) replaced by a proposition [p1], [p2], ..., and the list of the
   propositions with their atoms *)
let abstract ltl =
  let props = ref [] in
  let prop phi =
    match List.find !props ~f:(fun (_, phi') -> Stdlib.( = ) phi phi') with
    | Some (p, _) -> p
    | None ->
        let p = sprintf "p%d" (List.length !props + 1) in
        props := !props @ [ (p, phi) ];
        p
  in
  let rec go = function
    | Ltl.F a -> sprintf "F(%s)" (go a)
    | Ltl.G a -> sprintf "G(%s)" (go a)
    | Ltl.X a -> sprintf "X(%s)" (go a)
    | Ltl.NEG a -> sprintf "!(%s)" (go a)
    | Ltl.U (a, b) -> sprintf "(%s) U (%s)" (go a) (go b)
    | Ltl.AND (a, b) -> sprintf "(%s) && (%s)" (go a) (go b)
    | Ltl.OR (a, b) -> sprintf "(%s) || (%s)" (go a) (go b)
    | Ltl.P phi ->
        if Formula.is_true phi then "true"
        else if Formula.is_false phi then "false"
        else prop phi
  in
  let s = go ltl in
  (s, !props)

(* [formula_of_label aps l]: the label [l] over the propositions, the
   [i]-th of which stands for the formula [aps.(i)] *)
let formula_of_label aps l =
  let rec go = function
    | OmegaAutomata.Dpa.True -> Formula.mk_true ()
    | OmegaAutomata.Dpa.False -> Formula.mk_false ()
    | OmegaAutomata.Dpa.Ap i ->
        if i < 0 || i >= Array.length aps then
          refuse "the automaton names the proposition %d, which it does not declare" i
        else aps.(i)
    | OmegaAutomata.Dpa.Not l -> Formula.mk_neg (go l)
    | OmegaAutomata.Dpa.And (a, b) -> Formula.mk_and (go a) (go b)
    | OmegaAutomata.Dpa.Or (a, b) -> Formula.mk_or (go a) (go b)
  in
  Evaluator.simplify (go l)

(* [parity_product ~types ~start ~init ~trans ~aps ~shift d]: the question
   whether every run of the product of the program with the parity
   automaton [d] (its propositions standing for the formulas [aps]) meets
   the parity condition of [d] with every priority raised by [shift].
   - [shift = 0], [d] deterministic and complete: every run of the program
     is accepted by [d] (its run on a word is unique).
   - [shift = 1], [d] any parity automaton: no run of the program is
     accepted by [d]: a run of [d] accepts iff its least recurring priority
     is even, so raising each priority by one accepts exactly the runs of
     [d] that do not, and every product run must be such a run.  The
     non-accepting sink of [product] (where [d] has no edge, so [d]'s run
     ends) is then at priority 0: every run reaching it is fine.
   The fresh start is visited once and gets the greatest priority.
   An automaton state [q] from which every state reachable along an edge
   whose label is not [False] has an even priority (after [shift]) accepts
   every word from [q] on: every run of the product that reaches a location
   [(l, q)] is accepted, whatever the program does from there.  Such a state
   is given no edge, so the copy of the program behind [q] is not built.
   The location [(l, q)] is then left without outgoing transitions, and the
   parity encoding reads a location without transitions as [true] (no run
   passes it).  The sink of [product] is dropped here for the same reason,
   since every run reaching it is fine at either [shift]: routing [(l, q)]
   to a sink that loops at priority 0 is the same predicate, but it reached
   the solver as a nullary greatest fixpoint [sink = sink] that the muCLP
   optimiser does not reduce to [true], and the solver then searched for
   1,981 ranking candidates on a file that the unpruned product answers
   with one.  Exact, since the state predicate of [(l, q)] is [true] either
   way (a program state at [l] with no enabled transition has no run, which
   is [true] too).  It removes the part of the product that the existential
   route's automaton of the negation never builds: once [F p] is met, the
   deterministic automaton's accepting sink would span a second copy of the
   program whose predicate the solver then had to find.
   The pruning and the dropped sink are done only when [reduce] holds;
   otherwise every state gets its edges and the sink, when used, is kept
   with its self-loop at priority 0.  Both give the same question, so
   [reduce] moves only which answers a budget reaches; it is
   [LTS.Problem.automaton]'s [frozen_location_invariants], whose comment
   says why one field sets it. *)
let parity_product ~reduce ~types ~start ~init ~trans ~aps ~shift
    (d : OmegaAutomata.Dpa.t) =
  let accept_all =
    let succ q =
      List.filter_map d.OmegaAutomata.Dpa.edges.(q) ~f:(fun (l, q') ->
          match l with OmegaAutomata.Dpa.False -> None | _ -> Some q')
    in
    if not reduce then Array.create ~len:d.OmegaAutomata.Dpa.states false
    else
      Array.init d.OmegaAutomata.Dpa.states ~f:(fun q ->
          let seen = Hash_set.Poly.create () in
          let rec all_even q =
            Hash_set.mem seen q
            || (Hash_set.add seen q;
                (d.OmegaAutomata.Dpa.priority.(q) + shift) % 2 = 0
                && List.for_all (succ q) ~f:all_even)
          in
          all_even q)
  in
  if Array.exists accept_all ~f:Fn.id then
    Common.PhaseTime.event "ltl-accept-all-pruned";
  let edges q =
    if accept_all.(q) then []
    else
      List.map d.OmegaAutomata.Dpa.edges.(q) ~f:(fun (l, q') ->
          (formula_of_label aps l, q'))
  in
  let prio q = d.OmegaAutomata.Dpa.priority.(q) + shift in
  let (s, ty, e, c, trans, _), seen =
    product ~types ~start ~init ~trans ~q0:d.OmegaAutomata.Dpa.initial ~edges
      ~accepting:(fun _ -> false)
  in
  let sink_used =
    List.exists trans ~f:(fun (_, _, d) -> String.equal d product_sink)
  in
  let trans =
    if not reduce then trans
    else
      List.filter trans ~f:(fun (s, _, d) ->
          not (String.equal s product_sink || String.equal d product_sink))
  in
  let assigned =
    List.map seen ~f:(fun (l, q) -> (ploc l q, prio q))
    @ if sink_used && not reduce then [ (product_sink, 0) ] else []
  in
  let top = List.fold assigned ~init:0 ~f:(fun m (_, p) -> Int.max m p) in
  let priority =
    Map.Poly.of_alist_exn (List.filter assigned ~f:(fun (_, p) -> p < top))
  in
  let lts =
    (s, ty, e, c, trans, Some (List.sort ~compare:String.compare (Map.Poly.keys priority)))
  in
  Parity { lts; priority; top }

(* [dpa_of ~print ltl]: Spot's deterministic complete parity automaton of
   [ltl] with the formulas its propositions stand for, or [None] when Spot
   refuses *)
let dpa_of ~print ltl =
  let s, props = abstract (Ltl.simplify ltl) in
  print @@ lazy (sprintf "[ltl for Spot] %s" s);
  try
    let dpa = OmegaAutomata.Dpa.of_ltl s in
    let atom_of name =
      match List.Assoc.find props ~equal:String.equal name with
      | Some phi -> phi
      | None -> refuse "Spot's automaton names an unknown proposition %s" name
    in
    Some (dpa, Array.of_list (List.map dpa.OmegaAutomata.Dpa.aps ~f:atom_of))
  with OmegaAutomata.Dpa.Refused r ->
    prerr_endline
      ("ltsmucal: Spot gave no deterministic parity automaton (" ^ r
     ^ "); taking the existential route");
    None

(* [written_of_command c]: the variables [c] may change: every [Subst] target
   whose right-hand side is not the variable itself *)
let rec written_of_command = function
  | LTS.Problem.Skip | LTS.Problem.Assume _ -> Set.Poly.empty
  | LTS.Problem.Subst ((x, _), t) ->
      if Term.is_var t && Ident.tvar_equal (fst (fst (Term.let_var t))) x then
        Set.Poly.empty
      else Set.Poly.singleton x
  | LTS.Problem.Seq (c1, c2) | LTS.Problem.Choice (c1, c2) ->
      Set.union (written_of_command c1) (written_of_command c2)

(* [fix_frozen_atoms ~init ~trans ltl]: [ltl] with each atom that mentions
   only variables no transition of [trans] changes, and whose truth [init]
   decides, replaced by that truth.  Exact for the question every [(ltl
   ...)] route asks (every run from a state satisfying [init]): such a
   variable keeps its initial value in every state of every run, so the atom
   has the same truth in every letter of every run, and that truth is the
   one [init] forces.  Atoms naming a location ([at(l)]) are left alone.
   The validity questions are quantifier-free and asked only of atoms whose
   variables are all unchanged.  Why: LTL-VerP's properties name an input
   that a program never changes (lcm1's [a], with [a >= 1] initially) in
   [G(F(a >= 0))] or [G(a >= 0)]; the automaton then carries a component the
   initial condition already excludes, and the deterministic automaton's
   product kept a copy of the program behind it whose predicate the solver
   did not find within 600 s, while the formula is true (or reduces to its
   other conjunct) once the atom is fixed.
   Also returns the facts it used: each fixed atom, or its negation when
   [init] forces it false.  Each holds in every state of every run, for the
   same reason. *)
let fix_frozen_atoms ~init ~trans ltl =
  let written =
    Set.Poly.union_list
      (List.map trans ~f:(fun (_, c, _) -> written_of_command c))
  in
  let fenv = LogicOld.get_fenv () in
  let facts = ref [] in
  let fix phi =
    let tvs = Formula.tvs_of phi in
    if
      Set.is_empty tvs
      || (not (Set.is_empty (Formula.pvs_of phi)))
      || Set.exists tvs ~f:(Set.mem written)
    then phi
    else if Z3Smt.Z3interface.is_valid ~id:None fenv (Formula.mk_imply init phi)
    then (
      facts := phi :: !facts;
      Formula.mk_true ())
    else if
      Z3Smt.Z3interface.is_valid ~id:None fenv
        (Formula.mk_imply init (Formula.mk_neg phi))
    then (
      facts := Formula.mk_neg phi :: !facts;
      Formula.mk_false ())
    else phi
  in
  let rec go = function
    | Ltl.P phi -> Ltl.P (fix phi)
    | Ltl.F a -> Ltl.F (go a)
    | Ltl.G a -> Ltl.G (go a)
    | Ltl.X a -> Ltl.X (go a)
    | Ltl.NEG a -> Ltl.NEG (go a)
    | Ltl.U (a, b) -> Ltl.U (go a, go b)
    | Ltl.AND (a, b) -> Ltl.AND (go a, go b)
    | Ltl.OR (a, b) -> Ltl.OR (go a, go b)
  in
  let ltl' = go ltl in
  if not (List.is_empty !facts) then
    Common.PhaseTime.event "ltl-frozen-atom-fixed";
  (ltl', List.rev !facts)

(* [assume_frozen_facts facts trans]: [trans] with each transition guarded
   by [facts] first, when there are any.  Requires: every formula of [facts]
   holds in every state of every run from the initial condition (the facts
   of [fix_frozen_atoms]).  Exact for the same question, since a guard that
   holds in every reachable state removes no step of a run.  Why: before an
   atom over a frozen variable is fixed, the automaton's edges carried it
   into every guard of the product, and the solver used it there (LTL-VerP's
   mannadiv, where the loop's guard bounded the never-written [x1]: answered
   in a second with it, not within 60 s once the fixed atom took it away);
   this keeps that fact where it was without the automaton component. *)
let assume_frozen_facts facts trans =
  if List.is_empty facts then trans
  else
    let g = Formula.and_of facts in
    List.map trans ~f:(fun (s, c, d) ->
        (s, LTS.Problem.seq [ LTS.Problem.Assume g; c ], d))

(* [frozen_location_invariants ~start ~types trans]: [trans] with each
   transition [(l, c, d)] guarded first by the atoms of [inv l] that [c]
   does not already assume on every path, where [inv l] is a set of atoms
   that hold in every reachable state at [l].  Also returns the number of
   atoms added.
   The atoms: a conjunct of some [Assume] of [trans] that mentions at least
   one variable, no predicate variable, and only frozen variables -- the
   variables of [types] or of [trans] that no transition writes
   ([written_of_command]; a T2 file states [types] only in its TYPE lines,
   so most give none),
   less any nondeterministic value ([LTS.Problem.nondet_prefix]), which is
   fresh at every step and so holds no fact from one step to the next.
   [inv] is the greatest solution, over the reachable locations, of
     inv start = {}
     inv l     = /\ over the transitions (s, c, l) with s reachable of
                 inv s u must c
   where [must c] is the set of atoms [c] assumes on every path through it:
   [must (Assume phi)] its atom conjuncts, [must (Seq (a, b))] = [must a] u
   [must b], [must (Choice (a, b))] = [must a] n [must b], [must Skip] =
   [must (Subst _)] = {}.  It is computed by iteration from "every atom"
   (an absent entry) at every location but [start], decreasing; a location
   no transition from a reachable one enters keeps the absent entry and its
   transitions are left alone, and [start] gets {} even when transitions
   enter it, because the initial condition is not consulted.
   Exactness.  Requires: [start] is the location of every initial state.
   Claim: every reachable state at [l] satisfies every atom of [inv l], by
   induction on the length of the run.  An initial state is at [start],
   where [inv start] = {}.  A step [(s, v) -c-> (l, v')] from a reachable
   state: [s] is reachable, so the entry of [s] is present and [v]
   satisfies [inv s] (induction); [v'] agrees with [v] on every frozen
   variable (no command writes one), so the atoms of [inv s] still hold;
   and every atom of [must c] was assumed at some intermediate state of the
   step, which also agrees with [v'] on the frozen variables, so it holds
   at [v'].  Hence [v'] satisfies [inv s] u [must c], which contains
   [inv l].  So the added guard holds whenever the transition is taken from
   a reachable state, and the product's runs are the same runs: no step is
   removed, none is added (the guard only conjoins), and the verdict of
   every [(ltl ...)] route is unchanged.  This is [assume_frozen_facts]'s
   argument, with a fact per location in place of one for every state.
   Why: an invariant a location owes to the guard of the edge that enters
   it is otherwise in no clause of the product's loop at that location, and
   the termination encoding's ranking search then sees the loop without it.
   LTL-VerP's PastaA9 enters location 9 only through [assume(y >= 1)], and
   its loop there ([x >= z], [z := y + z], [y] never written) has a linear
   ranking function ([x - z]) only under [y >= 1]; without the atom the
   loop's region had no linear ranking and the solver did not answer within
   600 s, with it (stated by hand in the program) it answered at once. *)
let frozen_location_invariants ~start ~types trans =
  let written =
    Set.Poly.union_list
      (List.map trans ~f:(fun (_, c, _) -> written_of_command c))
  in
  let frozen =
    Set.filter
      (Set.union
         (Set.Poly.of_list (List.map types ~f:fst))
         (Set.Poly.union_list
            (List.map trans ~f:(fun (_, c, _) -> LTS.Problem.tvs_of_command c))))
      ~f:(fun x ->
        not
          (Set.mem written x
          || String.is_prefix (Ident.name_of_tvar x)
               ~prefix:LTS.Problem.nondet_prefix))
  in
  let is_atom phi =
    let tvs = Formula.tvs_of phi in
    (not (Set.is_empty tvs))
    && Set.is_empty (Formula.pvs_of phi)
    && Set.for_all tvs ~f:(Set.mem frozen)
  in
  let rec must = function
    | LTS.Problem.Skip | LTS.Problem.Subst _ -> Set.Poly.empty
    | LTS.Problem.Assume phi -> Set.filter (Formula.conjuncts_of phi) ~f:is_atom
    | LTS.Problem.Seq (c1, c2) -> Set.union (must c1) (must c2)
    | LTS.Problem.Choice (c1, c2) -> Set.inter (must c1) (must c2)
  in
  if Set.is_empty frozen then (trans, 0)
  else
    let trans = List.map trans ~f:(fun (s, c, d) -> (s, c, d, must c)) in
    (* [None] is "every atom": no reachable state found at that location *)
    let inv = String.Table.create () in
    Hashtbl.set inv ~key:start ~data:Set.Poly.empty;
    let changed = ref true in
    while !changed do
      changed := false;
      let incoming = String.Table.create () in
      List.iter trans ~f:(fun (s, _, d, m) ->
          if not (String.equal d start) then
            match Hashtbl.find inv s with
            | None -> ()
            | Some a ->
                let a = Set.union a m in
                Hashtbl.update incoming d ~f:(function
                  | None -> a
                  | Some b -> Set.inter a b));
      Hashtbl.iteri incoming ~f:(fun ~key ~data ->
          match Hashtbl.find inv key with
          | Some old when Set.equal old data -> ()
          | _ ->
              Hashtbl.set inv ~key ~data;
              changed := true)
    done;
    let added = ref 0 in
    let trans =
      List.map trans ~f:(fun (s, c, d, m) ->
          match Hashtbl.find inv s with
          | None -> (s, c, d)
          | Some a ->
              let extra = Set.diff a m in
              if Set.is_empty extra then (s, c, d)
              else (
                added := !added + Set.length extra;
                ( s,
                  LTS.Problem.seq
                    [ LTS.Problem.Assume (Formula.and_of (Set.to_list extra)); c ],
                  d )))
    in
    (trans, !added)

(* [ltl_problem ~print ~route ?frozen_invariants ctx phi]: the reduction of
   the module header.  [frozen_invariants] (default false) runs, before the
   product, [fix_frozen_atoms], [assume_frozen_facts] and
   [frozen_location_invariants], in that order, and prunes the parity
   product ([parity_product ~reduce]); without it the formula and the
   transitions reach the product as read.  Each step is exact, so the flag
   moves only which answers a budget reaches. *)
let ltl_problem ~print ~route ?(frozen_invariants = false)
    (ctx : MuCLP.LtsMuCal.context) ltl =
  let lts0 = ctx.MuCLP.LtsMuCal.lts in
  let _, types, _, _, _, _ = lts0 in
  let start, init, trans = prepare ~init:ctx.MuCLP.LtsMuCal.init lts0 in
  let ltl, trans =
    if not frozen_invariants then (ltl, trans)
    else
      let ltl, facts = fix_frozen_atoms ~init ~trans ltl in
      let trans = assume_frozen_facts facts trans in
      let trans, added = frozen_location_invariants ~start ~types trans in
      (* one event per added atom, and one "-none" event when the pass ran
         and added nothing, so that a run's report shows the field was read *)
      if added = 0 then
        Common.PhaseTime.event "ltl-frozen-location-invariant-none"
      else
        for _ = 1 to added do
          Common.PhaseTime.event "ltl-frozen-location-invariant"
        done;
      print
      @@ lazy
           (sprintf "ltsmucal: %d frozen location invariant atoms added" added);
      (ltl, trans)
  in
  let existential () =
    let ba = LogicConverter.ba_of_ltl ~print (Ltl.simplify_neg ltl) in
    let _states, q0, finals, transition = BuchiAutomaton.let_ba ba in
    let edges q =
      List.map transition.(q) ~f:(fun (q', g) -> (g, q'))
    in
    let lts, _ =
      product ~types ~start ~init ~trans ~q0 ~edges ~accepting:(Set.mem finals)
    in
    print
    @@ lazy
         (sprintf "ltsmucal: existential product, %d transitions"
            (let _, _, _, _, t, _ = lts in
             List.length t));
    Product { lts; mode = LTS.Problem.ExBuchi; dual = true }
  in
  match route with
  | LTS.Problem.Existential_negation -> existential ()
  | LTS.Problem.Universal_deterministic -> (
      match dpa_of ~print ltl with
      | None -> existential ()
      | Some (dpa, aps) -> (
          (* Spot promises a deterministic complete automaton; it is
             checked over the propositions, since the product is exact only
             then *)
          match OmegaAutomata.Hoa.deterministic_complete dpa with
          | `Yes ->
              parity_product ~reduce:frozen_invariants ~types ~start ~init
                ~trans ~aps ~shift:0 dpa
          | _ ->
              prerr_endline
                "ltsmucal: Spot's parity automaton is not deterministic and \
                 complete over its propositions; taking the existential route";
              existential ()))

(* [check_linear ~what semantics]: refuses a [temporal_semantics] value the
   automaton routes cannot state.  They read a run as the Buechi modes do: a
   blocked state has no successor and the property is read at START of every
   initial state; a location without outgoing transitions steps to itself
   ([terminating = Stutter]), or, on the (buchi ...) route only, ends no run
   ([No_run], the Buechi modes' conversion reads it). *)
let check_linear ~what (sem : LTS.TemporalSemantics.t) =
  let module T = LTS.TemporalSemantics in
  let mode = "ltsmucal " ^ what in
  T.check ~mode:"ltsmucal" sem;
  T.refuse_unless ~mode ~field:"blocked"
    ~value:(T.Blocked.to_string (Option.value sem.blocked ~default:T.Blocked.No_run))
    (Option.value_map sem.blocked ~default:true ~f:(T.Blocked.equal T.Blocked.No_run));
  T.refuse_unless ~mode ~field:"initial_location"
    ~value:(T.Initial_location.to_string sem.initial_location)
    (T.Initial_location.equal sem.initial_location T.Initial_location.Start);
  T.refuse_unless ~mode ~field:"initial_quantifier"
    ~value:(T.Initial_quantifier.to_string sem.initial_quantifier)
    (T.Initial_quantifier.equal sem.initial_quantifier
       T.Initial_quantifier.Every_initial_state);
  T.refuse_unless ~mode ~field:"terminating"
    ~value:(T.Terminating.to_string sem.terminating)
    (match sem.terminating with
    | T.Terminating.Stutter -> true
    | T.Terminating.No_run -> String.equal what "(buchi ...)"
    | T.Terminating.Final_state_false -> false)

(* [readers ~what ctx]: the readers of a program variable and a location
   that the LTL grammar is given; each refuses a name the program does not
   have, saying that [what] named it *)
let readers ~what (ctx : MuCLP.LtsMuCal.context) =
  let var x =
    match Map.Poly.find ctx.MuCLP.LtsMuCal.uni_senv (Ident.Tvar x) with
    | Some sort -> Term.mk_var (Ident.Tvar x) sort
    | None ->
        refuse "%s names %s, which is not a variable of the program" what x
  in
  let loc l =
    let l = MuCLP.LtsMuCal.norm_loc l in
    if Set.mem ctx.MuCLP.LtsMuCal.locs l then l
    else refuse "%s names the location %s, which the program does not have" what l
  in
  (var, loc)

(* [state_formula_of ~var ~loc s]: [s] in the LTL grammar, refused unless it
   has no temporal operator, as the formula it denotes in one state *)
let state_formula_of ~var ~loc s =
  let rec go = function
    | Ltl.P phi -> phi
    | Ltl.NEG a -> Formula.mk_neg (go a)
    | Ltl.AND (a, b) -> Formula.mk_and (go a) (go b)
    | Ltl.OR (a, b) -> Formula.mk_or (go a) (go b)
    | _ ->
        refuse "the automaton's proposition %S has a temporal operator" s
  in
  go (ltl_of_string ~var ~loc s)

(* [automaton_problem ~print ~route ~var ~loc ctx file kind]: the question
   of an [(automaton "file.hoa" rejects|accepts)] property.  Each
   proposition of the automaton is named by a state formula in the LTL
   grammar ([x >= 0], [at(l)], ...), read by [var] and [loc]; a letter is a
   state of the run, read before each step, as for [(ltl ...)].
   - [rejects]: the automaton accepts the runs that violate the property;
     any automaton, deterministic or not.  The property holds iff no run of
     the program is accepted: [parity_product ~shift:1].
   - [accepts]: the automaton accepts the runs that satisfy the property.
     Deterministic (checked over the propositions): the product with it,
     completed by a rejecting sink if some valuation has no edge, under
     [parity_product ~shift:0] whichever the route, since complementing a
     deterministic parity automaton (every priority raised by one) and
     asking that no run is accepted is the same system.  Nondeterministic:
     [Universal_deterministic] determinises it ([autfilt -D -C]) and
     [Existential_negation] complements it ([autfilt --complement]) and
     takes the [rejects] question.
   The acceptance condition is read natively when it is a parity condition
   over its sets (Buechi, co-Buechi, parity; [OmegaAutomata.Hoa.to_parity]),
   otherwise converted to parity by [autfilt]; every use of [autfilt] says
   so on standard error.  Requires Spot's [autfilt] only for those
   conversions.  [frozen_invariants] (default false) prunes the parity
   product ([parity_product ~reduce]); the frozen-variable rewrites of
   [ltl_problem] are not applied here. *)
let automaton_problem ~print ~route ?(frozen_invariants = false) ~var ~loc
    (ctx : MuCLP.LtsMuCal.context) file kind =
  let lts0 = ctx.MuCLP.LtsMuCal.lts in
  let _, types, _, _, _, _ = lts0 in
  let start, init, trans = prepare ~init:ctx.MuCLP.LtsMuCal.init lts0 in
  try
    let text =
      try In_channel.read_all file
      with exn_ when not (Common.Timer.is_async exn_) ->
        refuse "cannot read the automaton %s: %s" file (Exn.to_string exn_)
    in
    let via_autfilt why args =
      prerr_endline
        (sprintf "ltsmucal: %s; converting %s with autfilt %s" why file
           (String.concat ~sep:" " args));
      match OmegaAutomata.Hoa.(to_parity (autfilt args file)) with
      | Some d -> d
      | None -> refuse "autfilt's automaton of %s has no parity condition" file
    in
    let parity_args = [ "--parity=min even" ] in
    let parity_of h =
      match OmegaAutomata.Hoa.to_parity h with
      | Some d -> d
      | None -> via_autfilt "the acceptance condition is not a parity condition" parity_args
    in
    let product ~shift (d : OmegaAutomata.Dpa.t) =
      let aps =
        Array.of_list (List.map d.OmegaAutomata.Dpa.aps ~f:(state_formula_of ~var ~loc))
      in
      print
      @@ lazy
           (sprintf "ltsmucal: automaton %s, %d states, priorities %s, shift %d" file
              d.OmegaAutomata.Dpa.states
              (String.concat ~sep:","
                 (List.map ~f:string_of_int
                    (List.dedup_and_sort ~compare:Int.compare
                       (Array.to_list d.OmegaAutomata.Dpa.priority))))
              shift);
      parity_product ~reduce:frozen_invariants ~types ~start ~init ~trans ~aps
        ~shift d
    in
    let h = OmegaAutomata.Hoa.of_string text in
    match kind with
    | `Rejects -> product ~shift:1 (parity_of h)
    | `Accepts -> (
        let d = parity_of h in
        match OmegaAutomata.Hoa.deterministic_complete d with
        | `Yes -> product ~shift:0 d
        | `Incomplete _ -> product ~shift:0 (OmegaAutomata.Hoa.complete d)
        | `Nondeterministic _ | `Too_many_propositions _ -> (
            match route with
            | LTS.Problem.Universal_deterministic -> (
                let d =
                  via_autfilt "the automaton is not deterministic"
                    ([ "-D"; "-C" ] @ parity_args)
                in
                match OmegaAutomata.Hoa.deterministic_complete d with
                | `Yes -> product ~shift:0 d
                | _ -> refuse "autfilt gave no deterministic complete automaton of %s" file)
            | LTS.Problem.Existential_negation ->
                product ~shift:1
                  (via_autfilt "the automaton is not deterministic"
                     ([ "--complement" ] @ parity_args))))
  with OmegaAutomata.Dpa.Refused r -> refuse "the automaton %s: %s" file r

(* the file extensions of a program in C or LLVM IR, which [translate]
   reads *)
let translated_extensions = [ "c"; "i"; "ll"; "bc" ]

(* llvm2lts's location for an execution whose [__VERIFIER_assume] failed,
   under its termination translation: a move there, then a self-loop *)
let llvm2lts_diverge = "diverge"

(* [of_c_program lts]: llvm2lts's translation [lts] of a C program, read as
   [-p cltl] reads a C program's runs, with the initial condition it adds.
   - A failed [__VERIFIER_assume] blocks the execution (no run): every
     transition into [diverge], and its self-loop, is removed.  Returning
     from [main], [abort], [exit] and a failed assertion move to llvm2lts's
     [end], a location with no transition, which the linear-time forms read
     as stuttering.
   - The first letter is the state after the leading initialisations: while
     the start has no entering transition and one leaving transition to
     another location whose command is a sequence of assignments of
     constants (llvm2lts's initialisation of the globals, then the
     constant assignments at the head of [main]), that transition is no
     step: its target becomes the start and the values it leaves become the
     returned initial condition.  The start's letter would otherwise read
     every global before its initialiser, at any value.
   Ensures: the runs of the result from a state satisfying the returned
   condition are the runs of [lts] from its start, without their folded
   first steps and without those that fail an assumption. *)
let of_c_program ((start, types, error, cut, trans, buchi) : LTS.Problem.lts) =
  let trans =
    List.filter trans ~f:(fun (_, _, d) -> not (String.equal d llvm2lts_diverge))
  in
  let rec constants acc = function
    | LTS.Problem.Skip -> Some acc
    | LTS.Problem.Seq (c1, c2) ->
        Option.bind (constants acc c1) ~f:(fun acc -> constants acc c2)
    | LTS.Problem.Subst ((x, sort), t) when Set.is_empty (Term.tvs_of t) ->
        Some ((x, (sort, t)) :: List.Assoc.remove acc ~equal:Ident.tvar_equal x)
    | _ -> None
  in
  let rec fold start values trans =
    match start with
    | None -> (start, values, trans)
    | Some s -> (
        let entering = List.exists trans ~f:(fun (_, _, d) -> String.equal d s) in
        match List.filter trans ~f:(fun (f, _, _) -> String.equal f s) with
        | [ ((_, c, d) as t) ] when (not entering) && not (String.equal d s) -> (
            match constants values c with
            | Some values ->
                fold (Some d) values
                  (List.filter trans ~f:(fun t' -> not (phys_equal t t')))
            | None -> (start, values, trans))
        | _ -> (start, values, trans))
  in
  let start, values, trans = fold start [] trans in
  let init =
    Formula.and_of
      (List.rev_map values ~f:(fun (x, (sort, t)) ->
           Formula.eq (Term.mk_var x sort) t))
  in
  ((start, types, error, cut, trans, buchi), init)

(* [problem_of_file ~print ~division ~route ?frozen_invariants ?blocks ~semantics ?translate filename]:
   what the backend is handed for the [.mucal] specification in [filename],
   read as [semantics] says.  A program in C or LLVM IR ([.c], [.i], [.ll],
   [.bc]) is read through [translate] (llvm2lts, with every global [g_x]
   named [x]) and [of_c_program]; without [translate] it is refused.  A T2
   program is read sequentially unless [blocks] says otherwise. *)
let problem_of_file ~print ~division ~route ?frozen_invariants
    ?(blocks = LTS.Problem.Sequential)
    ?(semantics = LTS.TemporalSemantics.default) ?translate filename =
  let spec = MuCLP.LtsMuCal.spec_of_file filename in
  let program =
    let file = spec.MuCLP.LtsMuCal.lts_file in
    match snd (Filename.split_extension file) with
    | Some ext when List.mem translated_extensions ext ~equal:String.equal -> (
        match translate with
        | None ->
            refuse
              "the program %s is C or LLVM IR, which this build cannot \
               translate (llvm2lts is not linked in)"
              file
        | Some f -> (
            match f file with
            | Ok lts ->
                let lts, init = of_c_program lts in
                print
                @@ lazy
                     (sprintf
                        "ltsmucal: the translation of %s, initially %s:\n%s"
                        file (Formula.str_of init) (LTS.Problem.str_of_lts lts));
                Some (lts, init)
            | Error e ->
                refuse "cannot translate the program %s: %s" file
                  (Error.to_string_hum e)))
    | _ -> None
  in
  let ctx =
    MuCLP.LtsMuCal.context_of_spec ~division ~blocks
      ?program:(Option.map program ~f:fst)
      ~print spec
  in
  let ctx =
    match program with
    | None -> ctx
    | Some (_, init) ->
        { ctx with MuCLP.LtsMuCal.init = Formula.mk_and init ctx.MuCLP.LtsMuCal.init }
  in
  match spec.MuCLP.LtsMuCal.property with
  | `Mucal _ | `Ctl _ ->
      Muclp (MuCLP.LtsMuCal.problem_of_spec ~semantics ~print spec ctx)
  | `Buchi (q, ls) ->
      check_linear ~what:"(buchi ...)" semantics;
      List.iter ls ~f:(fun l ->
          if not (Set.mem ctx.MuCLP.LtsMuCal.locs l) then
            refuse "the Buchi location %s is not a location of the program" l);
      (* a location without outgoing transitions is read as
         [semantics.terminating] says, as [-p ltsbuchi] reads it: [Stutter]
         gives it a self-loop, [No_run] leaves it a dead end.  Only the
         program's own dead ends: an automaton product's dead ends are the
         automaton's rejections and must stay dead. *)
      let start, types, error, cutpoint, trans, _ =
        match semantics.LTS.TemporalSemantics.terminating with
        | LTS.TemporalSemantics.Terminating.Stutter ->
            LTS.Problem.stutter_dead_ends ctx.MuCLP.LtsMuCal.lts
        | _ -> ctx.MuCLP.LtsMuCal.lts
      in
      let start, trans =
        if Formula.is_true ctx.MuCLP.LtsMuCal.init then (start, trans)
        else
          match start with
          | None -> refuse "the program has no START location"
          | Some s ->
              (Some product_init, (product_init, LTS.Problem.Assume ctx.MuCLP.LtsMuCal.init, s) :: trans)
      in
      Product
        {
          lts = (start, types, error, cutpoint, trans, Some ls);
          mode =
            (match q with
            | `Forall -> LTS.Problem.Buchi
            | `Exists -> LTS.Problem.ExBuchi);
          dual = false;
        }
  | `Automaton (file, kind) ->
      check_linear ~what:"(automaton ...)" semantics;
      let var, loc = readers ~what:"the automaton" ctx in
      automaton_problem ~print ~route ?frozen_invariants ~var ~loc ctx file
        kind
  | `Ltl s ->
      let var, loc = readers ~what:"the LTL formula" ctx in
      check_linear ~what:"(ltl ...)" semantics;
      ltl_problem ~print ~route ?frozen_invariants ctx
        (ltl_of_string ~var ~loc s)
