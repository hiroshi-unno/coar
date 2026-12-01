(* Temporal verification of a transition system: a modal mu-calculus or CTL
   property of a program in T2's format, reduced to a muCLP validity
   problem.

   The reduction is that of Kobayashi, Nishikawa, Igarashi and Unno,
   "Temporal Verification of Programs via First-Order Fixpoint Logic", SAS
   2019, Section 3.1: a property given as a hierarchical equation system
   (a sequence of equations [X =mu phi] / [X =nu phi], the first outermost)
   becomes one fixpoint predicate [X__i] per equation [X] and location [i],
   over the program's variables, with the equations' order and kinds kept.
   A step is one T2 transition.  [box phi] holds where every successor
   satisfies [phi] and [dia phi] where some does: over a transition's
   command, an assumption is an implication under [box] and a conjunction
   under [dia], an assignment a substitution, a choice a conjunction under
   [box] and a disjunction under [dia], and a nondeterministic value is
   quantified universally under [box] and existentially under [dia]; the
   transitions leaving a location are combined the same way.  What follows a
   state with no successor is the configuration's [temporal_semantics]
   ([LTS.TemporalSemantics]); by default runs are infinite: a location with
   no outgoing transition steps to itself ([terminating = Stutter]; T2's CTL
   checker sends such a location to a self-looping location of its own, which
   no atomic proposition tells apart), and so does a state at a location with
   transitions, none of them enabled (this mode's [blocked] default,
   [Stutter], the reading T2's CTL labels need).  [terminating = No_run]
   gives the dead-end location no successor, [Final_state_false] makes both
   [box] and [dia] false there (no [G] holds at the end of a finite trace),
   and [blocked = No_run] gives a blocked state no successor, so [box] holds
   and [dia] fails there.  The property holds iff the first equation's
   predicate holds at the start location (with [initial_location =
   Start_targets], at every target of START's enabled transitions, where T2
   places its checks) for every initial valuation satisfying [init] (for
   some, with [initial_quantifier = Some_initial_state]).

   The input is a [.mucal] specification (S-expressions; the first-order
   formulas are SMT-LIB terms over the program's variables):
     (lts "prog.t2")           ; read relative to the specification; a C
                               ; or LLVM IR program is the caller's to
                               ; translate ([context_of_spec ?program])
     (init FORMULA)            ; optional, default true
     (mucal (nu|mu NAME PHI) ...)   or   (ctl "FORMULA IN T2's SYNTAX")
   or one of [(ltl "FORMULA")], [(buchi forall|exists (at LOC ...))] and
   [(automaton "prop.hoa" rejects|accepts)], which this module reads but
   does not encode: they are reduced through a Buechi or parity condition on
   an automaton product ([C.LtsLtl], which depends on the C frontend's
   LTL-to-automaton code).
   where PHI is an SMT-LIB formula, a NAME, (and PHI ...), (or PHI ...),
   (not PHI) and (=> PHI PHI) with no NAME under the negation, (box PHI),
   (dia PHI), or (at LOC) for "the current location is LOC".

   A CTL formula is read with T2's grammar: atoms [t op t] ([<], [>], [<=],
   [>=], [=] or [==], [!=]) over [+ - *], unary minus and integer constants,
   [&&], [||], prefix [!], [[AF] [AG] [AX] [EF] [EG] [EX]] applied to a
   parenthesised formula, and [[AW](p),(q)] and [[EU](p),(q)].  [!] is
   negation, pushed inward by the dualities (T2 refuses it above [[AW]] and
   [[EU]]; here [!A[p W q] = E[!q U (!p && !q)]] and its dual).  [[AW]] is
   the weak until.  The translation is the standard one: [AX p = box p],
   [AG p = nu X. p /\ box X], [AF p = mu X. p \/ box X], [A[p W q] = nu X.
   q \/ (p /\ box X)], and the existential ones with [dia]. *)
open Core
open Common.Ext
open Common.Combinator
open Ast
open Ast.LogicOld

let refuse fmt = Common.Refusal.refuse fmt

(* ------------------------------------------------------------------ *)
(* Properties                                                           *)
(* ------------------------------------------------------------------ *)

(* A formula of the modal mu-calculus whose atomic propositions are
   first-order formulas over the program's variables and the location
   tests; [MVar] names an equation.  Negation is applied at reading time,
   so a formula is in negation normal form. *)
type mf =
  | MAtom of Formula.t
  | MAt of string  (** the current location is this one *)
  | MNotAt of string
  | MAnd of mf list
  | MOr of mf list
  | MBox of mf
  | MDia of mf
  | MVar of string

type eqn = { fix : Predicate.fixpoint; name : string; body : mf }

(* the negation of a formula with no equation name, by the dualities;
   refuses a formula that names an equation, whose negation would put it in
   a negative position *)
let rec neg = function
  | MAtom phi -> MAtom (Evaluator.simplify_neg phi)
  | MAt l -> MNotAt l
  | MNotAt l -> MAt l
  | MAnd fs -> MOr (List.map fs ~f:neg)
  | MOr fs -> MAnd (List.map fs ~f:neg)
  | MBox f -> MDia (neg f)
  | MDia f -> MBox (neg f)
  | MVar x ->
      refuse
        "the equation name %s occurs under a negation: an equation system \
         may use its names only positively"
        x

(* ------------------------------------------------------------------ *)
(* CTL in T2's syntax                                                   *)
(* ------------------------------------------------------------------ *)

type ctl =
  | CAtom of Formula.t
  | CAnd of ctl * ctl
  | COr of ctl * ctl
  | CNot of ctl
  | CAX of ctl
  | CEX of ctl
  | CAF of ctl
  | CEF of ctl
  | CAG of ctl
  | CEG of ctl
  | CAW of ctl * ctl
  | CEU of ctl * ctl

type token =
  | TNum of Z.t
  | TId of string
  | TOp of string  (** [[AF]] etc., comparison and arithmetic operators *)
  | TLp
  | TRp
  | TComma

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
      else if Char.equal c '[' then
        match String.index_from s i ']' with
        | Some j ->
            let op = String.sub s ~pos:i ~len:(j - i + 1) in
            if
              List.mem ~equal:String.equal
                [ "[AF]"; "[AG]"; "[AW]"; "[AX]"; "[EF]"; "[EG]"; "[EU]"; "[EX]" ]
                op
            then go (j + 1) (TOp op :: acc)
            else refuse "the CTL formula has the unknown operator %s" op
        | None -> refuse "the CTL formula has an unclosed [ at %d" i
      else if Char.equal c '(' then go (i + 1) (TLp :: acc)
      else if Char.equal c ')' then go (i + 1) (TRp :: acc)
      else if Char.equal c ',' then go (i + 1) (TComma :: acc)
      else if List.mem ~equal:String.equal [ "&&"; "||"; "<="; ">="; "=="; "!=" ]
                (rest 2)
      then go (i + 2) (TOp (rest 2) :: acc)
      else if String.mem "<>=!+-*/%" c then go (i + 1) (TOp (String.of_char c) :: acc)
      else if Char.is_digit c then (
        let j = ref i in
        while !j < n && Char.is_digit s.[!j] do incr j done;
        go !j (TNum (Z.of_string (String.sub s ~pos:i ~len:(!j - i))) :: acc))
      else if is_id_start c then (
        let j = ref i in
        while !j < n && is_id s.[!j] do incr j done;
        go !j (TId (String.sub s ~pos:i ~len:(!j - i)) :: acc))
      else refuse "the CTL formula has the unexpected character %c at %d" c i
  in
  go 0 []

exception Backtrack

(* [ctl_of_string ~var s]: the CTL formula [s] in T2's grammar, [var x]
   giving the term of program variable [x] (and refusing an unknown one).
   T2's precedences: [||] below [&&] below prefix [!]; [+ -] below [*];
   unary minus above both.  T2 reads [/] and [%] in a term as an
   unconstrained value (an abstraction); they are refused here. *)
let ctl_of_string ~var s =
  let toks = Array.of_list (tokenize s) in
  let pos = ref 0 in
  let peek () = if !pos < Array.length toks then Some toks.(!pos) else None in
  let advance () = incr pos in
  (* a mismatch backtracks: the caller may be trying an atom where a
     parenthesised formula stands *)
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
      | Some (TOp ("/" | "%")) ->
          refuse
            "CTL formula: T2 reads / and %% in a term as an unconstrained \
             value; they are not supported"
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
    | Some (TId x) ->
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
  let rec disj () =
    let f = ref (conj ()) in
    while Stdlib.( = ) (peek ()) (Some (TOp "||")) do
      advance ();
      f := COr (!f, conj ())
    done;
    !f
  and conj () =
    let f = ref (prefix ()) in
    while Stdlib.( = ) (peek ()) (Some (TOp "&&")) do
      advance ();
      f := CAnd (!f, prefix ())
    done;
    !f
  and paren () =
    expect TLp;
    let f = disj () in
    expect TRp;
    f
  and prefix () =
    match peek () with
    | Some (TOp "!") ->
        advance ();
        CNot (prefix ())
    | Some (TOp (("[AW]" | "[EU]") as op)) ->
        advance ();
        let p = paren () in
        expect TComma;
        let q = paren () in
        if String.equal op "[AW]" then CAW (p, q) else CEU (p, q)
    | Some (TOp op) when String.is_prefix op ~prefix:"[" -> (
        advance ();
        let p = paren () in
        match op with
        | "[AX]" -> CAX p
        | "[EX]" -> CEX p
        | "[AF]" -> CAF p
        | "[EF]" -> CEF p
        | "[AG]" -> CAG p
        | _ (* "[EG]" *) -> CEG p)
    | _ -> (
        (* an atom, or a parenthesised formula: an atom is tried first, as
           its left term may itself begin with a parenthesis *)
        let start = !pos in
        try CAtom (atom ())
        with Backtrack ->
          pos := start;
          paren ())
  in
  let f =
    try disj ()
    with Backtrack -> refuse "cannot read the CTL formula %s" s
  in
  if !pos <> Array.length toks then
    refuse "cannot read the CTL formula %s: unexpected text after position %d"
      s !pos;
  f

(* the negation normal form of [CNot f], by the CTL dualities *)
let rec ctl_neg = function
  | CAtom phi -> CAtom (Evaluator.simplify_neg phi)
  | CAnd (a, b) -> COr (ctl_neg a, ctl_neg b)
  | COr (a, b) -> CAnd (ctl_neg a, ctl_neg b)
  | CNot a -> a
  | CAX a -> CEX (ctl_neg a)
  | CEX a -> CAX (ctl_neg a)
  | CAF a -> CEG (ctl_neg a)
  | CEG a -> CAF (ctl_neg a)
  | CAG a -> CEF (ctl_neg a)
  | CEF a -> CAG (ctl_neg a)
  (* not A[p W q] = E[!q U (!p && !q)], and dually *)
  | CAW (p, q) -> CEU (ctl_neg q, CAnd (ctl_neg p, ctl_neg q))
  | CEU (p, q) -> CAW (ctl_neg q, CAnd (ctl_neg p, ctl_neg q))

(* [eqns_of_ctl f]: an equation system whose first equation states [f].
   Each temporal operator gets an equation of its own, listed before the
   equations of its operands; no equation refers to an earlier one, so the
   system is alternation-free and its order is irrelevant. *)
let eqns_of_ctl f =
  let count = ref 0 in
  let fresh () =
    incr count;
    sprintf "C%d" !count
  in
  let rec tr = function
    | CAtom phi -> (MAtom phi, [])
    | CNot a -> tr (ctl_neg a)
    | CAnd (a, b) ->
        let ma, ea = tr a in
        let mb, eb = tr b in
        (MAnd [ ma; mb ], ea @ eb)
    | COr (a, b) ->
        let ma, ea = tr a in
        let mb, eb = tr b in
        (MOr [ ma; mb ], ea @ eb)
    | CAX a ->
        let ma, ea = tr a in
        (MBox ma, ea)
    | CEX a ->
        let ma, ea = tr a in
        (MDia ma, ea)
    | CAG a -> fix1 Predicate.Nu a (fun ma x -> MAnd [ ma; MBox x ])
    | CEG a -> fix1 Predicate.Nu a (fun ma x -> MAnd [ ma; MDia x ])
    | CAF a -> fix1 Predicate.Mu a (fun ma x -> MOr [ ma; MBox x ])
    | CEF a -> fix1 Predicate.Mu a (fun ma x -> MOr [ ma; MDia x ])
    | CAW (p, q) ->
        fix2 Predicate.Nu p q (fun mp mq x -> MOr [ mq; MAnd [ mp; MBox x ] ])
    | CEU (p, q) ->
        fix2 Predicate.Mu p q (fun mp mq x -> MOr [ mq; MAnd [ mp; MDia x ] ])
  and fix1 fix a body =
    let x = fresh () in
    let ma, ea = tr a in
    (MVar x, { fix; name = x; body = body ma (MVar x) } :: ea)
  and fix2 fix p q body =
    let x = fresh () in
    let mp, ep = tr p in
    let mq, eq = tr q in
    (MVar x, ({ fix; name = x; body = body mp mq (MVar x) } :: ep) @ eq)
  in
  let top, eqns = tr f in
  { fix = Predicate.Nu; name = "C0"; body = top } :: eqns

(* [normalize eqns]: the same system with every modality applied to an
   equation name: [box phi] with [phi] not a name becomes [box Z] with a new
   equation [Z = phi] of the enclosing equation's kind placed right after
   it, so in its block (Bekic: a block of equations of one kind is one
   simultaneous fixpoint, and adding [Z] to it changes no solution of the
   others). *)
let normalize eqns =
  let count = ref 0 in
  let rec eqn e =
    let added = ref [] in
    let rec go = function
      | (MAtom _ | MAt _ | MNotAt _ | MVar _) as f -> f
      | MAnd fs -> MAnd (List.map fs ~f:go)
      | MOr fs -> MOr (List.map fs ~f:go)
      | MBox f -> MBox (name_of f)
      | MDia f -> MDia (name_of f)
    and name_of = function
      | MVar _ as f -> f
      | f ->
          incr count;
          let z = sprintf "%s__m%d" e.name !count in
          added := !added @ [ { fix = e.fix; name = z; body = f } ];
          MVar z
    in
    let body = go e.body in
    { e with body } :: List.concat_map !added ~f:eqn
  in
  List.concat_map eqns ~f:eqn

(* ------------------------------------------------------------------ *)
(* Reading the specification                                            *)
(* ------------------------------------------------------------------ *)

type spec = {
  lts_file : string;
  init : Sexp.t option;
  property :
    [ `Mucal of Sexp.t list
    | `Ctl of string
    | `Ltl of string
    | `Buchi of [ `Forall | `Exists ] * string list
    | `Automaton of string * [ `Rejects | `Accepts ] ];
}

(* the property forms; a specification states exactly one *)
let property_forms = [ "mucal"; "ctl"; "ltl"; "buchi"; "automaton" ]

let spec_of_sexps ~dir sexps =
  List.iter sexps ~f:(function
    | Sexp.List (Sexp.Atom n :: _)
      when List.mem ~equal:String.equal ("lts" :: "init" :: property_forms) n
      ->
        ()
    | s ->
        refuse
          "cannot read the form %s: a specification has (lts ...), (init \
           ...) and one of (mucal ...), (ctl ...), (ltl ...), (buchi ...) \
           and (automaton ...)"
          (Sexp.to_string s));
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
  let lts_file =
    match one "lts" with
    | Some (Sexp.Atom f) ->
        if Filename.is_relative f then Filename.concat dir f else f
    | Some s -> refuse "cannot read the program name %s" (Sexp.to_string s)
    | None -> refuse "the specification names no program (lts \"file.t2\")"
  in
  let property =
    match List.filter property_forms ~f:(fun n -> Option.is_some (form n)) with
    | [] ->
        refuse
          "the specification states no (mucal ...), (ctl ...), (ltl ...), \
           (buchi ...) or (automaton ...)"
    | _ :: _ :: _ as forms ->
        refuse "the specification states more than one property: %s"
          (String.concat ~sep:", " forms)
    | [ "mucal" ] -> `Mucal (Option.value_exn (form "mucal"))
    | [ "ctl" ] -> (
        match one "ctl" with
        | Some (Sexp.Atom s) -> `Ctl s
        | s ->
            refuse "cannot read the CTL formula %s"
              (Option.value_map s ~default:"" ~f:Sexp.to_string))
    | [ "ltl" ] -> (
        match one "ltl" with
        | Some (Sexp.Atom s) -> `Ltl s
        | s ->
            refuse "cannot read the LTL formula %s: a string is expected"
              (Option.value_map s ~default:"" ~f:Sexp.to_string))
    | [ "automaton" ] -> (
        (* the HOA file of an automaton, relative to the specification's
           directory, and whether it accepts the runs that violate the
           property ([rejects]) or the runs that satisfy it ([accepts]) *)
        match form "automaton" with
        | Some [ Sexp.Atom f; Sexp.Atom kind ] ->
            let f = if Filename.is_relative f then Filename.concat dir f else f in
            `Automaton
              ( f,
                match kind with
                | "rejects" -> `Rejects
                | "accepts" -> `Accepts
                | k ->
                    refuse
                      "cannot read (automaton ... %s): rejects or accepts \
                       expected"
                      k )
        | _ ->
            refuse
              "cannot read the form (automaton ...): (automaton \"file.hoa\" \
               rejects|accepts) expected")
    | _ (* "buchi" *) -> (
        let locs = function
          | Sexp.List (Sexp.Atom "at" :: ls) when not (List.is_empty ls) ->
              List.map ls ~f:(function
                | Sexp.Atom l -> l
                | s -> refuse "cannot read the location %s" (Sexp.to_string s))
          | s ->
              refuse "cannot read the Buchi locations %s: (at l ...) expected"
                (Sexp.to_string s)
        in
        match form "buchi" with
        | Some [ Sexp.Atom "forall"; ls ] -> `Buchi (`Forall, locs ls)
        | Some [ Sexp.Atom "exists"; ls ] -> `Buchi (`Exists, locs ls)
        | _ ->
            refuse
              "cannot read the form (buchi ...): (buchi forall (at l ...)) or \
               (buchi exists (at l ...)) expected")
  in
  { lts_file; init = one "init"; property }

(* [spec_of_file filename]: the specification in [filename]; program names
   are relative to its directory *)
let spec_of_file filename =
  let sexps =
    try Sexp.scan_sexps (Lexing.from_string (In_channel.read_all filename))
    with exn_ when not (Common.Timer.is_async exn_) ->
      refuse "cannot read %s: %s" filename (Exn.to_string exn_)
  in
  spec_of_sexps ~dir:(Filename.dirname filename) sexps

(* the equation names a user may write: an identifier without [__], which
   the generated names use *)
let check_eqn_name ~vars x =
  if
    String.is_empty x
    || (not (Char.is_alpha x.[0]))
    || (not (String.for_all x ~f:(fun c -> Char.is_alphanum c || Char.equal c '_')))
    || String.is_substring x ~substring:"__"
  then
    refuse
      "cannot use %s as an equation name: a name is a letter followed by \
       letters, digits and single underscores"
      x;
  if List.mem vars x ~equal:String.equal then
    refuse "the equation name %s is also a variable of the program" x

let norm_loc l =
  match int_of_string_opt l with Some n -> string_of_int n | None -> l

(* [mf_of_sexp ~names ~locs ~atom s]: the formula [s]; [atom] reads an
   SMT-LIB formula over the program's variables. *)
let rec mf_of_sexp ~names ~locs ~atom s =
  let go = mf_of_sexp ~names ~locs ~atom in
  match s with
  | Sexp.Atom x when Set.mem names x -> MVar x
  | Sexp.List [ Sexp.Atom "box"; f ] -> MBox (go f)
  | Sexp.List [ Sexp.Atom "dia"; f ] -> MDia (go f)
  | Sexp.List [ Sexp.Atom "at"; Sexp.Atom l ] ->
      let l = norm_loc l in
      if Set.mem locs l then MAt l
      else refuse "(at %s): the program has no location %s" l l
  | Sexp.List (Sexp.Atom "and" :: fs) -> MAnd (List.map fs ~f:go)
  | Sexp.List (Sexp.Atom "or" :: fs) -> MOr (List.map fs ~f:go)
  | Sexp.List [ Sexp.Atom "not"; f ] -> neg (go f)
  | Sexp.List [ Sexp.Atom "=>"; f1; f2 ] -> MOr [ neg (go f1); go f2 ]
  | s -> MAtom (atom s)

let eqns_of_sexps ~vars ~locs ~atom sexps =
  let raw =
    List.map sexps ~f:(function
      | Sexp.List [ Sexp.Atom (("nu" | "mu") as k); Sexp.Atom x; body ] ->
          check_eqn_name ~vars x;
          ((if String.equal k "nu" then Predicate.Nu else Predicate.Mu), x, body)
      | s ->
          refuse "cannot read the equation %s: expected (nu NAME PHI) or (mu NAME PHI)"
            (Sexp.to_string s))
  in
  if List.is_empty raw then refuse "(mucal ...) states no equation";
  let names =
    List.fold raw ~init:Set.Poly.empty ~f:(fun names (_, x, _) ->
        if Set.mem names x then refuse "the equation %s is given twice" x
        else Set.add names x)
  in
  List.map raw ~f:(fun (fix, name, body) ->
      { fix; name; body = mf_of_sexp ~names ~locs ~atom body })

(* ------------------------------------------------------------------ *)
(* The encoding                                                         *)
(* ------------------------------------------------------------------ *)

let is_nondet x =
  String.is_prefix (Ident.name_of_tvar x) ~prefix:LTS.Problem.nondet_prefix

(* [pre ~dia c phi]: the states from which some ([dia]) or every execution
   of command [c] ends in a state satisfying [phi], before the command's
   nondeterministic values are quantified.  Assumes [phi] binds no variable
   (it is an application of an unknown or [true]), so the substitution
   cannot capture. *)
let rec pre ~dia c phi =
  match c with
  | LTS.Problem.Skip -> phi
  | Assume psi ->
      if dia then Formula.mk_and psi phi
      else Formula.mk_or (Evaluator.simplify_neg psi) phi
  | Subst ((x, _), t) -> Formula.subst (Map.Poly.singleton x t) phi
  | Seq (c1, c2) -> pre ~dia c1 (pre ~dia c2 phi)
  | Choice (c1, c2) ->
      (if dia then Formula.mk_or else Formula.mk_and)
        (pre ~dia c1 phi) (pre ~dia c2 phi)

(* [step ~dia c phi]: [pre ~dia c phi] with the nondeterministic
   values bound, existentially under [dia] and universally otherwise.  A
   nondeterministic value is a variable of its own for each occurrence of
   [nondet()], so binding it over the whole transition is binding it where
   it is drawn. *)
let step ~dia c phi =
  let phi = pre ~dia c phi in
  let nds =
    Set.to_list
    @@ Set.filter (Formula.term_sort_env_of phi) ~f:(fst >> is_nondet)
  in
  (* a sized nondeterministic value ([nondet_int()] and the like) ranges
     over its machine type, as in the other LTS modes *)
  let range = Formula.and_of (List.filter_map nds ~f:LTS.Problem.range_of_nondet) in
  if dia then Formula.mk_exists_if_bounded nds (Formula.mk_and range phi)
  else
    Formula.mk_forall_if_bounded nds
      (Formula.mk_or (Evaluator.simplify_neg range) phi)

let check_valid phi =
  Formula.is_true phi
  || Formula.is_quantifier_free phi
     &&
     match
       Z3Smt.Z3interface.check_sat ~id:None (get_fenv ())
         [ Evaluator.simplify_neg phi ]
     with
     | `Unsat -> true
     | _ -> false

type encoded = {
  problem : Problem.t;
  locations : string list;
  equations : eqn list;
}

(* [encode ~print ~lts ~init eqns]: the muCLP problem of SAS 2019's Section
   3.1 for the normalised [eqns] over [lts].  The predicates are listed by
   equation, in the equations' order, and within an equation by location;
   each takes every program variable. *)
let encode ?(semantics = LTS.TemporalSemantics.default) ~print ~lts ~init eqns =
  let start, _, _, _, trans, _ = lts in
  let start =
    match start with
    | Some s -> s
    | None -> refuse "the program has no START location"
  in
  let senv =
    List.dedup_and_sort ~compare:(fun (x, _) (y, _) -> Ident.tvar_compare x y)
    @@ List.filter ~f:(fst >> is_nondet >> not)
    @@ Set.to_list
    @@ LTS.Problem.term_sort_env_of lts
  in
  let locations =
    List.dedup_and_sort ~compare:String.compare
    @@ (start :: List.concat_map trans ~f:(fun (s, _, d) -> [ s; d ]))
  in
  let index =
    Map.Poly.of_alist_exn (List.mapi locations ~f:(fun i l -> (l, i)))
  in
  let pvar x l = Ident.Pvar (sprintf "%s__%d" x (Map.Poly.find_exn index l)) in
  let app x l = Formula.mk_atom @@ Atom.pvar_app_of_senv (pvar x l) senv in
  let out =
    Map.Poly.of_alist_multi
    @@ List.map trans ~f:(fun (s, c, d) -> (s, (c, d)))
  in
  (* whether some transition is enabled at [l]: [None] when one always is *)
  let enabled =
    Map.Poly.mapi out ~f:(fun ~key:_ ~data:ts ->
        let en =
          Evaluator.simplify
          @@ Formula.or_of
          @@ List.map ts ~f:(fun (c, _) ->
              step ~dia:true c (Formula.mk_true ()))
        in
        if check_valid en then None else Some en)
  in
  let modal ~dia l y =
    match Map.Poly.find out l with
    | None -> (
        (* a location without outgoing transitions *)
        match semantics.LTS.TemporalSemantics.terminating with
        | LTS.TemporalSemantics.Terminating.Stutter -> app y l
        | LTS.TemporalSemantics.Terminating.No_run -> Formula.mk_bool (not dia)
        | LTS.TemporalSemantics.Terminating.Final_state_false ->
            Formula.mk_false ())
    | Some ts -> (
        let succ =
          List.map ts ~f:(fun (c, d) -> step ~dia c (app y d))
        in
        let stuck =
          (* a state where no transition is enabled: no successor (the
             conjunction or disjunction of [succ] alone), or a step to
             itself *)
          match
            ( LTS.TemporalSemantics.blocked_for ~mode:"ltsmucal" semantics,
              Map.Poly.find_exn enabled l )
          with
          | LTS.TemporalSemantics.Blocked.No_run, _ | _, None -> []
          | LTS.TemporalSemantics.Blocked.Stutter, Some en ->
              if dia then [ Formula.mk_and (Evaluator.simplify_neg en) (app y l) ]
              else [ Formula.mk_or en (app y l) ]
        in
        match dia with
        | true -> Formula.or_of (succ @ stuck)
        | false -> Formula.and_of (succ @ stuck))
  in
  let rec enc l = function
    | MAtom phi -> phi
    | MAt l' -> Formula.mk_bool (String.equal l l')
    | MNotAt l' -> Formula.mk_bool (not (String.equal l l'))
    | MAnd fs -> Formula.and_of (List.map fs ~f:(enc l))
    | MOr fs -> Formula.or_of (List.map fs ~f:(enc l))
    | MVar y -> app y l
    | MBox (MVar y) -> modal ~dia:false l y
    | MDia (MVar y) -> modal ~dia:true l y
    | MBox _ | MDia _ -> assert false (* removed by [normalize] *)
  in
  let preds =
    List.concat_map eqns ~f:(fun e ->
        List.map locations ~f:(fun l ->
            let body = Normalizer.normalize @@ Evaluator.simplify @@ enc l e.body in
            Pred.make e.fix (pvar e.name l) senv
              ~arg_original_names:(Pred.tvars_of_list senv) body))
  in
  let query =
    let first = (List.hd_exn eqns).name in
    (* the property at the initial states: START itself, or, as T2 places
       its checks, every target of an enabled transition from START (none
       when START has no enabled transition) *)
    let at_initial =
      match semantics.LTS.TemporalSemantics.initial_location with
      | LTS.TemporalSemantics.Initial_location.Start -> app first start
      | LTS.TemporalSemantics.Initial_location.Start_targets -> (
          match Map.Poly.find out start with
          | None -> Formula.mk_true ()
          | Some ts ->
              Formula.and_of
                (List.map ts ~f:(fun (c, d) -> step ~dia:false c (app first d))))
    in
    match semantics.LTS.TemporalSemantics.initial_quantifier with
    | LTS.TemporalSemantics.Initial_quantifier.Every_initial_state ->
        Formula.mk_forall_if_bounded senv
        @@ Formula.mk_or (Evaluator.simplify_neg init) at_initial
    | LTS.TemporalSemantics.Initial_quantifier.Some_initial_state ->
        Formula.mk_exists_if_bounded senv
        @@ Formula.mk_and init at_initial
  in
  print
  @@ lazy
       (sprintf "ltsmucal: locations %s (predicate index = position); start %s"
          (String.concat ~sep:"," locations)
          start);
  { problem = Problem.make preds query; locations; equations = eqns }

(* What a specification's formulas are read against: its program, the
   program's variables (no draw) and locations, a reader of an SMT-LIB
   formula over those variables, and the initial condition. *)
type context = {
  lts : LTS.Problem.lts;
  vars_senv : (Ident.tvar * Sort.t) list;
  uni_senv : (Ident.tvar, Sort.t) Map.Poly.t;
  locs : string Set.Poly.t;
  atom : Sexp.t -> Formula.t;
  init : Formula.t;
}

(* [context_of_spec ?division ?blocks ?program ~print spec]: [spec]'s program
   ([program] when given: a translation the caller made, of a C program for
   instance), else read with
   [division] (how [/] is read in a file with a [BUCHI] line; [Exact] by
   default, as the reader's) and [blocks] (sequential by default), and its
   formula reader.  The program is read as written, never simplified.  Refuses an unreadable program and, when
   [atom] is applied, a formula naming anything but a program variable. *)
let context_of_spec ?division ?(blocks = LTS.Problem.Sequential) ?program
    ~print spec =
  let lts =
    match program with
    | Some lts -> lts
    | None -> (
        match
          LTS.Parser.from_file ?division ~blocks ~fold_wraps:false
            ~integers:Ast.IntegerReading.Mathematical spec.lts_file
        with
        | Ok lts -> lts
        | Error e ->
            refuse "cannot read the program %s: %s" spec.lts_file
              (Error.to_string_hum e))
  in
  let start, _, _, _, trans, _ = lts in
  let vars_senv =
    List.filter ~f:(fst >> is_nondet >> not)
    @@ Set.to_list
    @@ LTS.Problem.term_sort_env_of lts
  in
  let locs =
    Set.Poly.of_list
    @@ Option.to_list start
    @ List.concat_map trans ~f:(fun (s, _, d) -> [ s; d ])
  in
  let uni_senv = Map.Poly.of_alist_reduce vars_senv ~f:(fun s _ -> s) in
  let atom sexp =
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
        Typeinf.typeinf_formula ~print ~default:(Some T_int.SInt)
        @@ SMT.Smtlib2.of_formula ~print ~inline:true envs sexp
      with exn_ when not (Common.Timer.is_async exn_) ->
        refuse "cannot read the formula %s over the program's variables: %s"
          (Sexp.to_string sexp) (Exn.to_string exn_)
    in
    let unknown = Set.diff (Formula.fvs_of phi) (Map.Poly.key_set uni_senv) in
    if not (Set.is_empty unknown) then
      refuse "the formula %s names %s, which is neither a variable of the \
              program nor an equation"
        (Sexp.to_string sexp)
        (String.concat_map_set ~sep:", " unknown ~f:Ident.name_of_tvar);
    phi
  in
  let init =
    Option.value_map spec.init ~default:(Formula.mk_true ()) ~f:atom
  in
  { lts; vars_senv; uni_senv; locs; atom; init }

(* [problem_of_spec ?semantics ~print spec ctx]: the muCLP problem of a modal
   mu-calculus or CTL specification, read as [semantics] says (refused when
   this mode cannot state a value of it); refuses the automaton forms, whose
   reduction goes through an automaton product. *)
let problem_of_spec ?(semantics = LTS.TemporalSemantics.default) ~print spec
    ctx =
  LTS.TemporalSemantics.check ~mode:"ltsmucal" semantics;
  let vars = List.map ctx.vars_senv ~f:(fst >> Ident.name_of_tvar) in
  let eqns =
    match spec.property with
    | `Mucal sexps -> eqns_of_sexps ~vars ~locs:ctx.locs ~atom:ctx.atom sexps
    | `Ctl s ->
        let var x =
          match Map.Poly.find ctx.uni_senv (Ident.Tvar x) with
          | Some sort -> Term.mk_var (Ident.Tvar x) sort
          | None -> refuse "the CTL formula names %s, which is not a variable of the program" x
        in
        eqns_of_ctl (ctl_of_string ~var s)
    | `Ltl _ | `Buchi _ | `Automaton _ ->
        refuse
          "(ltl ...), (buchi ...) and (automaton ...) are reduced through an \
           automaton product, not by this encoding"
  in
  let eqns = normalize eqns in
  (encode ~semantics ~print ~lts:ctx.lts ~init:ctx.init eqns).problem

(* [problem_of_file ~print filename]: the muCLP problem of the [.mucal]
   specification in [filename] with a modal mu-calculus or CTL property.
   Refuses an unreadable or ill-formed specification or program. *)
let problem_of_file ?(semantics = LTS.TemporalSemantics.default)
    ?(blocks = LTS.Problem.Sequential) ~print filename =
  let spec = spec_of_file filename in
  problem_of_spec ~semantics ~print spec (context_of_spec ~blocks ~print spec)
