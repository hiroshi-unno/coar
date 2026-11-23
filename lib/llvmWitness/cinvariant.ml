(* The invariants a solution of the direct LLVM translation's predicates
   gives the C program, as S-expressions over C variables, one line per
   program point of the map (Cmap), for the witness composer to map back to
   the input program and print as C.  A loop head's line is located at its
   loop statement, (loc L C); any other point's at the statement its block
   starts, (at L C (before ..)), with the locations that tell the composer
   whether the block starts in the middle of that statement, and (entry)
   for a function's entry.  Transitions and the values of a NO's path are
   written for loop heads only; invariants and the cycle of a
   non-terminating execution for every point.

   A predicate's solution holds of every state reachable at its point, in
   terms of the predicate's parameters.  It is cut into its top-level
   conjuncts, and each conjunct is kept or dropped on its own: dropping a
   conjunct only weakens the invariant, so what is kept still holds of every
   reachable state.  A conjunct is dropped when it mentions a parameter that
   holds no C variable (Cmap), or anything outside linear integer arithmetic
   with comparisons and the Boolean connectives (division, quantifiers,
   arrays, Booleans held as values, and a conditional term whose condition
   the holders' ranges do not settle; one they settle is replaced by the
   branch it takes).  A remainder by a positive constant is kept, written
   (mod t c) when it is the Euclidean one and (rem t c) when it is C's, for
   the composer to print each as C.

   In Int mode a C value v of a type of width N is held by any integer
   congruent to v modulo 2^N in [-2^(N-1), 2^N): a signed v also by v + 2^N
   when v < 0, an unsigned v also by v - 2^N when v >= 2^(N-1).  So a conjunct
   phi(x) of the holders becomes the disjunction, over the ways each of its k
   variables can be held, of phi at those holders, each disjunct guarded by
   the condition under which that holder exists: true of every C state whose
   holders satisfy phi.  That is 2^k disjuncts, so a conjunct of more than
   [max_vars] variables is dropped, as is one over a 64-bit variable, whose
   second holder a C [long long] cannot hold.  Done per conjunct, not over
   the whole formula, which would multiply the disjuncts of every conjunct.
   Under the mathematical reading the holders stay in that range only while
   no value leaves its C type's range, which is the assumption the verdict
   is already given under.  In Bv mode no invariant or transition is
   written yet (how a bit-vector solution reads as C is not decided), but
   the values of a NO's path and cycle are: a bit-vector constant is the
   C value of its bit pattern.

   A transition of a termination loop head (Certificate) is written over the
   C variables and their values at an earlier visit, (prev X), but WITHOUT
   the two-holder weakening: weakening a transition takes, for a pair of C
   values, the union over the holders each may have, and that union is not
   well founded (with prev >= 0 && prev >= x + 1 as the relation, a signed
   -1, held as 2^N - 1, may step to 1000, 1000 down to 0, and 0 to -1
   again), so no validator could confirm it.  Written unweakened, the line is the
   relation of the holders read as C values: true of every pair of visits
   whose holders lie in their types' ranges (signed [-2^(N-1), 2^(N-1)),
   unsigned [0, 2^N)), where holder and C value coincide, and possibly false
   otherwise, in which case a validator does not confirm it; the verdict
   does not depend on it.  Dropping a conjunct keeps the relation true of
   every pair of visits and transitive, though it may no longer be well
   founded.  A path of a NO gives one state line per
   visit of a loop head, in the order of the path: each C variable the
   loop head's parameters hold, equal to its value, the holder's value read
   back as the C type's (Int mode).  A non-terminating execution of a NO
   (a stem, then a round repeated forever) gives the stem's state lines and
   the round's cycle lines (of_cycles).

   A program that creates threads is translated as the product of its
   threads' control (Cmap): it gets one thread line per thread whatever the
   verdict, and a path of a NO gives, instead of state lines, the moves of
   the violating interleaving read off the product's tuples: which thread
   created which, which instruction each thread reached when it stopped,
   and which thread reached the violation (thread_lines).  No value is
   written: a constraint over a shared variable would race with the other
   threads, which makes a witness invalid. *)

open Ast
open Ast.LogicOld

type sexp = Atom of string | List of sexp list

let rec string_of_sexp = function
  | Atom s -> s
  | List l -> "(" ^ String.concat " " (List.map string_of_sexp l) ^ ")"

let quote s =
  let b = Buffer.create (String.length s + 2) in
  Buffer.add_char b '"';
  String.iter
    (fun c ->
      if c = '"' || c = '\\' then Buffer.add_char b '\\';
      Buffer.add_char b (if c = '\n' then ' ' else c))
    s;
  Buffer.add_char b '"';
  Buffer.contents b

exception Skip of string

let skip fmt = Printf.ksprintf (fun s -> raise (Skip s)) fmt
let max_vars = 6

let num z =
  if Z.sign z < 0 then List [ Atom "-"; Atom (Z.to_string (Z.neg z)) ]
  else Atom (Z.to_string z)

(* [binary op f a b] is [(op f(a) f(b))] with [f a] evaluated first, so that
   the variables are met in the order they are written. *)
let binary op f a b =
  let a = f a in
  let b = f b in
  List [ Atom op; a; b ]

(* [holder x] is the S-expression a parameter [x] stands for; it raises
   [Skip] for a parameter that holds no C variable. *)
let rec term holder (t : Term.t) =
  match t with
  | Term.Var (Ident.Tvar x, sort, _) ->
      if Stdlib.( <> ) sort T_int.SInt then skip "%s is not an integer" x;
      holder x
  | Term.FunApp (T_int.Int z, [], _) -> num z
  | Term.FunApp (T_int.Add, [ a; b ], _) -> binary "+" (term holder) a b
  | Term.FunApp (T_int.Sub, [ a; b ], _) -> binary "-" (term holder) a b
  | Term.FunApp (T_int.Mul, [ a; b ], _) -> binary "*" (term holder) a b
  | Term.FunApp (T_int.Neg, [ a ], _) -> List [ Atom "-"; term holder a ]
  | Term.FunApp
      ( T_int.Rem ((Value.Euclidean | Value.Truncated) as m),
        [ a; Term.FunApp (T_int.Int c, [], _) ],
        _ )
    when Z.sign c > 0 ->
      (* a remainder by a positive constant: (mod a c) is the Euclidean one,
         in [0, c); (rem a c) is C's, which takes the sign of [a] *)
      List
        [
          Atom (match m with Value.Euclidean -> "mod" | _ -> "rem");
          term holder a;
          num c;
        ]
  | _ -> skip "a term outside linear integer arithmetic"

let rec formula holder (phi : Formula.t) =
  match phi with
  | Formula.Atom (Atom.True _, _) -> Atom "true"
  | Formula.Atom (Atom.False _, _) -> Atom "false"
  | Formula.Atom (Atom.App (Predicate.Psym sym, [ a; b ], _), _) ->
      let op =
        match sym with
        | T_bool.Eq -> "="
        | T_bool.Neq -> "distinct"
        | T_int.Leq -> "<="
        | T_int.Geq -> ">="
        | T_int.Lt -> "<"
        | T_int.Gt -> ">"
        | _ -> skip "a predicate outside integer comparisons"
      in
      binary op (term holder) a b
  | Formula.UnaryOp (Formula.Not, f, _) -> List [ Atom "not"; formula holder f ]
  | Formula.BinaryOp (Formula.And, a, b, _) -> binary "and" (formula holder) a b
  | Formula.BinaryOp (Formula.Or, a, b, _) -> binary "or" (formula holder) a b
  | Formula.BinaryOp (Formula.Imply, a, b, _) ->
      let a = formula holder a in
      let b = formula holder b in
      List [ Atom "or"; List [ Atom "not"; a ]; b ]
  | Formula.BinaryOp (Formula.Iff, a, b, _) ->
      let a = formula holder a in
      let b = formula holder b in
      List
        [
          Atom "and";
          List [ Atom "or"; List [ Atom "not"; a ]; b ];
          List [ Atom "or"; a; List [ Atom "not"; b ] ];
        ]
  | _ ->
      skip "a quantifier, a let or a connective outside and, or, not, =>, <=>"

(* -- Conditional terms -------------------------------------------------

   The translation reads a C value through its holder by a conditional: a
   signed comparison of a holder x of width N is
   (ite (>= x 2^(N-1)) (op (- x 2^N) c) (op x c)), and MuVal's solutions
   carry such conditionals, Boolean ones under (= true ...).  Within one
   choice of holders (one disjunct of [conjunct]) each holder lies in a known
   range (the C type's range, or that range moved by 2^N), and that range
   settles the condition: the conditional is replaced by the branch it takes,
   which is the same formula, since the condition is true or false of every
   state the disjunct covers.  A condition the ranges do not settle is left
   in place, and [formula] then drops the conjunct as before.  Nothing is
   duplicated: each conditional keeps one of its branches. *)

(* The closed interval of a linear term, from the ranges of its variables;
   [None] when a variable has no range or the term is not linear. *)
let rec interval range (t : Term.t) =
  match t with
  | Term.Var (Ident.Tvar x, _, _) -> range x
  | Term.FunApp (T_int.Int z, [], _) -> Some (z, z)
  | Term.FunApp (T_int.Add, [ a; b ], _) -> (
      match (interval range a, interval range b) with
      | Some (l1, h1), Some (l2, h2) -> Some (Z.add l1 l2, Z.add h1 h2)
      | _ -> None)
  | Term.FunApp (T_int.Sub, [ a; b ], _) -> (
      match (interval range a, interval range b) with
      | Some (l1, h1), Some (l2, h2) -> Some (Z.sub l1 h2, Z.sub h1 l2)
      | _ -> None)
  | Term.FunApp (T_int.Neg, [ a ], _) ->
      Option.map (fun (l, h) -> (Z.neg h, Z.neg l)) (interval range a)
  | Term.FunApp (T_int.Mul, [ a; b ], _) -> (
      match (interval range a, interval range b) with
      | Some (l1, h1), Some (l2, h2) ->
          let ps = [ Z.mul l1 l2; Z.mul l1 h2; Z.mul h1 l2; Z.mul h1 h2 ] in
          Some
            ( List.fold_left Z.min (List.hd ps) ps,
              List.fold_left Z.max (List.hd ps) ps )
      | _ -> None)
  | _ -> None

(* Whether [phi] is true ([Some true]) or false ([Some false]) of every
   valuation within the ranges, or [None] when the ranges do not settle it. *)
let rec settle range (phi : Formula.t) =
  match phi with
  | Formula.Atom (Atom.True _, _) -> Some true
  | Formula.Atom (Atom.False _, _) -> Some false
  | Formula.Atom (Atom.App (Predicate.Psym sym, [ a; b ], _), _) -> (
      match interval range (T_int.mk_sub a b) with
      | None -> None
      | Some (l, h) -> (
          let sign_is p = p (Z.sign l) && p (Z.sign h) in
          match sym with
          | T_int.Leq ->
              if Z.sign h <= 0 then Some true
              else if Z.sign l > 0 then Some false
              else None
          | T_int.Lt ->
              if Z.sign h < 0 then Some true
              else if Z.sign l >= 0 then Some false
              else None
          | T_int.Geq ->
              if Z.sign l >= 0 then Some true
              else if Z.sign h < 0 then Some false
              else None
          | T_int.Gt ->
              if Z.sign l > 0 then Some true
              else if Z.sign h <= 0 then Some false
              else None
          | T_bool.Eq ->
              if sign_is (( = ) 0) then Some true
              else if Z.sign l > 0 || Z.sign h < 0 then Some false
              else None
          | T_bool.Neq ->
              if sign_is (( = ) 0) then Some false
              else if Z.sign l > 0 || Z.sign h < 0 then Some true
              else None
          | _ -> None))
  | Formula.UnaryOp (Formula.Not, f, _) -> Option.map not (settle range f)
  | Formula.BinaryOp (Formula.And, a, b, _) -> (
      match (settle range a, settle range b) with
      | Some false, _ | _, Some false -> Some false
      | Some true, Some true -> Some true
      | _ -> None)
  | Formula.BinaryOp (Formula.Or, a, b, _) -> (
      match (settle range a, settle range b) with
      | Some true, _ | _, Some true -> Some true
      | Some false, Some false -> Some false
      | _ -> None)
  | _ -> None

let formula_of_term (t : Term.t) =
  match t with Term.FunApp (T_bool.Formula f, [], _) -> Some f | _ -> None

(* [phi] with every conditional whose condition the ranges settle replaced by
   the branch it takes, and an equation between Boolean terms that thereby
   become formulas read as a formula ((= true f) as f). *)
let rec fold_term range (t : Term.t) =
  match t with
  | Term.FunApp (T_bool.IfThenElse, [ c; a; b ], info) -> (
      let c = fold_term range c in
      match Option.bind (formula_of_term c) (fun f -> settle range f) with
      | Some true -> fold_term range a
      | Some false -> fold_term range b
      | None ->
          Term.mk_fsym_app ~info T_bool.IfThenElse
            [ c; fold_term range a; fold_term range b ])
  | Term.FunApp (T_bool.Formula f, [], info) ->
      Term.mk_fsym_app ~info (T_bool.Formula (fold_formula range f)) []
  | Term.FunApp (sym, args, info) ->
      Term.mk_fsym_app ~info sym (List.map (fold_term range) args)
  | _ -> t

and fold_formula range (phi : Formula.t) =
  match phi with
  | Formula.Atom
      ( Atom.App (Predicate.Psym ((T_bool.Eq | T_bool.Neq) as sym), [ a; b ], ai),
        info ) -> (
      let a = fold_term range a and b = fold_term range b in
      let polar f = match sym with T_bool.Eq -> f | _ -> Formula.mk_neg f in
      match (formula_of_term a, formula_of_term b) with
      | Some (Formula.Atom (Atom.True _, _)), Some f
      | Some f, Some (Formula.Atom (Atom.True _, _)) ->
          polar f
      | Some (Formula.Atom (Atom.False _, _)), Some f
      | Some f, Some (Formula.Atom (Atom.False _, _)) ->
          polar (Formula.mk_neg f)
      | _ -> Formula.mk_atom ~info (Atom.mk_psym_app ~info:ai sym [ a; b ]))
  | Formula.Atom (Atom.App (p, args, ai), info) ->
      Formula.mk_atom ~info
        (Atom.mk_app ~info:ai p (List.map (fold_term range) args))
  | Formula.UnaryOp (op, f, info) ->
      Formula.mk_unop ~info op (fold_formula range f)
  | Formula.BinaryOp (op, a, b, info) ->
      Formula.mk_binop ~info op (fold_formula range a) (fold_formula range b)
  | _ -> phi

(* A line's S-expression with every comparison brought to a normal form,
   (op L) for (op a b) with L the linear form of a - b (its variables, each
   an atom or a (prev X), sorted with their coefficients, then the constant),
   so that two bodies that differ only in how their arithmetic is written
   compare equal: (- (+ x 4294967296) 4294967296) and x. *)
let canonical =
  let module M = Map.Make (String) in
  let rec lin = function
    | Atom s -> (
        match Z.of_string s with
        | z -> Some (M.empty, z)
        | exception Invalid_argument _ -> Some (M.singleton s Z.one, Z.zero))
    | List [ Atom "prev"; Atom _ ] as v ->
        Some (M.singleton (string_of_sexp v) Z.one, Z.zero)
    | List [ Atom "+"; a; b ] -> combine Z.one a b
    | List [ Atom "-"; a; b ] -> combine Z.minus_one a b
    | List [ Atom "-"; a ] -> Option.map (scale Z.minus_one) (lin a)
    | List [ Atom "*"; a; b ] -> (
        match (lin a, lin b) with
        | Some (ma, c), Some l when M.is_empty ma -> Some (scale c l)
        | Some l, Some (mb, c) when M.is_empty mb -> Some (scale c l)
        | _ -> None)
    | _ -> None
  and scale c (m, k) = (M.map (Z.mul c) m, Z.mul c k)
  and combine sign a b =
    match (lin a, lin b) with
    | Some (ma, ka), Some lb ->
        let mb, kb = scale sign lb in
        Some
          ( M.union (fun _ x y -> Some (Z.add x y)) ma mb
            |> M.filter (fun _ c -> Z.sign c <> 0),
            Z.add ka kb )
    | _ -> None
  in
  let rec canon = function
    | List [ (Atom ("<=" | ">=" | "<" | ">" | "=" | "distinct") as op); a; b ]
      as e -> (
        match lin (List [ Atom "-"; a; b ]) with
        | Some (m, k) ->
            List
              [
                op;
                List
                  (List.map
                     (fun (x, c) -> List [ Atom x; Atom (Z.to_string c) ])
                     (M.bindings m)
                  @ [ Atom (Z.to_string k) ]);
              ]
        | None -> e)
    | List l -> List (List.map canon l)
    | e -> e
  in
  canon

let rec conjuncts (phi : Formula.t) =
  match phi with
  | Formula.BinaryOp (Formula.And, a, b, _) -> conjuncts a @ conjuncts b
  | _ -> [ phi ]

(* The parameters [phi] mentions, each once, in order of first mention,
   those in the conditions and both branches of a conditional included (a
   condition's variables decide which branch is taken). *)
let mentioned (phi : Formula.t) =
  let seen = ref [] in
  let rec in_term (t : Term.t) =
    match t with
    | Term.Var (Ident.Tvar x, _, _) ->
        if not (List.mem x !seen) then seen := x :: !seen
    | Term.FunApp (T_bool.Formula f, [], _) -> in_formula f
    | Term.FunApp (_, args, _) -> List.iter in_term args
    | _ -> ()
  and in_formula (phi : Formula.t) =
    match phi with
    | Formula.Atom (Atom.App (_, args, _), _) -> List.iter in_term args
    | Formula.UnaryOp (_, f, _) -> in_formula f
    | Formula.BinaryOp (_, a, b, _) ->
        in_formula a;
        in_formula b
    | _ -> ()
  in
  in_formula phi;
  List.rev !seen

(* One conjunct of the solution, over C variables, weakened for the two
   holders of a C value (Int mode) unless [weaken] is false, when each C
   value stands for its own holder.  [params] gives each parameter the C
   variable it holds and how the line refers to that variable's value: its
   name, or (prev NAME) for its value at an earlier visit. *)
let conjunct ?(weaken = true) (params : (string * (Cmap.var * sexp)) list) phi =
  let xs = mentioned phi in
  let vars =
    List.map
      (fun x ->
        match List.assoc_opt x params with
        | Some v -> (x, v)
        | None -> skip "%s holds no C variable" x)
      xs
  in
  if weaken && List.length vars > max_vars then
    skip "more than %d variables" max_vars;
  List.iter
    (fun (_, ((v : Cmap.var), _)) ->
      if v.ctype.width >= 64 then skip "%s is a 64-bit variable" v.name)
    vars;
  let k = if weaken then List.length vars else 0 in
  (* the range of each parameter's holder under [mask]: the C type's range,
     or, for the second holder, that of a value moved by 2^N (a negative
     signed value plus 2^N, an unsigned one at or above 2^(N-1) minus 2^N) *)
  let range mask x =
    let rec find i = function
      | [] -> None
      | (y, ((v : Cmap.var), _)) :: rest ->
          if String.equal x y then
            let n = v.ctype.width in
            let full = Z.shift_left Z.one n
            and half = Z.shift_left Z.one (n - 1) in
            let second = mask land (1 lsl i) <> 0 in
            Some
              (match (v.ctype.signed, second) with
              | true, false -> (Z.neg half, Z.pred half)
              | true, true -> (Z.sub full half, Z.pred full)
              | false, false -> (Z.zero, Z.pred full)
              | false, true -> (Z.sub half full, Z.minus_one))
          else find (i + 1) rest
    in
    find 0 vars
  in
  let disjunct mask =
    let phi = fold_formula (range mask) phi in
    let holders, guards =
      List.split
        (List.mapi
           (fun i (x, ((v : Cmap.var), c)) ->
             if mask land (1 lsl i) = 0 then ((x, c), [])
             else
               let n = v.ctype.width in
               let full = Z.shift_left Z.one n
               and half = Z.shift_left Z.one (n - 1) in
               if v.ctype.signed then
                 ( (x, List [ Atom "+"; c; num full ]),
                   [ List [ Atom "<"; c; num Z.zero ] ] )
               else
                 ( (x, List [ Atom "-"; c; num full ]),
                   [ List [ Atom ">="; c; num half ] ] ))
           vars)
    in
    (formula (fun x -> List.assoc x holders) phi, List.concat guards)
  in
  let vars = List.map (fun (x, (v, _)) -> (x, v)) vars in
  (* The guards of the 2^k disjuncts together cover every C state, so when
     every disjunct has the same body (a conjunct whose holders are read only
     through conditionals settled above, each of which reads the C value the
     same way whichever holder it is given) the disjunction is that body. *)
  match List.init (1 lsl k) disjunct with
  | [ (body, []) ] -> (body, vars)
  | (body, _) :: rest
    when let c = canonical body in
         List.for_all (fun (b, _) -> canonical b = c) rest ->
      (* the first disjunct gives every parameter its C value itself *)
      (body, vars)
  | ds ->
      ( List
          (Atom "or"
          :: List.map
               (fun (body, guards) ->
                 match guards with
                 | [] -> body
                 | gs -> List ((Atom "and" :: gs) @ [ body ]))
               ds),
        vars )

(** a thread of a program that creates threads, whatever the verdict: the thread
    that creates it and the location of that pthread_create call ([None] for
    main, or a call without a location), and the locations of the calls of
    reach_error it can make *)
type line =
  | Invariant of {
      point : Cmap.point;
      vars : Cmap.var list;
      expr : sexp;
      dropped : string list;
    }
  | Transition of {
      point : Cmap.point;
      vars : Cmap.var list;
      expr : sexp;
      dropped : string list;
    }
  | State of { point : Cmap.point; vars : Cmap.var list; expr : sexp }
  | Cycle of { point : Cmap.point; vars : Cmap.var list; expr : sexp }
      (** one round's visit of a loop head on a non-terminating execution, its
          values there, or [true] (no vars) when any visit will do *)
  | Round_loop of { point : Cmap.point }
      (** a located loop head the round of a non-terminating lasso visits, one
          line per loop, in the order of its first visit in the round *)
  | End of { func : string; caller : string option }
      (** the function a NO's path ends in, where the violation is reached from,
          and [caller], when the path says, the nearest function other than
          [func] on the chain of calls that led to that step: a check helper
          called from several functions is located by it *)
  | Error_event of string
      (** the label of the labelled error event a NO's path reaches (its last
          step is that event's predicate) *)
  | Skipped of { point : Cmap.point; reason : string }
  | Thread_create of { thread : int; child : int; loc : int * int }
      (** on a NO's path of a program that creates threads: [thread] calls
          pthread_create at [loc] (the call's debug location) and so creates
          [child] *)
  | Thread_step of { thread : int; loc : int * int; before : (int * int) list }
      (** [thread] has run up to the instruction at [loc] and not yet past it,
          while every other thread stands where the lines before put it;
          [before] are the locations of the instructions it can have run just
          before (Cmap.site) *)
  | Thread_error of { thread : int; loc : (int * int) option }
      (** the violation is reached by [thread], at the call of reach_error at
          [loc] when it is known *)
  | Thread_at of { thread : int; loc : int * int }
      (** at the state the violation is reached from, [thread] stands at the
          instruction at [loc], not yet run; one line per thread whose position
          there has a location, whether or not a step line put it there (a path
          over an optimized problem moves several threads at once, which gives
          no step line) *)
  | Thread of {
      thread : int;
      created : (int * (int * int)) option;
      errors : (int * int) list;
    }
  | Thread_invariant of {
      thread : int;
      loc : int * int;
      before : (int * int) list;
      inv : (Cmap.var list * sexp, string) result;
    }
      (** for a YES of a program that creates threads: whenever [thread] stands
          just before the instruction at [loc] (a site, Cmap), [Ok (vars, expr)]
          holds of the globals [vars]; no other thread writes one of them
          unordered with that point, so reading them there is no data race.
          [before] are the locations of the instructions it can run just before,
          as for a step line. [Error reason] when nothing can be said there *)

let current (point : Cmap.point) =
  List.map (fun (x, (v : Cmap.var)) -> (x, (v, Atom v.name))) point.params

let earlier (point : Cmap.point) =
  List.map
    (fun (x, (v : Cmap.var)) ->
      (Certificate.prev_name x, (v, List [ Atom "prev"; Atom v.name ])))
    point.params

(* The line for one loop head, from a formula over [params] (the
   predicate's parameters under the names the translation gave them, with
   the C value each stands for), built by [make] from what is kept. *)
let of_formula ?weaken ?(loop_only = false) make (mode : Cmap.mode)
    (point : Cmap.point) params phi =
  match (mode, point.loc) with
  | Bv, _ -> Skipped { point; reason = "a bit-vector solution" }
  | _, None when loop_only ->
      Skipped { point; reason = "the IR gives no loop location" }
  | _, None when point.start = None && not point.entry ->
      Skipped { point; reason = "the IR gives no location" }
  | Int, _ ->
      let kept, dropped =
        List.fold_left
          (fun (kept, dropped) c ->
            match conjunct ?weaken params c with
            | e -> (e :: kept, dropped)
            | exception Skip reason -> (kept, reason :: dropped))
          ([], []) (conjuncts phi)
      in
      let kept = List.rev kept and dropped = List.rev dropped in
      if kept = [] then
        Skipped
          {
            point;
            reason =
              (match dropped with
              | [] -> "no conjunct"
              | r :: _ -> "no conjunct can be written over C variables: " ^ r);
          }
      else
        let vars =
          List.fold_left
            (fun acc (_, vs) ->
              List.fold_left
                (fun acc (_, v) -> if List.memq v acc then acc else v :: acc)
                acc vs)
            [] kept
          |> List.rev
        in
        let expr =
          match List.map fst kept with
          | [ e ] -> e
          | es -> List (Atom "and" :: es)
        in
        make ~vars ~expr ~dropped

(* The invariant line of one loop head, from its predicate's solution. *)
let of_solution mode point phi =
  of_formula
    (fun ~vars ~expr ~dropped -> Invariant { point; vars; expr; dropped })
    mode point (current point) phi

(* The transition line of one termination loop head, from its predicate's
   transition: a formula over its parameters and their earlier copies,
   written over the C values as if each were its own holder, without the
   two-holder weakening (see the header). *)
let of_transition mode point phi =
  of_formula ~weaken:false ~loop_only:true
    (fun ~vars ~expr ~dropped -> Transition { point; vars; expr; dropped })
    mode point
    (current point @ earlier point)
    phi

(* The value [z] a holder of the C type [t] has, read back as that type's
   value, when the holder lies in [-2^(N-1), 2^N) (Int mode). *)
let c_value (t : Cmap.ctype) z =
  let full = Z.shift_left Z.one t.width
  and half = Z.shift_left Z.one (t.width - 1) in
  let v =
    if t.signed && Z.geq z half then Z.sub z full
    else if (not t.signed) && Z.sign z < 0 then Z.add z full
    else z
  in
  let lo, hi =
    if t.signed then (Z.neg half, Z.pred half) else (Z.zero, Z.pred full)
  in
  if Z.geq v lo && Z.leq v hi then Some v else None

(* The value a bit-vector constant of [size] bits holds as the C type [t]:
   its bit pattern read as [t] reads it, two's complement when [t] is
   signed (Bv mode).  [None] when the widths differ. *)
let c_value_of_bits (t : Cmap.ctype) size z =
  match size with
  | Some n when n <> t.width -> None
  | _ ->
      let full = Z.shift_left Z.one t.width
      and half = Z.shift_left Z.one (t.width - 1) in
      let bits = Z.erem z full in
      Some (if t.signed && Z.geq bits half then Z.sub bits full else bits)

(* The state line of one visit of a loop head on a NO's path, from its
   parameters' values (integers in Int mode, bit-vector constants in Bv
   mode); [None] when no value is that of a C variable. *)
let of_state (mode : Cmap.mode) (point : Cmap.point)
    (args : (Ident.tvar * Term.t) list) =
  match point.loc with
  | None -> None
  | Some _ -> (
      let eqs =
        List.filter_map
          (fun (Ident.Tvar x, value) ->
            let c =
              match (mode, List.assoc_opt x point.params, value) with
              | Int, Some (v : Cmap.var), Term.FunApp (T_int.Int z, [], _)
                when v.ctype.width < 64 ->
                  Option.map (fun c -> (v, c)) (c_value v.ctype z)
              | ( Bv,
                  Some (v : Cmap.var),
                  Term.FunApp (T_bv.BVNum (size, z), [], _) )
                when v.ctype.width < 64 ->
                  Option.map (fun c -> (v, c)) (c_value_of_bits v.ctype size z)
              | _ -> None
            in
            Option.map
              (fun ((v : Cmap.var), c) ->
                (v, List [ Atom "="; Atom v.name; num c ]))
              c)
          args
      in
      match eqs with
      | [] -> None
      | _ ->
          let vars = List.map fst eqs in
          let expr =
            match List.map snd eqs with
            | [ e ] -> e
            | es -> List (Atom "and" :: es)
          in
          Some (State { point; vars; expr }))

let string_of_ctype (t : Cmap.ctype) =
  Printf.sprintf "%s %d" (if t.signed then "signed" else "unsigned") t.width

let string_of_line line =
  let loc (p : Cmap.point) =
    (match (p.loc, p.start) with
      | Some (l, c), _ -> Printf.sprintf "(loc %d %d) " l c
      | None, Some (l, c) ->
          Printf.sprintf "(at %d %d (before%s)) " l c
            (String.concat ""
               (List.map (fun (l, c) -> Printf.sprintf " (%d %d)" l c) p.before))
      | None, None -> "")
    ^ (if p.entry && p.loc = None then "(entry) " else "")
    ^ Printf.sprintf "(function %s)" (quote p.func)
  in
  let vars vs =
    String.concat ""
      (List.map
         (fun (v : Cmap.var) ->
           Printf.sprintf " (%s %s%s)" v.name (string_of_ctype v.ctype)
             (if v.global then " global" else ""))
         vs)
  in
  match line with
  | Invariant { point; vars = vs; expr; _ } ->
      Printf.sprintf "(invariant %s (vars%s) %s)" (loc point) (vars vs)
        (string_of_sexp expr)
  | Transition { point; vars = vs; expr; _ } ->
      Printf.sprintf "(transition %s (vars%s) %s)" (loc point) (vars vs)
        (string_of_sexp expr)
  | State { point; vars = vs; expr } ->
      Printf.sprintf "(state %s (vars%s) %s)" (loc point) (vars vs)
        (string_of_sexp expr)
  | Cycle { point; vars = vs; expr } ->
      Printf.sprintf "(cycle %s (vars%s) %s)" (loc point) (vars vs)
        (string_of_sexp expr)
  | Round_loop { point } -> Printf.sprintf "(round-loop %s)" (loc point)
  | End { func; caller = None } ->
      Printf.sprintf "(end (function %s))" (quote func)
  | End { func; caller = Some c } ->
      Printf.sprintf "(end (function %s) (caller %s))" (quote func) (quote c)
  | Error_event label -> Printf.sprintf "(error-event %s)" (quote label)
  | Skipped { point; reason } ->
      Printf.sprintf "(skipped %s %s)" (loc point) (quote reason)
  | Thread_create { thread; child; loc = l, c } ->
      Printf.sprintf "(thread-create (thread %d) (child %d) (loc %d %d))" thread
        child l c
  | Thread_step { thread; loc = l, c; before } ->
      Printf.sprintf "(thread-step (thread %d) (loc %d %d) (before%s))" thread l
        c
        (String.concat ""
           (List.map (fun (l, c) -> Printf.sprintf " (%d %d)" l c) before))
  | Thread_error { thread; loc } ->
      Printf.sprintf "(thread-error (thread %d)%s)" thread
        (match loc with
        | Some (l, c) -> Printf.sprintf " (loc %d %d)" l c
        | None -> "")
  | Thread_at { thread; loc = l, c } ->
      Printf.sprintf "(thread-at (thread %d) (loc %d %d))" thread l c
  | Thread_invariant { thread; loc = l, c; before; inv } ->
      Printf.sprintf "(thread-invariant (thread %d) (loc %d %d) (before%s) %s)"
        thread l c
        (String.concat ""
           (List.map (fun (l, c) -> Printf.sprintf " (%d %d)" l c) before))
        (match inv with
        | Ok (vs, expr) ->
            Printf.sprintf "(vars%s) %s" (vars vs) (string_of_sexp expr)
        | Error reason -> Printf.sprintf "(skipped %s)" (quote reason))
  | Thread { thread; created; errors } ->
      Printf.sprintf "(thread (index %d) (errors%s)%s)" thread
        (String.concat ""
           (List.map (fun (l, c) -> Printf.sprintf " (%d %d)" l c) errors))
        (match created with
        | Some (k, (l, c)) ->
            Printf.sprintf " (created-by %d (loc %d %d))" k l c
        | None -> "")

(* The lines for every loop head of [map], from [solution]: a predicate's
   name -> its solution, over its parameters as the translation named them.
   A loop head whose predicate the solution lacks gets a [Skipped] line. *)
let lines (map : Cmap.t) (solution : string -> Formula.t option) =
  List.map
    (fun (point : Cmap.point) ->
      match solution point.pred with
      | Some sol -> of_solution map.mode point sol
      | None -> Skipped { point; reason = "the solution has no " ^ point.pred })
    map.points

(* The lines of a non-terminating execution, the stem then the round
   repeated forever (Certificate.Cycles): a state line per visit of a
   located loop head in the stem, then the round's cycle lines, which the
   composer writes as cycle segments, each part of the execution ending at
   the first evaluation of its loop's location after the previous part.
   - The round's located visits, in order, each with its values, when no
     loop head of the round is visited in the stem: after the stem's
     waypoints (the first visit of each of its loops) the next evaluation
     of the first such location is the round's own, and every round repeats
     the same visits with the same values (a replayed lasso).
   - One cycle line with [true] at the round's first located loop head
     otherwise: a stem visit of that loop at another value would end the
     first part early and break the alignment of values, while a visit with
     no constraint always passes and the round passes that loop head every
     time round.  Likewise when a visit's values cannot be written.
   - For a cycle head alone ([cycle = []], the stem's last step a loop head
     without values) one cycle line with [true] there: the execution
     passes it infinitely often.
   - When the round passes no loop head (a loop made of gotos, a do loop, a
     recursion), a cycle line with [true] at each of its points that the
     map places, in the round's order: the round passes each every time.
   No line when the round passes no placed point: a non-termination
   witness without a cycle segment is not one.
   Every stem visit of a located loop head has its state line ([true] when
   no value can be written), and a round through loop statements is followed
   by one round-loop line per loop it visits, so that the composer can tell
   each evaluation of a loop's condition and which loops the round stays
   in. *)
let of_cycles (map : Cmap.t) (stem : Certificate.step list)
    (cycle : Certificate.step list) =
  let located_by ok steps =
    List.filter_map
      (fun ({ pred = Ident.Pvar name; args; _ } : Certificate.step) ->
        match
          List.find_opt
            (fun (p : Cmap.point) -> String.equal p.pred name && ok p)
            map.points
        with
        | Some point -> Some (point, args)
        | None -> None)
      steps
  in
  let located = located_by (fun p -> p.loc <> None)
  and placed =
    located_by (fun p -> p.loc <> None || p.start <> None || p.entry)
  in
  let anywhere (point : Cmap.point) =
    Cycle { point; vars = []; expr = Atom "true" }
  in
  (* a stem visit of a located loop head: its values, or [true] when none
     can be written, so that every visit has its line *)
  let stem_state ((point : Cmap.point), args) =
    match of_state map.mode point args with
    | Some l -> l
    | None -> State { point; vars = []; expr = Atom "true" }
  in
  let round_loops () =
    let rec distinct seen = function
      | [] -> []
      | ((p : Cmap.point), _) :: rest ->
          if List.mem p.pred seen then distinct seen rest
          else Round_loop { point = p } :: distinct (p.pred :: seen) rest
    in
    distinct [] (located cycle)
  in
  match cycle with
  | [] -> (
      let last = match List.rev stem with last :: _ -> [ last ] | [] -> [] in
      match (located last, placed last) with
      | (point, _) :: _, _ | [], (point, _) :: _ -> [ anywhere point ]
      | [], [] -> [])
  | _ when located cycle = [] -> (
      (* a round through no loop statement (a goto loop, a do loop, a
         recursion): a cycle line with [true] at each point of the round the
         map places, in the round's order, which the round passes every
         time; the composer keeps those it can put before a statement *)
      match placed cycle with
      | [] -> []
      | round ->
          let rec distinct seen = function
            | [] -> []
            | ((p : Cmap.point), _) :: rest ->
                if List.mem p.pred seen then distinct seen rest
                else anywhere p :: distinct (p.pred :: seen) rest
          in
          List.map stem_state (located stem) @ distinct [] round)
  | _ -> (
      let in_stem = located stem and in_round = located cycle in
      let states = List.map stem_state in_stem in
      match in_round with
      | [] -> []
      | (first, _) :: _ -> (
          let seen_in_stem =
            List.exists
              (fun ((p : Cmap.point), _) ->
                List.exists
                  (fun ((q : Cmap.point), _) -> String.equal p.pred q.pred)
                  in_stem)
              in_round
          in
          let exact =
            if seen_in_stem then None
            else
              List.fold_right
                (fun ((point : Cmap.point), args) acc ->
                  match (acc, of_state map.mode point args) with
                  | Some rest, Some (State { point; vars; expr }) ->
                      Some (Cycle { point; vars; expr } :: rest)
                  | _ -> None)
                in_round (Some [])
          in
          states
          @
          (match exact with
          | Some cycles -> cycles
          | None -> [ anywhere first ])
          @ round_loops ()))

(* The tuple of positions a predicate of the product stands for, one per
   thread of [n], and the owner of the atomic region ([-1]: none), from its
   name [<prefix>_<p0>_..._<pn-1>_a<owner+1>] (Cmap); [None] for a name of
   another shape, such as a predicate of the loop form. *)
let tuple n (Ident.Pvar name) =
  match List.rev (String.split_on_char '_' name) with
  | owner :: rest
    when List.length rest = n + 1 && String.length owner > 1 && owner.[0] = 'a'
    -> (
      match
        int_of_string_opt (String.sub owner 1 (String.length owner - 1))
      with
      | Some o -> Some (Array.of_list (List.tl (List.rev rest)), o - 1)
      | None -> None)
  | _ -> None

(* The lines of a NO's path of a program that creates threads, from the
   product's tuples along it.  Between two consecutive tuples of the path
   one thread ran; it is the one whose position changed, other than the
   threads that went from not created to created, each of which gives a
   create line for its creator (Cmap.thread), in the order of the path.
   When it is one thread, and its new position is a site with a location,
   a step line says that it reached that instruction there.  A step at
   which no single thread is seen to move (a thread whose segment came back
   to the same position) says nothing more: no line.  The violating thread
   is read off the tuple the violation is reached from ([violated_in], else
   the path's last step): the thread standing at a call of reach_error,
   else the owner of the atomic region, inside which a call of reach_error
   is no position of its own; with neither, no error line.  Before it, a
   position line per thread that stands at a site with a location in that
   tuple. *)
let thread_lines (map : Cmap.t) (path : Certificate.step list) violated_in =
  let threads = Array.of_list map.threads in
  let n = Array.length threads in
  let site k p =
    List.find_opt
      (fun (s : Cmap.site) -> String.equal s.site p)
      threads.(k).sites
  in
  let tuples =
    List.filter_map
      (fun (s : Certificate.step) ->
        Option.map (fun t -> (s.pred, t)) (tuple n s.pred))
      path
  in
  let indices = List.init n Fun.id in
  let rec moves = function
    | (_, (a, _)) :: ((_, (b, _)) :: _ as rest) ->
        let created =
          List.filter
            (fun j -> String.equal a.(j) "n" && not (String.equal b.(j) "n"))
            indices
        in
        let creates =
          List.filter_map
            (fun j ->
              match (threads.(j).creator, threads.(j).created_at) with
              | Some k, Some loc ->
                  Some (Thread_create { thread = k; child = j; loc })
              | _ -> None)
            created
        in
        let step =
          match
            List.filter
              (fun k ->
                (not (List.mem k created)) && not (String.equal a.(k) b.(k)))
              indices
          with
          | [ k ] -> (
              match site k b.(k) with
              | Some { sloc = Some loc; before; _ } ->
                  [ Thread_step { thread = k; loc; before } ]
              | _ -> [])
          | _ -> []
        in
        creates @ step @ moves rest
    | _ -> []
  in
  let error =
    let at =
      match violated_in with
      | Some p ->
          List.find_opt (fun (q, _) -> Stdlib.( = ) q p) (List.rev tuples)
      | None -> (
          match List.rev tuples with last :: _ -> Some last | [] -> None)
    in
    match at with
    | None -> []
    | Some (_, (pcs, owner)) -> (
        List.filter_map
          (fun k ->
            match site k pcs.(k) with
            | Some { sloc = Some loc; _ } ->
                Some (Thread_at { thread = k; loc })
            | _ -> None)
          indices
        @
        match
          List.find_map
            (fun k ->
              match site k pcs.(k) with
              | Some { error = true; sloc; _ } -> Some (k, sloc)
              | _ -> None)
            indices
        with
        | Some (thread, loc) -> [ Thread_error { thread; loc } ]
        | None ->
            if owner >= 0 && owner < n then
              [ Thread_error { thread = owner; loc = None } ]
            else [])
  in
  moves tuples @ error

(* A weakening of [phi] (of its negation when [pos] is false) in which every
   atom either can be written over [keep]'s parameters (formula) or is
   replaced by true: [phi] is read in negation normal form, where each atom
   occurs positively, so making an atom true makes the formula weaker.  A
   subformula outside the connectives [formula] reads (a quantifier, a let)
   is an atom here. *)
let rec weaken keep pos (phi : Formula.t) =
  let holder x = if keep x then Atom x else skip "%s may not be read" x in
  match phi with
  | Formula.BinaryOp (Formula.And, a, b, _) ->
      (if pos then Formula.and_of else Formula.or_of)
        [ weaken keep pos a; weaken keep pos b ]
  | Formula.BinaryOp (Formula.Or, a, b, _) ->
      (if pos then Formula.or_of else Formula.and_of)
        [ weaken keep pos a; weaken keep pos b ]
  | Formula.BinaryOp (Formula.Imply, a, b, _) ->
      (if pos then Formula.or_of else Formula.and_of)
        [ weaken keep (not pos) a; weaken keep pos b ]
  | Formula.BinaryOp (Formula.Iff, a, b, _) ->
      weaken keep pos
        (Formula.mk_and (Formula.mk_imply a b) (Formula.mk_imply b a))
  | Formula.UnaryOp (Formula.Not, f, _) -> weaken keep (not pos) f
  | _ -> (
      match formula holder phi with
      | _ -> if pos then phi else Formula.mk_neg phi
      | exception Skip _ -> Formula.mk_true ())

(* [expr] with its ground arithmetic and comparisons evaluated, its
   conjunctions and disjunctions flattened, their constant and repeated
   members dropped (and a conjunction with a false member false, a
   disjunction with a true one true), and [not] of a constant evaluated: an
   equivalent expression, often much smaller where a holder's two cases have
   been substituted constants. *)
let rec simplify expr =
  let numeral a =
    if a <> "" && String.for_all (fun c -> c >= '0' && c <= '9') a then
      Some (Z.of_string a)
    else None
  in
  let value = function
    | Atom a -> numeral a
    | List [ Atom "-"; Atom a ] -> Option.map Z.neg (numeral a)
    | _ -> None
  in
  let bool b = Atom (if b then "true" else "false") in
  match expr with
  | List (Atom (("and" | "or") as op) :: es) -> (
      let unit, zero =
        if op = "and" then ("true", "false") else ("false", "true")
      in
      let es =
        List.concat_map
          (fun e ->
            match simplify e with
            | List (Atom o :: fs) when o = op -> fs
            | f -> [ f ])
          es
      in
      if List.mem (Atom zero) es then Atom zero
      else
        let es =
          List.fold_left
            (fun acc e ->
              if e = Atom unit || List.mem e acc then acc else acc @ [ e ])
            [] es
        in
        match es with [] -> Atom unit | [ e ] -> e | es -> List (Atom op :: es))
  | List [ Atom "not"; e ] -> (
      match simplify e with
      | Atom "true" -> Atom "false"
      | Atom "false" -> Atom "true"
      | List [ Atom "not"; f ] -> f
      | f -> List [ Atom "not"; f ])
  | List [ Atom (("+" | "-" | "*") as op); a; b ] -> (
      let a = simplify a and b = simplify b in
      match (value a, value b) with
      | Some x, Some y ->
          num
            (match op with
            | "+" -> Z.add x y
            | "-" -> Z.sub x y
            | _ -> Z.mul x y)
      | _ -> List [ Atom op; a; b ])
  | List [ Atom (("mod" | "rem") as op); a; b ] -> (
      let a = simplify a and b = simplify b in
      match (value a, value b) with
      | Some x, Some y when Z.sign y > 0 ->
          num (if op = "mod" then Z.erem x y else Z.rem x y)
      | _ -> List [ Atom op; a; b ])
  | List [ Atom (("=" | "distinct" | "<=" | "<" | ">=" | ">") as op); a; b ]
    -> (
      let a = simplify a and b = simplify b in
      match (value a, value b) with
      | Some x, Some y ->
          bool
            (match op with
            | "=" -> Z.equal x y
            | "distinct" -> not (Z.equal x y)
            | "<=" -> Z.leq x y
            | "<" -> Z.lt x y
            | ">=" -> Z.geq x y
            | _ -> Z.gt x y)
      | _ -> List [ Atom op; a; b ])
  | e -> e

(* The invariant lines of a YES of a program that creates threads, one per
   site with a location of each thread, from [invariants] (a predicate of
   the product -> its invariant, over its parameters; the product's
   predicates are [map.preds], whether the certificate has an invariant for
   them or not).

   When thread [k] stands just before the site [p], the product is in a
   state of one of the predicates whose tuple has [k] at [p], so the
   disjunction of their invariants holds of the globals there.  Each is
   first weakened to the globals [k] may read at [p] without a data race:
   those the map names a C variable for ([map.globals]) and that no other
   thread can write unordered with [p], that is, every write into it is
   made
   - by [k] itself (sequenced with [p]);
   - by a thread [k] has joined on every path to [p] (Cmap.site's
     [joined]: its writes happen before the join);
   - by a strict ancestor [j] of [k] in the tree of creations, at a site
     where [j]'s child on the way to [k] is not created yet in every tuple
     the product has with [j] there (the write is sequenced before that
     child's creation, which happens before everything [k] does), and the
     product has such a tuple: a write with no position of its own (a left
     mover under [concurrent_reduction], a step inside the atomic region)
     says nothing of when it is made, so it counts as unordered.
   Under [concurrent_reduction] the product's tuples are states where every
   thread stands at a segment boundary, not every reachable state; a state
   with [k] at [p] has a matching tuple (the other threads' unfinished
   segments completed or not yet begun), and the globals kept above take
   the same values in both, since no unfinished segment of another thread
   writes them.
   The tuples that put [k] just before [p] are those with [k] at [p], and,
   for the first instruction of a block, those with [k] at the block's head.
   A predicate the certificate has no invariant for makes the line skipped:
   that tuple may hold any state.  So does a site no tuple puts [k] at: it
   is not thereby unreachable, since a step made while its thread holds the
   atomic region has no position of its own.  Assumed, not checked: an
   instruction is reached either always or never inside the atomic region,
   so a site with tuples has one for every way of reaching it. *)
let thread_invariants (map : Cmap.t)
    (invariants : (Ident.pvar, Formula.t) Core.Map.Poly.t) =
  let threads = Array.of_list map.threads in
  let n = Array.length threads in
  let tuples =
    List.filter_map
      (fun p ->
        Option.map
          (fun (pcs, _) -> (Ident.Pvar p, pcs))
          (tuple n (Ident.Pvar p)))
      map.preds
  in
  (* (thread, position) -> the predicates whose tuple has the thread there *)
  let at = (* global-ok: local to one call *) Hashtbl.create 64 in
  List.iter
    (fun (p, pcs) -> Array.iteri (fun k pos -> Hashtbl.add at (k, pos) p) pcs)
    tuples;
  let rec chain k acc =
    match threads.(k).creator with
    | Some c -> chain c ((c, k) :: acc)
    | None -> acc
  in
  let readable k (site : Cmap.site) =
    (* each ancestor of [k] with its child on the way to [k] *)
    let ancestors = chain k [] in
    let ordered j (w : Cmap.site) =
      j = k || List.mem j site.joined
      ||
      match List.assoc_opt j ancestors with
      | Some child ->
          let with_j =
            List.filter (fun (_, pcs) -> String.equal pcs.(j) w.site) tuples
          in
          with_j <> []
          && List.for_all (fun (_, pcs) -> String.equal pcs.(child) "n") with_j
      | None -> false
    in
    List.filter
      (fun (x, _) ->
        Array.for_all
          (fun (th : Cmap.thread) ->
            List.for_all
              (fun (w : Cmap.site) ->
                (not (List.mem x w.writes)) || ordered th.index w)
              th.sites)
          threads)
      map.globals
  in
  List.concat_map
    (fun (th : Cmap.thread) ->
      List.filter_map
        (fun (site : Cmap.site) ->
          Option.map
            (fun loc ->
              let inv =
                let keep = readable th.index site in
                let ps =
                  List.sort_uniq Stdlib.compare
                    (Hashtbl.find_all at (th.index, site.site)
                    @
                    match site.head with
                    | Some h -> Hashtbl.find_all at (th.index, h)
                    | None -> [])
                in
                let point =
                  {
                    Cmap.pred = site.site;
                    func = th.tfunc;
                    loc = Some loc;
                    start = None;
                    before = [];
                    entry = false;
                    params = keep;
                  }
                in
                let parts =
                  List.map
                    (fun p ->
                      Option.map
                        (weaken (fun x -> List.mem_assoc x keep) true)
                        (Core.Map.Poly.find invariants p))
                    ps
                in
                if not site.step then
                  (* a statement some copy starts with an instruction that is
                     no step gets no invariant from the copies that start
                     with one *)
                  Error "the instruction is no step"
                else if ps = [] then
                  Error "no tuple of the product stands there"
                else if List.exists Option.is_none parts then
                  Error "a tuple there has no invariant"
                else
                  let disjuncts =
                    List.sort_uniq
                      (fun a b ->
                        String.compare (Formula.str_of a) (Formula.str_of b))
                      (List.map Option.get parts)
                  in
                  match
                    of_solution map.mode point (Formula.or_of disjuncts)
                  with
                  | Invariant { vars; expr; _ } -> (
                      match simplify expr with
                      | Atom "true" -> Error "only true can be said there"
                      | expr -> Ok (vars, expr))
                  | Skipped { reason; _ } -> Error reason
                  | _ -> Error "no invariant"
              in
              Thread_invariant
                { thread = th.index; loc; before = site.before; inv })
            site.sloc)
        th.sites)
    map.threads

(* The lines a certificate gives the loop heads of [map].  For a YES, per
   loop head, its invariant line, its transition line, or both, and a
   [Skipped] line when the certificate has neither or when the invariant
   cannot be written and there is no transition line; for a NO, one state line
   per visit of a loop head on the path, in the path's order, then the
   function of the violating step (else the path's last step's), or for a
   program that creates threads the lines of [thread_lines]; for a
   non-terminating execution, the lines of [of_cycles]. *)
let lines_of_certificate (map : Cmap.t) (cert : Certificate.t) =
  let find m (point : Cmap.point) =
    Core.Map.Poly.find m (Ident.Pvar point.pred)
  in
  match cert with
  | Holds { invariants; _ } when map.threads <> [] ->
      thread_invariants map invariants
  | Holds { invariants; transitions } ->
      List.concat_map
        (fun (point : Cmap.point) ->
          match (find invariants point, find transitions point) with
          | None, None ->
              [
                Skipped { point; reason = "the solution has no " ^ point.pred };
              ]
          | inv, tr -> (
              let inv = Option.map (of_solution map.mode point) inv
              and tr = Option.map (of_transition map.mode point) tr in
              match (inv, tr) with
              | Some (Skipped _), Some (Transition _ as t) ->
                  (* a skipped line does not say which kind it stands for,
                     and the composer takes one at a loop head for that
                     loop's only line of each kind, which would cost the
                     transition; an invariant with no line still gives the
                     loop none, as a skipped one does *)
                  [ t ]
              | _ -> Option.to_list inv @ Option.to_list tr))
        map.points
  | Fails { path; violated_in } when map.threads <> [] ->
      thread_lines map path violated_in
  | Fails { path; violated_in } ->
      (* A path that reaches a labelled error event ends in a step of the
         event's predicate, whose body is [false]: its label is the error
         reached, and the step that applied it is where the violation is
         reached from, the step the lines below locate. *)
      let violated_in, event =
        let steps = Array.of_list path in
        let n = Array.length steps in
        let rec last_of pred i =
          if i < 0 then None
          else if Stdlib.( = ) steps.(i).Certificate.pred pred then Some i
          else last_of pred (i - 1)
        in
        let event_step =
          match violated_in with
          | Some p when Option.is_some (Certificate.error_event_of_pred p) ->
              last_of p (n - 1)
          | Some _ -> None
          | None ->
              if
                n > 0
                && Option.is_some
                     (Certificate.error_event_of_pred steps.(n - 1).pred)
              then Some (n - 1)
              else None
        in
        match event_step with
        | None -> (violated_in, None)
        | Some i ->
            ( (match steps.(i).parent with
              | Some p when p >= 0 && p < i -> Some steps.(p).pred
              | _ -> None),
              Certificate.error_event_of_pred steps.(i).pred )
      in
      Option.to_list (Option.map (fun l -> Error_event l) event)
      @ List.filter_map
          (fun ({ pred = Ident.Pvar name; args; _ } : Certificate.step) ->
            match
              List.find_opt
                (fun (p : Cmap.point) -> String.equal p.pred name)
                map.points
            with
            | Some point -> of_state map.mode point args
            | None -> None)
          path
      @
      (* the function where the violation is reached: the violating step's
         when the certificate says which, which need not be the last step,
         since the execution can return from callees (whose steps come later
         in the path's order) before it reaches the violation *)
      let at =
        match (violated_in, List.rev path) with
        | Some pred, _ -> Some pred
        | None, last :: _ -> Some last.pred
        | None, [] -> None
      in
      (* The caller: from the last step of the violating predicate (the last
         step when the certificate names none), up its parents (the step
         whose body made each application) to the first step of another
         function.  None when a parent is missing, out of range or the chain
         ends first; the chain strictly decreases, since a parent comes
         before its child in the path. *)
      let steps = Array.of_list path in
      let caller func =
        let rec up i =
          match steps.(i).parent with
          | Some p when p >= 0 && p < i -> (
              match Certificate.function_of_pred steps.(p).pred with
              | Some g when not (String.equal g func) -> Some g
              | Some _ -> up p
              | None -> None)
          | _ -> None
        in
        let rec last i =
          if i < 0 then None
          else
            match at with
            | Some pred when Stdlib.( = ) steps.(i).pred pred -> Some i
            | Some _ -> last (i - 1)
            | None -> None
        in
        Option.bind (last (Array.length steps - 1)) up
      in
      Option.to_list
        (Option.map
           (fun func -> End { func; caller = caller func })
           (Option.bind at Certificate.function_of_pred))
  | Cycles { stem; cycle; _ } -> of_cycles map stem cycle

(* The thread lines of a program that creates threads, one per thread of
   [map], whatever the verdict and the certificate: with them a witness can
   still name the thread that reaches a violation when the certificate has
   no path. *)
let thread_declarations (map : Cmap.t) =
  List.map
    (fun (th : Cmap.thread) ->
      Thread
        {
          thread = th.index;
          created =
            (match (th.creator, th.created_at) with
            | Some k, Some loc -> Some (k, loc)
            | _ -> None);
          errors =
            List.sort_uniq compare
              (List.filter_map
                 (fun (s : Cmap.site) -> if s.error then s.sloc else None)
                 th.sites);
        })
    map.threads

(* What follows the verdict line when the direct frontend built [map]: the
   thread lines of a program that creates threads, then, after a verdict
   whose backend returned its certificate, the certificate's lines, on
   standard output, flushed.  Nothing else otherwise, which a witness reads
   as no invariant or no path.  Shaped as the [after_verdict] of
   [Solver.solve_muclp_lts]. *)
let after_verdict (map : Cmap.t) (_ : Common.Verdict.t)
    (cert : Certificate.t option) =
  let lines =
    thread_declarations map
    @ match cert with Some cert -> lines_of_certificate map cert | None -> []
  in
  List.iter (fun line -> print_endline (string_of_line line)) lines;
  flush stdout
