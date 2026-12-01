(* Explicit-state decision of termination for transition systems whose data
   is only ever compared with constants.

   THE SHAPE ([in_shape]).  Every variable an assignment writes or reads
   (a copy's source) or a guard reads is of the integer sort (unbounded: the abstraction below needs a
   value outside any finite set, which a bit-vector sort does not have), and
   - every assignment is [x := c] (an integer numeral), [x := y] (a copy) or
     [x := n] with [n] a nondeterministic value, unsized or sized (of a C
     type's range, which its name gives);
   - every guard is built with [not], [and], [or], [true] and [false] from
     atoms [t1 = t2] and [t1 <> t2] whose sides are variables or numerals;
     two distinct variables compared and a sized nondeterministic value are
     not both admitted.
   No error, cut-point or Buechi location is named, and every name with the
   nondeterministic prefix is one of the two forms [Problem.mk_nondet] makes.

   THE ABSTRACTION.  Let [C] be the set of the numerals of the system and [f]
   one integer outside [C].  In the shape, a value is observed only by
   comparing it with a member of [C], and copied, so mapping every value
   outside [C] to [f] maps each run to a run with the same control path, and
   every run over [C] and [f] is a run of the system (f is an integer).  So
   the system has an infinite run iff the system read over [C] and [f]
   has one; that system has finitely many configurations (a location and a
   value in [C] or [f] for each variable), and has an infinite run iff a
   cycle of configurations is reachable from the start.  When two variables
   are compared with each other, values outside [C] must be told apart, and
   [f] is replaced by as many distinct integers outside [C] as there are
   variables and nondeterministic slots, which is enough to keep every
   equality between them; a read takes a numeral, a representative another
   variable holds, or the first representative none holds (the others give
   the same runs up to renaming).  A sized
   nondeterministic value takes only the members of [C] in its range, and [f]
   when the range holds an integer outside [C]: the values it can have, each
   outside [C] mapped to [f].  A variable is
   unconstrained at the start, as at every T2 start: it is given a value of
   [C] and [f] when it is first read (a guard reads it, or a copy), which
   is a choice at the start delayed to the first read, so the same runs.  A
   nondeterministic value takes each value of [C] and [f] where it is read;
   each [nondet ()] of the input is its own variable, fresh at every
   execution of its transition, so it is unknown at the start of every
   transition.

   THE SEARCH ([decide]) is a depth-first search over the reachable
   configurations: a successor on the search stack closes a reachable cycle,
   an infinite run (answer: does not terminate); the search finishing with
   none means every run is finite (answer: terminates).  At most
   [max_states] configurations are visited; past that it answers nothing and
   the caller solves the system as it would have.  Exact on the shape, so
   both answers are verdicts of the system, not approximations. *)
open Core
open Ast
open Ast.LogicOld
open Problem

exception Out_of_shape

(* The two forms of a nondeterministic value's name that [Problem.mk_nondet]
   makes: [#nondetN] (unsized) and [#nondetN_<bits>_<s|u>] (sized), [N] a
   decimal number.  A name with the prefix in any other form is not one the
   reader made, and the search cannot tell whether it stands for a value
   drawn afresh at every transition or for one kept across transitions: read
   as the latter, the system has fewer runs, which can turn an infinite run
   into a wrong "terminates".  Such a name is refused wherever it occurs
   ([has_nondet_prefix] below), so every name the search reads with the
   prefix is in one of the two forms. *)
let has_nondet_prefix x = String.is_prefix (Ident.name_of_tvar x) ~prefix:nondet_prefix

let numbered s = (not (String.is_empty s)) && String.for_all s ~f:Char.is_digit

let is_unsized_nondet x =
  let n = Ident.name_of_tvar x in
  String.is_prefix n ~prefix:nondet_prefix
  && numbered (String.drop_prefix n (String.length nondet_prefix))

(* The range of a sized nondeterministic value [#nondetN_<bits>_<s|u>]
   ([Problem.mk_nondet]), when its name gives one *)
let sized_nondet_range x =
  let n = Ident.name_of_tvar x in
  if not (String.is_prefix n ~prefix:nondet_prefix) then None
  else
    match String.split ~on:'_' n with
    | [ base; bits; signed ]
      when numbered (String.drop_prefix base (String.length nondet_prefix)) -> (
        match (Int.of_string_opt bits, signed) with
        | Some b, "s" when b > 0 ->
            Some (Z.neg (Z.shift_left Z.one (b - 1)), Z.pred (Z.shift_left Z.one (b - 1)))
        | Some b, "u" when b > 0 -> Some (Z.zero, Z.pred (Z.shift_left Z.one b))
        | _ -> None)
    | _ -> None

(* a nondeterministic value the search reads: an unsized one, or a sized one
   whose range its name gives *)
let is_nondet x = is_unsized_nondet x || Option.is_some (sized_nondet_range x)

let int_const t =
  match t with Term.FunApp (T_int.Int n, [], _) -> Some n | _ -> const_of t

(* an atom's side: a variable or a numeral *)
type side = SVar of Ident.tvar | SConst of Z.t

(* A variable side must be of the integer sort.  The search reads a variable
   as an unbounded integer: one value outside the numerals always exists, and
   any number of distinct ones.  A bit-vector variable (a T2 file read over
   bit-vectors, TYPE x: bv(1)) has finitely many values, so three 1-bit
   variables compared pairwise unequal have no state at all, while the search
   gave them three distinct values and found a cycle: a loop that never runs
   answered as one that never ends.  A variable named with the
   nondeterministic prefix must be in one of [Problem.mk_nondet]'s two forms
   (above). *)
let side_of t =
  match int_const t with
  | Some n -> SConst n
  | None -> (
      match t with
      | Term.Var (x, T_int.SInt, _) when is_nondet x || not (has_nondet_prefix x) -> SVar x
      | _ -> raise Out_of_shape)

(* the guard language of the shape, with the variables already numbered *)
type guard =
  | GTrue
  | GFalse
  | GEq of side * side
  | GNot of guard
  | GAnd of guard * guard
  | GOr of guard * guard

let rec guard_of phi =
  match phi with
  | Formula.Atom (Atom.True _, _) -> GTrue
  | Formula.Atom (Atom.False _, _) -> GFalse
  | Formula.Atom (Atom.App (Predicate.Psym T_bool.Eq, [ t1; t2 ], _), _) ->
      GEq (side_of t1, side_of t2)
  | Formula.Atom (Atom.App (Predicate.Psym T_bool.Neq, [ t1; t2 ], _), _) ->
      GNot (GEq (side_of t1, side_of t2))
  | Formula.UnaryOp (Formula.Not, phi, _) -> GNot (guard_of phi)
  | Formula.BinaryOp (Formula.And, a, b, _) -> GAnd (guard_of a, guard_of b)
  | Formula.BinaryOp (Formula.Or, a, b, _) -> GOr (guard_of a, guard_of b)
  | _ -> raise Out_of_shape

(* commands of the shape *)
type cmd =
  | CSkip
  | CAssume of guard
  | CConst of Ident.tvar * Z.t
  | CCopy of Ident.tvar * Ident.tvar
  | CSeq of cmd * cmd
  | CChoice of cmd * cmd

let rec cmd_of = function
  | Skip -> CSkip
  | Assume phi -> CAssume (guard_of phi)
  | Subst ((x, s), t) -> (
      (match s with T_int.SInt -> () | _ -> raise Out_of_shape);
      (* a nondeterministic value is never assigned, and a name with its
         prefix in neither form is refused *)
      if has_nondet_prefix x then raise Out_of_shape;
      match int_const t with
      | Some n -> CConst (x, n)
      | None -> (
          match t with
          (* a copy's source must have its target's sort, the integers: the
             search gives the target the source's value, which is a value of
             the abstraction only when the source is read as an unbounded
             integer too (a bit-vector source has finitely many values, and
             a representative outside the numerals may not be one of them).
             The reader builds an assignment's sort from its right side, so
             this holds of every system it makes; the check makes the search
             decline any other rather than rely on that. *)
          | Term.Var (y, T_int.SInt, _)
            when is_nondet y || not (has_nondet_prefix y) ->
              CCopy (x, y)
          | _ -> raise Out_of_shape))
  | Seq (c1, c2) -> CSeq (cmd_of c1, cmd_of c2)
  | Choice (c1, c2) -> CChoice (cmd_of c1, cmd_of c2)

(* the system in the shape, or [None] *)
let in_shape ((s, _, e, c, trans, b) : lts) =
  match (s, e, c, b) with
  | Some s, None, None, None -> (
      try Some (s, List.map trans ~f:(fun (l, cm, l') -> (l, cmd_of cm, l')))
      with Out_of_shape -> None)
  | _ -> None

type verdict = Terminates | Infinite_run

let decide_in_shape ~max_states (lts : lts) =
  match in_shape lts with
  | None -> None
  | Some (start, trans) ->
      (* number the variables and the values: a value is an index into
         [values] (the numerals and then [f]); -1 is "not read yet" *)
      let var_ids = Hashtbl.Poly.create () in
      let nondets = Hashtbl.Poly.create () in
      let consts = Hash_set.Poly.create () in
      let var x =
        if is_nondet x then (
          Hashtbl.set nondets ~key:x ~data:();
          -1)
        else
          match Hashtbl.find var_ids x with
          | Some i -> i
          | None ->
              let i = Hashtbl.length var_ids in
              Hashtbl.set var_ids ~key:x ~data:i;
              i
      in
      let scan_side = function
        | SVar x -> ignore (var x : int)
        | SConst n -> Hash_set.add consts n
      in
      (* whether some atom compares two distinct variables *)
      let var_var = ref false in
      let rec scan_g = function
        | GTrue | GFalse -> ()
        | GEq (a, b) ->
            (match (a, b) with
            | SVar x, SVar y when not (Ident.tvar_equal x y) -> var_var := true
            | _ -> ());
            scan_side a;
            scan_side b
        | GNot g -> scan_g g
        | GAnd (a, b) | GOr (a, b) ->
            scan_g a;
            scan_g b
      in
      let rec scan_c = function
        | CSkip -> ()
        | CAssume g -> scan_g g
        | CConst (x, n) ->
            ignore (var x : int);
            Hash_set.add consts n
        | CCopy (x, y) ->
            ignore (var x : int);
            ignore (var y : int)
        | CSeq (a, b) | CChoice (a, b) ->
            scan_c a;
            scan_c b
      in
      List.iter trans ~f:(fun (_, cm, _) -> scan_c cm);
      (* With two variables compared, values outside [C] are told apart: one
         representative per variable and nondeterministic slot can be
         needed.  A sized nondeterministic value equal to another variable's
         value outside [C] is possible only when that value lies in its range,
         which the representatives do not record, so that combination is
         outside the shape. *)
      let sized_nondets =
        List.exists (Hashtbl.keys nondets) ~f:(fun x -> Option.is_some (sized_nondet_range x))
      in
      if !var_var && sized_nondets then raise Out_of_shape;
      let n_others =
        if !var_var then Int.max 1 (Hashtbl.length var_ids + Hashtbl.length nondets) else 1
      in
      let n_consts = Hash_set.length consts in
      let values =
        let cs = List.sort (Hash_set.to_list consts) ~compare:Z.compare in
        let f =
          match List.last cs with Some m -> Z.succ m | None -> Z.zero
        in
        Array.of_list (cs @ List.init n_others ~f:(fun i -> Z.(f + of_int i)))
      in
      let index = Hashtbl.Poly.create () in
      Array.iteri values ~f:(fun i v -> Hashtbl.set index ~key:v ~data:i);
      let n_vars = Hashtbl.length var_ids in
      (* a nondeterministic value is held, during one transition, in a slot
         after the variables; every slot is reset to "not read" between
         transitions *)
      let nd_ids = Hashtbl.Poly.create () in
      Hashtbl.iter_keys nondets ~f:(fun x ->
          Hashtbl.set nd_ids ~key:x ~data:(n_vars + Hashtbl.length nd_ids));
      let width = n_vars + Hashtbl.length nd_ids in
      let slot x =
        match Hashtbl.find nd_ids x with
        | Some i -> i
        | None -> Hashtbl.find_exn var_ids x
      in
      (* the environments [env] can be extended to, where [x] has a value *)
      (* the values a read of [x] may give: every one of [C] and [f], but for
         a sized nondeterministic value only the numerals in its range, and
         [f] only when the range holds an integer outside [C] (each such
         integer is mapped to [f], as any value outside [C] is) *)
      let candidates env x =
        match sized_nondet_range x with
        | None ->
            (* the numerals, the representatives in use, and the first one not
               in use (any other unused one gives the same runs up to renaming
               the representatives) *)
            let used = Array.create ~len:n_others false in
            Array.iter env ~f:(fun v -> if v >= n_consts then used.(v - n_consts) <- true);
            let others =
              List.filter_map (List.init n_others ~f:Fn.id) ~f:(fun i ->
                  if used.(i) then Some (n_consts + i) else None)
            in
            let fresh =
              Option.map (Array.findi used ~f:(fun _ u -> not u)) ~f:(fun (i, _) ->
                  n_consts + i)
            in
            List.init n_consts ~f:Fn.id @ others @ Option.to_list fresh
        | Some (lo, hi) ->
            (* only [f] stands for the values outside [C] here: the shape has no
               two variables compared when a sized nondet occurs *)
            let inside =
              List.filter (List.init n_consts ~f:Fn.id) ~f:(fun v ->
                  Z.(geq values.(v) lo && leq values.(v) hi))
            in
            let range_size = Z.(succ (hi - lo)) in
            if Z.gt range_size (Z.of_int (List.length inside)) then inside @ [ n_consts ]
            else inside
      in
      let read env x =
        let i = slot x in
        if env.(i) >= 0 then [ env ]
        else
          List.map (candidates env x) ~f:(fun v ->
              let env' = Array.copy env in
              env'.(i) <- v;
              env')
      in
      let rec vars_g acc = function
        | GTrue | GFalse -> acc
        | GEq (a, b) ->
            let add acc = function SVar x -> x :: acc | SConst _ -> acc in
            add (add acc a) b
        | GNot g -> vars_g acc g
        | GAnd (a, b) | GOr (a, b) -> vars_g (vars_g acc a) b
      in
      let value env = function
        | SVar x -> env.(slot x)
        | SConst n -> Hashtbl.find_exn index n
      in
      let rec eval env = function
        | GTrue -> true
        | GFalse -> false
        | GEq (a, b) -> value env a = value env b
        | GNot g -> not (eval env g)
        | GAnd (a, b) -> eval env a && eval env b
        | GOr (a, b) -> eval env a || eval env b
      in
      let rec exec env = function
        | CSkip -> [ env ]
        | CAssume g ->
            let envs =
              List.fold (vars_g [] g) ~init:[ env ] ~f:(fun envs x ->
                  List.concat_map envs ~f:(fun e -> read e x))
            in
            List.filter envs ~f:(fun e -> eval e g)
        | CConst (x, n) ->
            let e = Array.copy env in
            e.(slot x) <- Hashtbl.find_exn index n;
            [ e ]
        | CCopy (x, y) ->
            List.map (read env y) ~f:(fun e ->
                let e = Array.copy e in
                e.(slot x) <- e.(slot y);
                e)
        | CSeq (a, b) -> List.concat_map (exec env a) ~f:(fun e -> exec e b)
        | CChoice (a, b) -> exec env a @ exec env b
      in
      let out = Hashtbl.Poly.create () in
      List.iter trans ~f:(fun (l, cm, l') -> Hashtbl.add_multi out ~key:l ~data:(cm, l'));
      let succs (l, env) =
        List.concat_map (Hashtbl.find_multi out l) ~f:(fun (cm, l') ->
            List.map (exec env cm) ~f:(fun e ->
                let e = Array.sub e ~pos:0 ~len:width in
                for i = n_vars to width - 1 do
                  e.(i) <- -1
                done;
                (l', e)))
      in
      let key (l, env) =
        l ^ "\000" ^ String.concat_array ~sep:"," (Array.map env ~f:string_of_int)
      in
      (* 0: on the search stack; 1: finished *)
      let mark = Hashtbl.create (module String) in
      let init = (start, Array.create ~len:width (-1)) in
      let exception Found in
      let exception Bound in
      try
        Hashtbl.set mark ~key:(key init) ~data:0;
        let stack = Stack.create () in
        Stack.push stack (key init, ref (succs init));
        while not (Stack.is_empty stack) do
          let k, rest = Stack.top_exn stack in
          match !rest with
          | [] ->
              Hashtbl.set mark ~key:k ~data:1;
              ignore (Stack.pop_exn stack : string * _ list ref)
          | cf :: tl -> (
              rest := tl;
              let k' = key cf in
              match Hashtbl.find mark k' with
              | Some 0 -> raise Found
              | Some _ -> ()
              | None ->
                  if Hashtbl.length mark >= max_states then raise Bound;
                  Hashtbl.set mark ~key:k' ~data:0;
                  Stack.push stack (k', ref (succs cf)))
        done;
        Some (Terminates, Hashtbl.length mark)
      with
      | Found -> Some (Infinite_run, Hashtbl.length mark)
      | Bound -> None

(* [decide ~max_states lts]: [Some (verdict, configurations)] when [lts] is in
   the shape and the search ends within [max_states] configurations, [None]
   otherwise *)
let decide ~max_states lts =
  try decide_in_shape ~max_states lts with Out_of_shape -> None

(* [fold_constant_values ~max_values lts]: [Some (lts', n)] when [lts] is not
   in the shape and the rewrite below brings it there, [n] being the number of
   commands it rewrote or transitions it dropped; [None] otherwise.

   THE FACTS.  A forward analysis over the control graph from the start gives
   each location, and each point inside a transition's command, a fact: for
   some integer variables, a finite set of at most [max_values] values that
   holds the variable's value in every reachable state at that point.  At the
   start no variable has one (a run starts in any state).  [x := t] gives [x]
   the set of [t]'s values over every combination of the sets of [t]'s
   variables when [t] is built of numerals, variables, [-], [+] and [*] and
   every variable of [t] has a set and the combinations and the values are at
   most [max_values]; otherwise [x] has no set.  Here a variable is one of the
   sort Int and [-], [+], [*] are read over the unbounded integers, which is
   the integer reading of a T2 file; a bit-vector variable never has a set,
   and bit-vector arithmetic (whose symbols are not these) is never folded.
   [assume] changes nothing (the
   facts may be weaker than possible, never wrong).  A choice and the incoming
   transitions of a location join their facts: the union of two sets, and no
   set where either side has none or the union exceeds [max_values].  Each
   set only grows until it is dropped, so the analysis ends.  The same
   restriction to total operations as [Problem.scalarize_arrays]'s constant
   propagation: division and remainder are not folded, since their value at a
   zero divisor is the frontend's reading, not a constant.

   THE REWRITE, of each command outside the shape at a point whose facts give
   every variable [y1..yk] it reads a set [V1..Vk]:
   - [x := t] (integer [x]) becomes [x := c] when [t] takes one value [c] over
     [V1 x .. x Vk], and otherwise the choice, over each combination
     [(v1..vk)], of [assume (y1 = v1 /\ .. /\ yk = vk); x := t(v1..vk)];
   - [assume phi], where [phi] is built of [not], [and], [or] and atoms, and
     each atom outside the shape compares two such terms by [=], [<>], [<],
     [<=], [>], [>=], becomes the choice, over each combination of the sets
     of the variables of those atoms, of [assume (y1 = v1 /\ .. /\ phi')]
     with each such atom of [phi'] replaced by its truth value there;
   and a transition from a location the analysis never reaches is dropped.
   A command whose combinations number more than [max_values] is left as it
   is (and the system then stays outside the shape): the bound is the size
   of an exact case split, past which the split is declined, not a budget on
   time.

   EXACTNESS (a theorem, not a measurement).  In a state where every [yi]
   holds a value of [Vi], exactly one combination's [assume] holds, and its
   branch does what the command does; so on such states the rewritten and the
   original command relate the same pairs of states.  Every reachable state
   at the point satisfies the facts, so by induction on the length of a run
   the two systems have the same runs from the start: the same reachable
   states and the same transitions between them.  A dropped transition leaves
   an unreachable location, so it belongs to no such run.  Termination from
   the start, which is what [decide] answers, is a property of those runs, so
   [decide] answers the rewritten system as it would the original.  It is not
   a rewrite for questions about states that are not reachable from the start
   (a restriction entered anywhere), where a split [assume] blocks a state
   the original would move from; this module answers no such question.

   Why: a C program translated by a compiler front end computes a flag by
   arithmetic ([v5 := (v3 + 1) - 2 * v3] for [v5 := !v3] with [v3] only 0 or
   1); written by hand the same program assigns numerals, and the search
   decides it at once, where the arithmetic took it out of the shape and the
   system went to a synthesis of ranking functions. *)
let fold_constant_values ~max_values (((s, types, e, c, trans, b) as lts) : lts) =
  match (s, e, c, b) with
  | Some start, None, None, None when Option.is_none (in_shape lts) -> (
      (* the variables of [t] when [t] is built of numerals, variables and
         the total integer operations; [None] otherwise *)
      let rec arith_vars t =
        match t with
        (* an integer variable only: the evaluation below is over the
           unbounded integers, not a bit-vector's wrapping arithmetic *)
        | Term.Var (x, T_int.SInt, _) -> Some [ x ]
        | Term.FunApp (T_int.Int _, [], _) -> Some []
        | Term.FunApp (T_num.Value _, [], _) ->
            Option.map (const_of t) ~f:(fun _ -> [])
        (* the arities [eval] reads, so that [eval] is total on every term
           this accepts *)
        | Term.FunApp ((T_int.Neg | T_int.Nop | T_num.NNeg _), [ a ], _) ->
            arith_vars a
        | Term.FunApp
            ( ( T_int.Add | T_int.Sub | T_int.Mul | T_num.NAdd _ | T_num.NSub _
              | T_num.NMul _ ),
              [ a; b ],
              _ ) ->
            Option.map2 (arith_vars a) (arith_vars b) ~f:( @ )
        | _ -> None
      in
      (* the value of such a [t] where [sigma] fixes every variable of it *)
      let rec eval sigma t =
        match t with
        | Term.Var (x, _, _) -> Map.Poly.find_exn sigma x
        | Term.FunApp (T_int.Int n, [], _) -> n
        | Term.FunApp (T_num.Value _, [], _) -> Option.value_exn (const_of t)
        | Term.FunApp ((T_int.Neg | T_num.NNeg _), [ a ], _) -> Z.neg (eval sigma a)
        | Term.FunApp (T_int.Nop, [ a ], _) -> eval sigma a
        | Term.FunApp ((T_int.Add | T_num.NAdd _), [ a; b ], _) ->
            Z.add (eval sigma a) (eval sigma b)
        | Term.FunApp ((T_int.Sub | T_num.NSub _), [ a; b ], _) ->
            Z.sub (eval sigma a) (eval sigma b)
        | Term.FunApp ((T_int.Mul | T_num.NMul _), [ a; b ], _) ->
            Z.mul (eval sigma a) (eval sigma b)
        | _ -> raise Out_of_shape
      in
      (* an atom outside the shape that compares two such terms: its
         variables and its truth value under a [sigma] *)
      let foldable_atom atm =
        match atm with
        | Atom.App (Predicate.Psym p, [ t1; t2 ], _) -> (
            let cmp : (Z.t -> Z.t -> bool) option =
              match p with
              | T_bool.Eq -> Some Z.equal
              | T_bool.Neq -> Some (fun a b -> not (Z.equal a b))
              | T_int.Lt | T_num.NLt _ -> Some Z.lt
              | T_int.Leq | T_num.NLeq _ -> Some Z.leq
              | T_int.Gt | T_num.NGt _ -> Some Z.gt
              | T_int.Geq | T_num.NGeq _ -> Some Z.geq
              | _ -> None
            in
            match (cmp, arith_vars t1, arith_vars t2) with
            | Some cmp, Some v1, Some v2 ->
                Some (v1 @ v2, fun sigma -> cmp (eval sigma t1) (eval sigma t2))
            | _ -> None)
        | _ -> None
      in
      let in_shape_atom atm =
        try
          ignore (guard_of (Formula.mk_atom atm) : guard);
          true
        with Out_of_shape -> false
      in
      (* the variables of the atoms of [phi] outside the shape, or
         [Out_of_shape] when one of them, or a connective, cannot be folded *)
      let rec atom_vars acc phi =
        match phi with
        | Formula.Atom (atm, _) ->
            if in_shape_atom atm then acc
            else (
              match foldable_atom atm with
              | Some (vs, _) -> vs @ acc
              | None -> raise Out_of_shape)
        | Formula.UnaryOp (Formula.Not, a, _) -> atom_vars acc a
        | Formula.BinaryOp ((Formula.And | Formula.Or), a, b, _) ->
            atom_vars (atom_vars acc a) b
        | _ -> raise Out_of_shape
      in
      let rec subst_atoms sigma phi =
        match phi with
        | Formula.Atom (atm, _) ->
            if in_shape_atom atm then phi
            else (
              match foldable_atom atm with
              | Some (_, truth) ->
                  if truth sigma then Formula.mk_true () else Formula.mk_false ()
              | None -> raise Out_of_shape)
        | Formula.UnaryOp (Formula.Not, a, info) ->
            Formula.mk_neg ~info (subst_atoms sigma a)
        | Formula.BinaryOp (Formula.And, a, b, info) ->
            Formula.mk_and ~info (subst_atoms sigma a) (subst_atoms sigma b)
        | Formula.BinaryOp (Formula.Or, a, b, info) ->
            Formula.mk_or ~info (subst_atoms sigma a) (subst_atoms sigma b)
        | _ -> raise Out_of_shape
      in
      (* a fact: the finite value set of a variable, sorted and without
         repetitions; a variable absent has none *)
      let set_of vs =
        let vs = List.dedup_and_sort vs ~compare:Z.compare in
        if List.length vs > max_values then None else Some vs
      in
      let join e1 e2 =
        Map.Poly.merge e1 e2 ~f:(fun ~key:_ -> function
          | `Both (a, b) -> set_of (a @ b)
          | _ -> None)
      in
      let equal_env = Map.Poly.equal (List.equal Z.equal) in
      (* every combination of the sets of [vs] under [env], or [None] when a
         variable has no set or the combinations exceed [max_values] *)
      let combinations env vs =
        let vs = List.dedup_and_sort vs ~compare:Ident.tvar_compare in
        let rec go = function
          | [] -> Some [ Map.Poly.empty ]
          | x :: rest -> (
              match (Map.Poly.find env x, go rest) with
              | Some vals, Some sigmas
                when List.length vals * List.length sigmas <= max_values ->
                  Some
                    (List.concat_map vals ~f:(fun v ->
                         List.map sigmas ~f:(Map.Poly.set ~key:x ~data:v)))
              | _ -> None)
        in
        Option.map (go vs) ~f:(fun sigmas -> (vs, sigmas))
      in
      let guard_of_sigma vs sigma =
        Formula.and_of
          (List.map vs ~f:(fun y ->
               Formula.eq (Term.mk_var y T_int.SInt) (T_int.mk_int (Map.Poly.find_exn sigma y))))
      in
      let choice_of = function
        | [] -> Assume (Formula.mk_false ())
        | c :: cs -> List.fold cs ~init:c ~f:(fun acc c -> Choice (acc, c))
      in
      let in_shape_cmd cmd =
        try
          ignore (cmd_of cmd : cmd);
          true
        with Out_of_shape -> false
      in
      let folded = ref 0 in
      (* [step ~rewrite env cmd]: the facts after [cmd] from [env], and with
         [rewrite] the command rewritten as above *)
      let rec step ~rewrite env cmd =
        match cmd with
        | Skip -> (env, cmd)
        | Assume phi ->
            if (not rewrite) || in_shape_cmd cmd then (env, cmd)
            else (
              match combinations env (atom_vars [] phi) with
              | Some (vs, sigmas) when List.length sigmas <= max_values ->
                  incr folded;
                  ( env,
                    choice_of
                      (List.map sigmas ~f:(fun sigma ->
                           Assume
                             (Formula.mk_and (guard_of_sigma vs sigma)
                                (subst_atoms sigma phi)))) )
              | _ -> (env, cmd)
              | exception Out_of_shape -> (env, cmd))
        | Subst ((x, sort), t) -> (
            let sigmas =
              match (sort, arith_vars t) with
              | T_int.SInt, Some vs -> combinations env vs
              | _ -> None
            in
            let values =
              Option.bind sigmas ~f:(fun (_, sigmas) ->
                  set_of (List.map sigmas ~f:(fun sigma -> eval sigma t)))
            in
            let env' =
              match values with
              | Some vals -> Map.Poly.set env ~key:x ~data:vals
              | None -> Map.Poly.remove env x
            in
            if (not rewrite) || in_shape_cmd cmd || has_nondet_prefix x then (env', cmd)
            else
              match (sigmas, values) with
              | Some _, Some [ v ] ->
                  incr folded;
                  (env', Subst ((x, sort), T_int.mk_int v))
              | Some (vs, sigmas), Some _ ->
                  incr folded;
                  ( env',
                    choice_of
                      (List.map sigmas ~f:(fun sigma ->
                           Seq
                             ( Assume (guard_of_sigma vs sigma),
                               Subst ((x, sort), T_int.mk_int (eval sigma t)) ))) )
              | _ -> (env', cmd))
        | Seq (c1, c2) ->
            let env1, c1 = step ~rewrite env c1 in
            let env2, c2 = step ~rewrite env1 c2 in
            (env2, Seq (c1, c2))
        | Choice (c1, c2) ->
            let env1, c1 = step ~rewrite env c1 in
            let env2, c2 = step ~rewrite env c2 in
            (join env1 env2, Choice (c1, c2))
      in
      (* the facts at each location, by a worklist from the start *)
      let facts = Hashtbl.Poly.create () in
      let outgoing = Hashtbl.Poly.create () in
      List.iter trans ~f:(fun ((f, _, _) as tr) ->
          Hashtbl.Poly.add_multi outgoing ~key:f ~data:tr);
      Hashtbl.Poly.set facts ~key:start ~data:Map.Poly.empty;
      let queue = Queue.of_list [ start ] in
      while not (Queue.is_empty queue) do
        let l = Queue.dequeue_exn queue in
        let env = Hashtbl.Poly.find_exn facts l in
        List.iter (Hashtbl.Poly.find_multi outgoing l) ~f:(fun (_, cmd, d) ->
            let out, _ = step ~rewrite:false env cmd in
            match Hashtbl.Poly.find facts d with
            | None ->
                Hashtbl.Poly.set facts ~key:d ~data:out;
                Queue.enqueue queue d
            | Some old ->
                let m = join old out in
                if not (equal_env m old) then (
                  Hashtbl.Poly.set facts ~key:d ~data:m;
                  Queue.enqueue queue d))
      done;
      let trans' =
        List.filter_map trans ~f:(fun (l, cmd, l') ->
            match Hashtbl.Poly.find facts l with
            | None ->
                incr folded;
                None
            | Some env -> Some (l, snd (step ~rewrite:true env cmd), l'))
      in
      let lts' = (s, types, e, c, trans', b) in
      match in_shape lts' with
      | Some _ -> Some (lts', !folded)
      | None -> None)
  | _ -> None

(* ------------------------------------------------------------------------ *)
(* The wide search ([decide_wide]): data compared with constants, with each
   other, and computed on, over unbounded integers and bit-vectors.

   THE SHAPE.  No error, cut-point or Buechi location.  Every variable is of
   the integer sort or a bit-vector sort of 1 to 60 bits; terms are numerals
   (of magnitude below 2^61), variables, nondeterministic values in one of
   [Problem.mk_nondet]'s two forms (a sized one of a bit-vector sort only
   when it is at least as wide as its sort, so that its range is the whole
   sort), integer [+], [-], [*] and negation, and the bit-vector arithmetic,
   logical, shift, division and remainder operations, [extract], [zero_extend],
   [sign_extend] and [concat]; atoms are [=], [<>] and the integer and
   bit-vector (signed and unsigned) orders; guards are built from atoms with
   [not], [and] and [or]; a nondeterministic value is never assigned.

   THE ABSTRACTION.  Per sort, the cut points are the numerals that are a
   whole side of an atom or a whole right side of an assignment, the ends of
   the sized nondeterministic values' ranges (an end beyond +-2^61 is left
   out: no value the search computes reaches it, so it bounds only how many
   values the outermost cell has, which is more than any configuration can
   hold), and, for a width [w], 0, 2^w - 1, 2^(w-1) - 1 and 2^(w-1), so that
   every cell lies in one signed half and the signed and the unsigned order
   agree on it up to the position of the half.  A cell is a maximal interval
   of the sort's values with no cut point.  A slot (a variable, or a
   nondeterministic value during its transition) is not read yet, holds a
   concrete value, or holds a cell and a tag: the slots of one cell holding
   one tag hold one value, and distinct tags in one cell stand for distinct
   values, of which nothing else is known.  A read of a slot not read yet
   (a variable's first read, which delays the choice of its unconstrained
   initial value; every read of a nondeterministic value) takes each cut
   point in its range, and in each cell inside its range each tag in use
   there and one fresh tag when the cell has more values than tags in use.
   A copy copies a tag.  An equality or an order between a tag and a cut
   point or a value of another cell is decided by the cell's position, and
   between two tags of one cell, an equality is decided by the tags; an
   order between two tags of one cell, a comparison of a tag with a
   concrete value inside its cell, and any arithmetic on a tag make every
   tag of that cell concrete at once (every injective map of its tags into
   its values, one branch each) when the cell has at most [max_values]
   values and there are at most [max_values^2] maps; otherwise the search
   stops with no answer.  Every value a configuration holds is thus either
   concrete or constrained only by its cell and its distinctness from the
   other tags of the cell, so (forward simulation) every concrete step has a
   step of the search from the configuration that represents it, and the
   search finding no reachable cycle means every run is finite.  A variable
   no path reads before writing it (liveness, by a backward fixpoint over
   the transitions) is reset to "not read yet" when the control leaves it
   behind, which the runs cannot observe.

   SHIFTED TAGS ([~offsets:true]).  A slot may also hold a tag shifted by a
   constant [d]: the tag's value plus [d] (modulo 2^w at width [w]), made by
   adding a concrete value to a tag or subtracting one from it, which then
   does not refine.  It stands for every state in which some injective
   choice of values for each cell's tags gives each slot its tag's value
   shifted by its constant.  An atom on such values is decided by position
   when the shifted cells (read signed or unsigned as the atom reads them)
   are disjoint intervals; between two shifts of one tag by comparing the
   shifts; [=] between equal shifts of two tags of one cell is false; and
   otherwise the cell is made concrete as above, each slot receiving its
   tag's value shifted by its constant.  A cell whose shift wraps around
   2^w, or crosses the signed halves for a signed order, has no position.
   With no shift made, every decision is the one above, so [offsets] false
   is the search above unchanged; a shift is part of a configuration, so
   configurations may grow with it until [max_states].  Also with
   [offsets]: a tag may carry its known low [k] bits.  [extract], [bvand]
   with [2^K - 1] and [bvurem] by [2^K] of a tagged value read only its low
   bits, so they are concrete once those bits are known; when they are not,
   the configuration is split, one branch per pattern of the bits that some
   value of the cell has (every value has one, so the branches cover every
   state), and a map of a cell's tags to values that contradicts a tag's
   known bits is not tried.  [zero_extend] and [sign_extend] of a tagged
   value keep its unsigned resp. signed reading, which on the shifted cell
   is the tag's value plus one constant whenever the shifted cell neither
   wraps nor (signed) crosses the halves; the result is then the same tag
   shifted at the wider width (a cell's tag may so be held by a slot wider
   than the cell's sort), and otherwise the cell is made concrete.

   THE SEARCH is a depth-first search over the configurations at the cut
   locations (the start and the targets of the back edges of a depth-first
   search of the control graph from the start; every control cycle passes
   one), each macro step a search through the locations between two cut
   locations, which is acyclic.  A cycle of configurations is a candidate
   infinite run only: the answer "does not terminate" is given only when a
   second search, over concrete values alone (each read takes the cut points
   in its range, the values in use, and one value not in use per cell, all
   real values of the read), also closes a cycle, which is a real infinite
   run.  The search stops with no answer at [max_states] configurations or
   at a value of magnitude 2^61 or more. *)

type wide_answer =
  | Wide_decided of verdict * int  (** the verdict, the configurations visited *)
  | Wide_declined of string  (** outside the shape: why *)
  | Wide_stopped of string  (** stopped with no answer during the search: why *)
  | Wide_bound of int  (** past [max_states] configurations *)

exception Wide_decline of string

type wsk = WInt | WBv of int

let wsk_equal a b =
  match (a, b) with WInt, WInt -> true | WBv x, WBv y -> x = y | _ -> false

type wop =
  | OIAdd | OISub | OIMul | OINeg
  | OBAdd | OBSub | OBMul | OBNeg | OBNot | OBAnd | OBOr | OBXor
  | OBShl | OBLshr | OBAshr | OBUdiv | OBSdiv | OBUrem | OBSrem
  | OBExtract of int * int
  | OBZext of int (* the argument's width *)
  | OBSext of int (* the argument's width *)
  | OBConcat of int (* the second argument's width *)

(* an operation's arguments and result are of the sort given beside it *)
type wexpr = WVar of int | WNum of int | WOp of wop * wsk * wexpr list

type wrel = REq | RLt | RLe

type wguard =
  | WTrue
  | WFalse
  | WAtom of wrel * bool (* signed *) * wsk * wexpr * wexpr
  | WNot of wguard
  | WAnd of wguard * wguard
  | WOr of wguard * wguard

type wcmd =
  | WSkip
  | WAssume of wguard
  | WAsg of int * wexpr
  | WSeq of wcmd * wcmd
  | WChoice of wcmd * wcmd

(* concrete values of the search have magnitude below [wide_limit]; a value
   at or above it in a slot is a cell and a tag, and [min_int] is "not read
   yet" *)
let wide_limit = 1 lsl 61
let wide_unset = Int.min_value

exception Wide_overflow

let wide_of_z z = if Z.(lt (abs z) (of_int wide_limit)) then Z.to_int z else raise Wide_overflow

(* the value of an operation on concrete values (bit-vectors as their
   unsigned values), as SMT-LIB defines it *)
let wide_apply op sk args =
  let z = List.map args ~f:Z.of_int in
  let w = match sk with WBv w -> w | WInt -> 0 in
  let r =
    match (op, z) with
    | OIAdd, [ a; b ] -> Z.(a + b)
    | OISub, [ a; b ] -> Z.(a - b)
    | OIMul, [ a; b ] -> Z.(a * b)
    | OINeg, [ a ] -> Z.neg a
    | OBAdd, [ a; b ] -> Common.Util.bvadd w a b
    | OBSub, [ a; b ] -> Common.Util.bvsub w a b
    | OBMul, [ a; b ] -> Common.Util.bvmul w a b
    | OBNeg, [ a ] -> Common.Util.bvneg w a
    | OBNot, [ a ] -> Common.Util.bvnot w a
    | OBAnd, [ a; b ] -> Common.Util.bvand w a b
    | OBOr, [ a; b ] -> Common.Util.bvor w a b
    | OBXor, [ a; b ] -> Common.Util.bvxor w a b
    | OBShl, [ a; b ] -> Common.Util.bvshl w a b
    | OBLshr, [ a; b ] -> Common.Util.bvlshr a b
    | OBAshr, [ a; b ] -> Common.Util.bvashr w a b
    | OBUdiv, [ a; b ] -> Common.Util.bvudiv w a b
    | OBSdiv, [ a; b ] -> Common.Util.bvsdiv w a b
    | OBUrem, [ a; b ] -> Common.Util.bvurem w a b
    | OBSrem, [ a; b ] -> Common.Util.bvsrem w a b
    | OBExtract (h, l), [ a ] ->
        let width = h - l + 1 in
        Z.(logand (shift_right a l) (pred (shift_left one width)))
    | OBZext _, [ a ] -> a
    | OBSext win, [ a ] ->
        let ext = w - win in
        if Z.testbit a (win - 1) then
          Z.(logor a (shift_left (pred (shift_left one ext)) win))
        else a
    | OBConcat w2, [ a; b ] -> Z.(logor (shift_left a w2) b)
    | _ -> failwith "wide_apply: arity"
  in
  wide_of_z r

let decide_wide_exn ?(offsets = false) ?stats ~max_states ~max_values ((start, _, err, cut, trans, buchi) : lts) =
  let decline s = raise (Wide_decline s) in
  let start =
    match (start, err, cut, buchi) with
    | Some s, None, None, None -> s
    | None, _, _, _ -> decline "no start location"
    | _ -> decline "an error, cut-point or Buechi location is named"
  in
  (* ---- slots ---- *)
  let slot_ids = Hashtbl.Poly.create () in
  let slot_sk = ref [] and slot_range = ref [] and slot_draw = ref [] in
  let n_slots = ref 0 in
  let points = Hashtbl.Poly.create () in
  let add_point sk v = Hashtbl.update points sk ~f:(function None -> [ v ] | Some l -> v :: l) in
  let domain = function WInt -> (Int.min_value, Int.max_value) | WBv w -> (0, (1 lsl w) - 1) in
  let sk_of_sort = function
    | T_int.SInt -> WInt
    | T_bv.SBV (Some w) when w >= 1 && w <= 60 -> WBv w
    | T_bv.SBV _ -> decline "a bit-vector sort of an unknown width or wider than 60 bits"
    | s -> decline ("a variable of sort " ^ Term.str_of_sort s)
  in
  let slot_of x sk =
    match Hashtbl.find slot_ids x with
    | Some (i, sk') ->
        if not (wsk_equal sk' sk) then decline ("the name " ^ Ident.name_of_tvar x ^ " is read at two sorts");
        i
    | None ->
        let draw = has_nondet_prefix x in
        let range =
          if not draw then domain sk
          else if is_unsized_nondet x then domain sk
          else
            match (sized_nondet_range x, sk) with
            | None, _ -> decline ("a name with the nondeterministic prefix in neither form: " ^ Ident.name_of_tvar x)
            | Some (lo, hi), WInt ->
                let lo = if Z.leq lo (Z.of_int (-wide_limit)) then Int.min_value else Z.to_int lo in
                let hi = if Z.(geq hi (of_int wide_limit)) then Int.max_value else Z.to_int hi in
                if lo <> Int.min_value then add_point sk lo;
                if hi <> Int.max_value then add_point sk hi;
                (lo, hi)
            | Some (lo, hi), WBv w ->
                (* a sized value as wide as its sort or wider takes every bit
                   pattern of the sort; a narrower one is extended and has a
                   range of two intervals, outside the shape *)
                if Z.(geq (succ (hi - lo)) (shift_left one w)) then domain sk
                else decline "a sized nondeterministic bit-vector value narrower than its sort"
        in
        let i = !n_slots in
        incr n_slots;
        Hashtbl.set slot_ids ~key:x ~data:(i, sk);
        slot_sk := sk :: !slot_sk;
        slot_range := range :: !slot_range;
        slot_draw := draw :: !slot_draw;
        i
  in
  (* ---- compilation ---- *)
  let num sk z =
    match sk with
    | WInt -> ( try WNum (wide_of_z z) with Wide_overflow -> decline "a numeral of magnitude 2^61 or more")
    | WBv w -> WNum (Z.to_int (Z.erem z (Z.shift_left Z.one w)))
  in
  let mk op sk args =
    if List.for_all args ~f:(function WNum _ -> true | _ -> false) then
      try WNum (wide_apply op sk (List.map args ~f:(function WNum n -> n | _ -> assert false)))
      with Wide_overflow -> decline "a constant of magnitude 2^61 or more"
    else WOp (op, sk, args)
  in
  let rec cexpr t =
    match t with
    | Term.Var (x, s, _) ->
        let sk = sk_of_sort s in
        (WVar (slot_of x sk), sk)
    | Term.FunApp (T_int.Int n, [], _) -> (num WInt n, WInt)
    | Term.FunApp (T_bv.BVNum (Some w, n), [], _) when w >= 1 && w <= 60 -> (num (WBv w) n, WBv w)
    | Term.FunApp (T_int.Add, [ a; b ], _) -> int2 OIAdd a b
    | Term.FunApp (T_int.Sub, [ a; b ], _) -> int2 OISub a b
    | Term.FunApp (T_int.Mul, [ a; b ], _) -> int2 OIMul a b
    | Term.FunApp (T_int.Neg, [ a ], _) -> (
        match cexpr a with e, WInt -> (mk OINeg WInt [ e ], WInt) | _ -> decline "an ill-sorted negation")
    | Term.FunApp (T_bv.BVAdd _, [ a; b ], _) -> bv2 OBAdd a b
    | Term.FunApp (T_bv.BVSub _, [ a; b ], _) -> bv2 OBSub a b
    | Term.FunApp (T_bv.BVMul _, [ a; b ], _) -> bv2 OBMul a b
    | Term.FunApp (T_bv.BVAnd _, [ a; b ], _) -> bv2 OBAnd a b
    | Term.FunApp (T_bv.BVOr _, [ a; b ], _) -> bv2 OBOr a b
    | Term.FunApp (T_bv.BVXor _, [ a; b ], _) -> bv2 OBXor a b
    | Term.FunApp (T_bv.BVSHL _, [ a; b ], _) -> bv2 OBShl a b
    | Term.FunApp (T_bv.BVLSHR _, [ a; b ], _) -> bv2 OBLshr a b
    | Term.FunApp (T_bv.BVASHR _, [ a; b ], _) -> bv2 OBAshr a b
    | Term.FunApp (T_bv.BVDiv (_, Some false), [ a; b ], _) -> bv2 OBUdiv a b
    | Term.FunApp (T_bv.BVDiv (_, Some true), [ a; b ], _) -> bv2 OBSdiv a b
    | Term.FunApp (T_bv.BVRem (_, Some false), [ a; b ], _) -> bv2 OBUrem a b
    | Term.FunApp (T_bv.BVRem (_, Some true), [ a; b ], _) -> bv2 OBSrem a b
    | Term.FunApp (T_bv.BVNeg _, [ a ], _) -> bv1 OBNeg a
    | Term.FunApp (T_bv.BVNot _, [ a ], _) -> bv1 OBNot a
    | Term.FunApp (T_bv.BVEXTRACT (_, h, l), [ a ], _) -> (
        match cexpr a with
        | e, WBv w when 0 <= l && l <= h && h < w -> (mk (OBExtract (h, l)) (WBv (h - l + 1)) [ e ], WBv (h - l + 1))
        | _ -> decline "an ill-formed extract")
    | Term.FunApp (T_bv.BVZEXT (_, ext), [ a ], _) -> (
        match cexpr a with
        | e, WBv w when ext >= 0 && w + ext <= 60 -> (mk (OBZext w) (WBv (w + ext)) [ e ], WBv (w + ext))
        | _ -> decline "an ill-formed or too wide zero_extend")
    | Term.FunApp (T_bv.BVSEXT (_, ext), [ a ], _) -> (
        match cexpr a with
        | e, WBv w when ext >= 0 && w + ext <= 60 -> (mk (OBSext w) (WBv (w + ext)) [ e ], WBv (w + ext))
        | _ -> decline "an ill-formed or too wide sign_extend")
    | Term.FunApp (T_bv.BVCONCAT _, [ a; b ], _) -> (
        match (cexpr a, cexpr b) with
        | (ea, WBv wa), (eb, WBv wb) when wa + wb <= 60 ->
            (mk (OBConcat wb) (WBv (wa + wb)) [ ea; eb ], WBv (wa + wb))
        | _ -> decline "an ill-formed or too wide concat")
    | _ -> decline ("the term " ^ String.prefix (Term.str_of t) 80)
  and int2 op a b =
    match (cexpr a, cexpr b) with
    | (ea, WInt), (eb, WInt) -> (mk op WInt [ ea; eb ], WInt)
    | _ -> decline "an ill-sorted integer operation"
  and bv2 op a b =
    match (cexpr a, cexpr b) with
    | (ea, (WBv wa as sk)), (eb, WBv wb) when wa = wb -> (mk op sk [ ea; eb ], sk)
    | _ -> decline "an ill-sorted bit-vector operation"
  and bv1 op a =
    match cexpr a with (e, (WBv _ as sk)) -> (mk op sk [ e ], sk) | _ -> decline "an ill-sorted bit-vector operation"
  in
  let side_point sk = function WNum n -> add_point sk n | _ -> () in
  let rec cguard phi =
    match phi with
    | Formula.Atom (Atom.True _, _) -> WTrue
    | Formula.Atom (Atom.False _, _) -> WFalse
    | Formula.Atom (Atom.App (Predicate.Psym sym, [ t1; t2 ], _), _) -> (
        let a, sa = cexpr t1 and b, sb = cexpr t2 in
        if not (wsk_equal sa sb) then decline "an atom of two sorts";
        side_point sa a;
        side_point sa b;
        let at rel sg a b = WAtom (rel, sg, sa, a, b) in
        match (sym, sa) with
        | T_bool.Eq, _ -> at REq false a b
        | T_bool.Neq, _ -> WNot (at REq false a b)
        | T_int.Lt, WInt -> at RLt false a b
        | T_int.Leq, WInt -> at RLe false a b
        | T_int.Gt, WInt -> at RLt false b a
        | T_int.Geq, WInt -> at RLe false b a
        | T_bv.BVLt (_, Some sg), WBv _ -> at RLt sg a b
        | T_bv.BVLeq (_, Some sg), WBv _ -> at RLe sg a b
        | T_bv.BVGt (_, Some sg), WBv _ -> at RLt sg b a
        | T_bv.BVGeq (_, Some sg), WBv _ -> at RLe sg b a
        | _ -> decline ("the atom " ^ String.prefix (Formula.str_of phi) 80))
    | Formula.UnaryOp (Formula.Not, g, _) -> WNot (cguard g)
    | Formula.BinaryOp (Formula.And, a, b, _) -> WAnd (cguard a, cguard b)
    | Formula.BinaryOp (Formula.Or, a, b, _) -> WOr (cguard a, cguard b)
    | _ -> decline ("the formula " ^ String.prefix (Formula.str_of phi) 80)
  in
  let rec ccmd = function
    | Skip -> WSkip
    | Assume phi -> WAssume (cguard phi)
    | Subst ((x, s), t) ->
        if has_nondet_prefix x then decline "a nondeterministic value assigned";
        let sk = sk_of_sort s in
        let i = slot_of x sk in
        let e, se = cexpr t in
        if not (wsk_equal sk se) then decline "an assignment of another sort";
        side_point sk e;
        WAsg (i, e)
    | Seq (a, b) -> WSeq (ccmd a, ccmd b)
    | Choice (a, b) -> WChoice (ccmd a, ccmd b)
  in
  let loc_ids = Hashtbl.Poly.create () in
  let loc_id l =
    match Hashtbl.find loc_ids l with
    | Some i -> i
    | None ->
        let i = Hashtbl.length loc_ids in
        Hashtbl.set loc_ids ~key:l ~data:i;
        i
  in
  let start_id = loc_id start in
  let trans = List.map trans ~f:(fun (l, c, l') -> (loc_id l, ccmd c, loc_id l')) in
  let n_locs = Hashtbl.length loc_ids in
  let n_slots = !n_slots in
  if n_slots >= 65536 then decline "65536 slots or more";
  let slot_sk = Array.of_list (List.rev !slot_sk) in
  let slot_range = Array.of_list (List.rev !slot_range) in
  let slot_draw = Array.of_list (List.rev !slot_draw) in
  (* ---- cut points and cells ---- *)
  Array.iter slot_sk ~f:(function
    | WBv w as sk ->
        List.iter [ 0; (1 lsl w) - 1; (1 lsl (w - 1)) - 1; 1 lsl (w - 1) ] ~f:(add_point sk)
    | WInt -> ());
  let sks = List.dedup_and_sort ~compare:Poly.compare (Array.to_list slot_sk) in
  let cell_lo = ref [] and cell_hi = ref [] and n_cells = ref 0 in
  let sk_points = Hashtbl.Poly.create () and sk_cells = Hashtbl.Poly.create () in
  List.iter sks ~f:(fun sk ->
      let ps =
        List.dedup_and_sort ~compare:Int.compare (Option.value ~default:[] (Hashtbl.find points sk))
      in
      let dlo, dhi = domain sk in
      let cells = ref [] in
      let add lo hi =
        if lo <= hi then (
          cells := !n_cells :: !cells;
          incr n_cells;
          cell_lo := lo :: !cell_lo;
          cell_hi := hi :: !cell_hi)
      in
      (match ps with
      | [] -> add dlo dhi
      | p :: _ ->
          if dlo = Int.min_value then add dlo (p - 1) else if p > dlo then add dlo (p - 1);
          let rec go = function
            | a :: (b :: _ as rest) ->
                add (a + 1) (b - 1);
                go rest
            | [ last ] -> if dhi = Int.max_value then add (last + 1) dhi else if last < dhi then add (last + 1) dhi
            | [] -> ()
          in
          go ps);
      Hashtbl.set sk_points ~key:sk ~data:ps;
      Hashtbl.set sk_cells ~key:sk ~data:(List.rev !cells));
  if !n_cells >= 1 lsl 40 then decline "too many cells";
  let cell_lo = Array.of_list (List.rev !cell_lo) and cell_hi = Array.of_list (List.rev !cell_hi) in
  let cell_infinite c = cell_lo.(c) = Int.min_value || cell_hi.(c) = Int.max_value in
  let cell_size c = cell_hi.(c) - cell_lo.(c) + 1 in
  (* ---- liveness and the cut set ---- *)
  let rec use_mw = function
    | WSkip -> (Set.Poly.empty, Set.Poly.empty)
    | WAssume g -> (vars_g Set.Poly.empty g, Set.Poly.empty)
    | WAsg (x, e) -> (vars_e Set.Poly.empty e, Set.Poly.singleton x)
    | WSeq (a, b) ->
        let ua, ma = use_mw a and ub, mb = use_mw b in
        (Set.union ua (Set.diff ub ma), Set.union ma mb)
    | WChoice (a, b) ->
        let ua, ma = use_mw a and ub, mb = use_mw b in
        (Set.union ua ub, Set.inter ma mb)
  and vars_e acc = function
    | WVar i -> Set.add acc i
    | WNum _ -> acc
    | WOp (_, _, es) -> List.fold es ~init:acc ~f:vars_e
  and vars_g acc = function
    | WTrue | WFalse -> acc
    | WAtom (_, _, _, a, b) -> vars_e (vars_e acc a) b
    | WNot g -> vars_g acc g
    | WAnd (a, b) | WOr (a, b) -> vars_g (vars_g acc a) b
  in
  let rec vars_c acc = function
    | WSkip -> acc
    | WAssume g -> vars_g acc g
    | WAsg (x, e) -> vars_e (Set.add acc x) e
    | WSeq (a, b) | WChoice (a, b) -> vars_c (vars_c acc a) b
  in
  let is_state i = not slot_draw.(i) in
  let trans =
    List.map trans ~f:(fun (l, c, l') ->
        let u, m = use_mw c in
        (l, c, l', Set.filter u ~f:is_state, m, vars_c Set.Poly.empty c))
  in
  let live = Array.create ~len:n_locs Set.Poly.empty in
  let changed = ref true in
  while !changed do
    changed := false;
    List.iter trans ~f:(fun (l, _, l', u, m, _) ->
        let nl = Set.union live.(l) (Set.union u (Set.diff live.(l') m)) in
        if Set.length nl > Set.length live.(l) then (
          live.(l) <- nl;
          changed := true))
  done;
  let live_arr = Array.map live ~f:(fun s -> Array.of_list (Set.to_list s)) in
  let out = Array.create ~len:n_locs [] in
  List.iter (List.rev trans) ~f:(fun (l, c, l', _, _, vs) ->
      let reset =
        Set.diff (Set.union vs (Set.filter live.(l) ~f:is_state)) live.(l')
        |> Set.filter ~f:(fun i -> slot_draw.(i) || not (Set.mem live.(l') i))
      in
      out.(l) <- (c, l', Array.of_list (Set.to_list reset)) :: out.(l));
  let is_cut = Array.create ~len:n_locs false in
  is_cut.(start_id) <- true;
  (let color = Array.create ~len:n_locs 0 in
   let rec dfs l =
     color.(l) <- 1;
     List.iter out.(l) ~f:(fun (_, l', _) ->
         if color.(l') = 1 then is_cut.(l') <- true else if color.(l') = 0 then dfs l');
     color.(l) <- 2
   in
   dfs start_id);
  (* ---- the search, over one mutable configuration ---- *)
  (* A tagged value is [wide_limit + c*2^16 + t] (cell [c], tag [t]; [c] is
     below 2^40, so this stays below [sh_base]), or, shifted by a constant
     [d <> 0] or carrying known low bits (only with [offsets]), [sh_base + i]
     where [i] interns [(c, t, d, k, b)].  [d] is an integer for the integer
     sort and lies in [0, 2^w) for a slot of width [w]; the value stood for
     is [x + d], resp. [(x + d) mod 2^w], where [x] is the value of tag [t]
     of cell [c].  A cell of a bit-vector sort narrower than the slot's
     (after a zero or sign extension) is allowed: its values lie in
     [0, 2^w) all the same.  [k > 0] says that [x mod 2^k = b] (the low bits
     a split made known); it belongs to the tag, so every slot holding tag
     [t] of [c] carries the same [(k, b)], and [k = 0] (with [b = 0]) says
     nothing. *)
  let is_abs v = v >= wide_limit in
  let sh_base = wide_limit + (1 lsl 58) in
  let is_sh v = v >= sh_base in
  let sh_ids = Hashtbl.Poly.create () in
  let sh_tab = ref (Array.create ~len:256 (0, 0, 0, 0, 0)) and n_sh = ref 0 in
  let sh v = !sh_tab.(v - sh_base) in
  let cell_of v = if is_sh v then (match sh v with c, _, _, _, _ -> c) else (v - wide_limit) lsr 16 in
  let tag_of v = if is_sh v then (match sh v with _, t, _, _, _ -> t) else v land 0xffff in
  let off_of v = if is_sh v then (match sh v with _, _, d, _, _ -> d) else 0 in
  let low_of v = if is_sh v then (match sh v with _, _, _, k, b -> (k, b)) else (0, 0) in
  let mk_abs c t = wide_limit + (c lsl 16) + t in
  let mk_sh c t d (k, b) =
    if d = 0 && k = 0 then mk_abs c t
    else
      match Hashtbl.find sh_ids (c, t, d, k, b) with
      | Some i -> sh_base + i
      | None ->
          let i = !n_sh in
          if i >= Array.length !sh_tab then (
            let a = Array.create ~len:(2 * i) (0, 0, 0, 0, 0) in
            Array.blit ~src:!sh_tab ~src_pos:0 ~dst:a ~dst_pos:0 ~len:i;
            sh_tab := a);
          !sh_tab.(i) <- (c, t, d, k, b);
          incr n_sh;
          Hashtbl.set sh_ids ~key:(c, t, d, k, b) ~data:i;
          sh_base + i
  in
  (* the tag a value is a shift of: equal for two values iff they stand for
     shifts of one unknown *)
  let base_of v = if is_abs v then mk_abs (cell_of v) (tag_of v) else v in
  let env = Array.create ~len:n_slots wide_unset in
  let n_abs = ref 0 in
  (* for the summary line: the slots that ever held a tag, and the low-bit
     splits made *)
  let ever_tag = Array.create ~len:n_slots false and n_splits = ref 0 in
  (* reads of a tag's low bits ([extract], a low mask, [bvurem] by a power
     of two) and extensions of a tag, each counted when it returns a value;
     only the summary line reads them *)
  let n_lowreads = ref 0 and n_extends = ref 0 in
  let put s v =
    if is_abs env.(s) then decr n_abs;
    if is_abs v then (
      incr n_abs;
      ever_tag.(s) <- true);
    env.(s) <- v
  in
  let with_put s v k =
    let old = env.(s) in
    put s v;
    k ();
    put s old
  in
  let exception Unread of int in
  let exception Refine of int in
  let exception Split of int * int * int in
  let exception Stop of string in
  let points_in sk lo hi = List.filter (Hashtbl.find_exn sk_points sk) ~f:(fun p -> lo <= p && p <= hi) in
  let cells_in sk lo hi =
    List.filter (Hashtbl.find_exn sk_cells sk) ~f:(fun c -> lo <= cell_lo.(c) && cell_hi.(c) <= hi)
  in
  let tags_in_use c =
    if !n_abs = 0 then []
    else
      Array.fold env ~init:[] ~f:(fun acc v ->
          if is_abs v && cell_of v = c && not (List.mem acc (tag_of v) ~equal:Int.equal) then tag_of v :: acc
          else acc)
  in
  (* the low bits known of tag [t] of cell [c] (every holder carries them) *)
  let low_of_tag c t =
    match Array.find env ~f:(fun v -> is_abs v && cell_of v = c && tag_of v = t) with
    | Some v -> low_of v
    | None -> (0, 0)
  in
  let run ~concrete =
    let read_candidates s =
      let sk = slot_sk.(s) and lo, hi = slot_range.(s) in
      let pts = points_in sk lo hi in
      let cells = cells_in sk lo hi in
      pts
      @ List.concat_map cells ~f:(fun c ->
            if concrete then (
              let used = Hash_set.Poly.create () in
              Array.iteri env ~f:(fun i v ->
                  if wsk_equal slot_sk.(i) sk && v <> wide_unset && cell_lo.(c) <= v && v <= cell_hi.(c) then
                    Hash_set.add used v);
              let in_use = List.sort (Hash_set.to_list used) ~compare:Int.compare in
              let fresh =
                let from, step =
                  if cell_lo.(c) <> Int.min_value then (cell_lo.(c), 1)
                  else if cell_hi.(c) <> Int.max_value then (cell_hi.(c), -1)
                  else (0, 1)
                in
                let rec go v =
                  if v < cell_lo.(c) || v > cell_hi.(c) || abs v >= wide_limit then []
                  else if Hash_set.mem used v then go (v + step)
                  else [ v ]
                in
                go from
              in
              in_use @ fresh)
            else
              let tags = tags_in_use c in
              let fresh =
                if cell_infinite c || cell_size c > List.length tags then
                  let rec first t = if List.mem tags t ~equal:Int.equal then first (t + 1) else t in
                  [ mk_abs c (first 0) ]
                else []
              in
              List.map (List.sort tags ~compare:Int.compare) ~f:(fun t -> mk_sh c t 0 (low_of_tag c t)) @ fresh)
    in
    let branch_read s k = List.iter (read_candidates s) ~f:(fun v -> with_put s v k) in
    (* [v (+) d] for a concrete [v] of sort [sk] *)
    let shift_conc sk v d =
      match sk with
      | WInt ->
          let r = v + d in
          if abs r >= wide_limit then raise (Stop "a value of magnitude 2^61 or more") else r
      | WBv w -> (v + d) land ((1 lsl w) - 1)
    in
    (* a tagged value [a] shifted by a concrete [k] of its sort (Definition
       of the shifted tags: [(c, t, d)] plus [k] is [(c, t, d (+) k)]) *)
    let shift sk a k =
      let d = shift_conc sk (off_of a) k in
      mk_sh (cell_of a) (tag_of a) d (low_of a)
    in
    let branch_refine c k =
      if cell_infinite c || cell_size c > max_values then
        raise (Stop (sprintf "a cell of more than %d values is ordered or computed on" max_values));
      let tags = tags_in_use c in
      let n = cell_size c and m = List.length tags in
      let maps = List.fold (List.init m ~f:Fn.id) ~init:1 ~f:(fun acc i -> acc * (n - i)) in
      if maps > max_values * max_values then
        raise (Stop (sprintf "more than %d ways to make a cell's values concrete" (max_values * max_values)));
      let holders = List.filter (List.init n_slots ~f:Fn.id) ~f:(fun i -> is_abs env.(i) && cell_of env.(i) = c) in
      (* a map that contradicts a tag's known low bits stands for no state *)
      let fits t v =
        match low_of_tag c t with 0, _ -> true | kb, bb -> v land ((1 lsl kb) - 1) = bb
      in
      let assign = Hashtbl.Poly.create () in
      let rec go = function
        | [] ->
            let olds = List.map holders ~f:(fun i -> (i, env.(i))) in
            List.iter holders ~f:(fun i ->
                let x = Hashtbl.find_exn assign (tag_of env.(i)) and d = off_of env.(i) in
                put i (if d = 0 then x else shift_conc slot_sk.(i) x d));
            k ();
            List.iter olds ~f:(fun (i, v) -> put i v)
        | t :: rest ->
            for v = cell_lo.(c) to cell_hi.(c) do
              if fits t v && not (Hashtbl.exists assign ~f:(Int.equal v)) then (
                Hashtbl.set assign ~key:t ~data:v;
                go rest;
                Hashtbl.remove assign t)
            done
      in
      go tags
    in
    (* Make the low [kk] bits of tag [t] of cell [c] known: one branch for
       each [b] in [0, 2^kk) that agrees with the bits known already and is
       the low [kk] bits of some value of the cell, writing [(kk, b)] into
       every slot holding the tag.  The tag's value [x] has one such [b], so
       the branches cover every state; a branch whose cell has fewer values
       of those low bits than tags carrying them stands for no state, which
       costs configurations and never a verdict ([NO] is confirmed over
       concrete values).  More than [max_values^2] branches (or a tag no
       slot holds, which no term can produce) refine the cell instead. *)
    let branch_split c t kk k =
      let holders = List.filter (List.init n_slots ~f:Fn.id) ~f:(fun i -> is_abs env.(i) && base_of env.(i) = mk_abs c t) in
      let k0, b0 = match holders with i :: _ -> low_of env.(i) | [] -> (0, 0) in
      if List.is_empty holders || kk > 60 || kk - k0 > 30 || 1 lsl (kk - k0) > max_values * max_values then
        branch_refine c k
      else
      let m = 1 lsl kk and step = 1 lsl k0 in
      let lo = cell_lo.(c) and hi = cell_hi.(c) in
      let olds = List.map holders ~f:(fun i -> (i, env.(i))) in
      for j = 0 to (1 lsl (kk - k0)) - 1 do
        let b = b0 + (j * step) in
        (* the least value of the cell at or above [lo] whose low bits are [b] *)
        let first = lo + ((((b - lo) mod m) + m) mod m) in
        if first <= hi then (
          incr n_splits;
          List.iter olds ~f:(fun (i, v) -> put i (mk_sh c t (off_of v) (kk, b)));
          k ();
          List.iter olds ~f:(fun (i, v) -> put i v))
      done
    in
    let rec atomic : 'a. (unit -> 'a) -> ('a -> unit) -> unit =
     fun f k ->
      match (try `Ok (f ()) with Unread s -> `U s | Refine c -> `R c | Split (c, t, kk) -> `S (c, t, kk)) with
      | `Ok v -> k v
      | `U s -> branch_read s (fun () -> atomic f k)
      | `R c -> branch_refine c (fun () -> atomic f k)
      | `S (c, t, kk) -> branch_split c t kk (fun () -> atomic f k)
    in
    let value s = if env.(s) = wide_unset then raise (Unread s) else env.(s) in
    let ord sk signed v =
      match sk with WBv w when signed && v >= 1 lsl (w - 1) -> v - (1 lsl w) | _ -> v
    in
    (* The span of a value for an atom: an interval [(a, b)] of its readings
       (signed for a signed order, unsigned otherwise) that holds the reading
       of [x (+) d] for every [x] of the tag's cell and on which that reading
       is [x] plus one constant; [None] when the shifted cell wraps around
       [2^w] or, for a signed order, crosses the two signed halves.  A
       concrete value's span is itself, and an unshifted tag's is its cell (a
       cell lies in one signed half), so with no shift made the decisions
       below are exactly those of the search without [offsets].  For the
       integer sort an unbounded end stays [min_int]/[max_int]; a finite end
       and a shift each have magnitude at most 2^61, so their sum does not
       overflow. *)
    let span sk signed v =
      if not (is_abs v) then
        let r = ord sk signed v in
        Some (r, r)
      else
        let c = cell_of v and d = off_of v in
        let lo = cell_lo.(c) and hi = cell_hi.(c) in
        match sk with
        | WInt ->
            Some ((if lo = Int.min_value then lo else lo + d), if hi = Int.max_value then hi else hi + d)
        | WBv w -> (
            let m = 1 lsl w in
            let ab =
              if hi + d < m then Some (lo + d, hi + d)
              else if lo + d >= m then Some (lo + d - m, hi + d - m)
              else None
            in
            match ab with
            | None -> None
            | Some (a, b) ->
                if not signed then Some (a, b)
                else
                  let h = 1 lsl (w - 1) in
                  if b < h then Some (a, b) else if a >= h then Some (a - m, b - m) else None)
    in
    (* the value of a term: concrete, or (only with [offsets]) a tagged
       value shifted by a constant; any other operation on a tag refines its
       cell *)
    (* The low [kk] bits of a tagged bit-vector value [(c, t, d)]: those of
       [x + d], where [x] is the tag's value, so known when the tag's low
       [kk] bits are ([2^kk] divides the slot's [2^w]); otherwise the tag is
       split on them first. *)
    let low a kk =
      let k0, b0 = low_of a in
      if k0 >= kk then ((b0 land ((1 lsl kk) - 1)) + off_of a) land ((1 lsl kk) - 1)
      else raise (Split (cell_of a, tag_of a, kk))
    in
    (* [a] bitwise-and [m - 1], or [a] unsigned-remainder [m], for [m] a power
       of two: its low bits, or [a] itself when [m] is [2^w] *)
    let masked sk a m =
      let kk = Int.ceil_log2 m in
      match sk with WBv w when kk >= w -> a | _ -> if kk = 0 then 0 else low a kk
    in
    (* The value of [a] (of a width [win]) zero- or sign-extended to the
       sort [sk], given [a]'s span for the unsigned resp. signed reading at
       width [win]: on that span the reading is [x + e] for the tag's value
       [x] and one constant [e = lo - lo_c], and the extension keeps the
       reading, so the result is [x] shifted by [e] at the wider width.  With
       no span (the shifted cell wraps, or crosses the signed halves) the
       cell is refined.  An unshifted tag always has both spans, since a cell
       lies in one signed half. *)
    let widen sk a sp =
      match (sk, sp) with
      | WBv w', Some (lo, _) ->
          mk_sh (cell_of a) (tag_of a) ((lo - cell_lo.(cell_of a)) land ((1 lsl w') - 1)) (low_of a)
      | _ -> raise (Refine (cell_of a))
    in
    let counted n v =
      incr n;
      v
    in
    let rec conc = function
      | WVar s ->
          let v = value s in
          if is_abs v && not offsets then raise (Refine (cell_of v)) else v
      | WNum n -> n
      | WOp (op, sk, es) -> (
          let args = List.map es ~f:conc in
          if List.exists args ~f:is_abs then (
            match (op, args) with
            | (OIAdd | OBAdd), [ a; b ] when not (is_abs b) -> shift sk a b
            | (OIAdd | OBAdd), [ a; b ] when not (is_abs a) -> shift sk b a
            | OISub, [ a; b ] when not (is_abs b) -> shift sk a (-b)
            | OBSub, [ a; b ] when not (is_abs b) ->
                shift sk a (match sk with WBv w -> (1 lsl w) - b | WInt -> -b)
            | OBZext win, [ a ] -> counted n_extends (widen sk a (span (WBv win) false a))
            | OBSext win, [ a ] -> counted n_extends (widen sk a (span (WBv win) true a))
            | OBExtract (h, l), [ a ] -> counted n_lowreads (low a (h + 1) lsr l)
            | OBAnd, [ a; b ] when (not (is_abs b)) && b land (b + 1) = 0 ->
                counted n_lowreads (masked sk a (b + 1))
            | OBAnd, [ a; b ] when (not (is_abs a)) && a land (a + 1) = 0 ->
                counted n_lowreads (masked sk b (a + 1))
            | OBUrem, [ a; b ] when (not (is_abs b)) && b > 0 && b land (b - 1) = 0 ->
                counted n_lowreads (masked sk a b)
            | _ -> raise (Refine (cell_of (List.find_exn args ~f:is_abs))))
          else
            try wide_apply op sk args with Wide_overflow -> raise (Stop "a value of magnitude 2^61 or more"))
    in
    let rhs = function WVar s -> value s | e -> conc e in
    let holds rel s = match rel with REq -> s = 0 | RLt -> s < 0 | RLe -> s <= 0 in
    let rel_ne rel s = match rel with REq -> false | _ -> holds rel s in
    (* whether the atom holds of the two values, or a refinement: decided
       by position when the spans are disjoint; between shifts of one tag by
       the shifts ([=] exactly, an order through the spans, on which both
       readings are the one unknown plus a constant); [=] between equal
       shifts of two tags of one cell is false (distinct tags hold distinct
       values and a shift is injective); anything else refines the cell of
       the left tag, or else of the right one *)
    let compare_vals rel signed sk va vb =
      match (is_abs va, is_abs vb) with
      | false, false -> holds rel (Int.compare (ord sk signed va) (ord sk signed vb))
      | _ -> (
          let sa = span sk signed va and sb = span sk signed vb in
          match (sa, sb) with
          | Some (_, b1), Some (a2, _) when b1 < a2 -> rel_ne rel (-1)
          | Some (a1, _), Some (_, b2) when b2 < a1 -> rel_ne rel 1
          | _ ->
              if is_abs va && is_abs vb && base_of va = base_of vb then
                if Poly.equal rel REq then off_of va = off_of vb
                else (
                  match (sk, sa, sb) with
                  | WInt, _, _ -> holds rel (Int.compare (off_of va) (off_of vb))
                  | WBv _, Some (a1, _), Some (a2, _) -> holds rel (Int.compare a1 a2)
                  | WBv _, _, _ -> raise (Refine (cell_of va)))
              else if
                is_abs va && is_abs vb
                && cell_of va = cell_of vb
                && off_of va = off_of vb
                && Poly.equal rel REq
              then false
              else raise (Refine (cell_of (if is_abs va then va else vb))))
    in
    let rec eval = function
      | WTrue -> true
      | WFalse -> false
      | WAtom (rel, signed, sk, a, b) -> compare_vals rel signed sk (rhs a) (rhs b)
      | WNot g -> not (eval g)
      | WAnd (a, b) -> eval a && eval b
      | WOr (a, b) -> eval a || eval b
    in
    let rec exec c k =
      match c with
      | WSkip -> k ()
      | WAssume g -> atomic (fun () -> eval g) (fun b -> if b then k ())
      | WAsg (x, e) -> atomic (fun () -> rhs e) (fun v -> with_put x v k)
      | WSeq (a, b) -> exec a (fun () -> exec b k)
      | WChoice (a, b) ->
          exec a k;
          exec b k
    in
    (* Packed keys: the location, then one entry per live slot -- byte 0
       for not read; a concrete value [v] whose zigzag code [z] is below 252
       as the one byte [z + 4] (every small value of a counter, a flag or a
       program counter), any other as byte 1 and [z] in base 128; a tag as
       byte 2, its cell and its tag; a shifted tag or one with known low bits
       as byte 3, cell, tag, the shift's zigzag code and the low bits [k] and
       [b].  Tags are renumbered per cell by first occurrence in slot order,
       so a configuration is named up to the tags' names.  The encoding is
       injective ([decode] inverts it), so two configurations share a key
       exactly when they are the same up to that renaming. *)
    let buf = Buffer.create 256 in
    let varint u =
      let u = ref u in
      while !u >= 128 do
        Buffer.add_char buf (Char.of_int_exn (!u land 127 lor 128));
        u := !u lsr 7
      done;
      Buffer.add_char buf (Char.of_int_exn !u)
    in
    let zigzag v = (v lsl 1) lxor (v asr 62) and unzigzag u = (u lsr 1) lxor -(u land 1) in
    let renum = Hashtbl.Poly.create () and next_tag = Hashtbl.Poly.create () in
    let key l =
      Buffer.clear buf;
      Hashtbl.clear renum;
      Hashtbl.clear next_tag;
      varint l;
      Array.iter live_arr.(l) ~f:(fun s ->
          let v = env.(s) in
          if v = wide_unset then Buffer.add_char buf '\000'
          else if is_abs v then (
            let c = cell_of v and d = off_of v and kb, bb = low_of v in
            let t =
              match Hashtbl.find renum (base_of v) with
              | Some t -> t
              | None ->
                  let t = Option.value ~default:0 (Hashtbl.find next_tag c) in
                  Hashtbl.set next_tag ~key:c ~data:(t + 1);
                  Hashtbl.set renum ~key:(base_of v) ~data:t;
                  t
            in
            Buffer.add_char buf (if is_sh v then '\003' else '\002');
            varint c;
            varint t;
            if is_sh v then (
              varint (zigzag d);
              varint kb;
              varint bb))
          else
            let z = zigzag v in
            if z < 252 then Buffer.add_char buf (Char.of_int_exn (z + 4))
            else (
              Buffer.add_char buf '\001';
              varint z));
      Buffer.contents buf
    in
    let decode k =
      Array.fill env ~pos:0 ~len:n_slots wide_unset;
      n_abs := 0;
      let pos = ref 0 in
      let rd () =
        let r = ref 0 and sh = ref 0 and fin = ref false in
        while not !fin do
          let b = Char.to_int k.[!pos] in
          incr pos;
          r := !r lor ((b land 127) lsl !sh);
          sh := !sh + 7;
          if b < 128 then fin := true
        done;
        !r
      in
      let l = rd () in
      Array.iter live_arr.(l) ~f:(fun s ->
          let ty = Char.to_int k.[!pos] in
          incr pos;
          match ty with
          | 0 -> ()
          | 1 -> put s (unzigzag (rd ()))
          | 2 ->
              let c = rd () in
              let t = rd () in
              put s (mk_abs c t)
          | 3 ->
              let c = rd () in
              let t = rd () in
              let d = unzigzag (rd ()) in
              let kb = rd () in
              let bb = rd () in
              put s (mk_sh c t d (kb, bb))
          | z -> put s (unzigzag (z - 4)));
      l
    in
    let exception Bound in
    let exception Found in
    let macro_succs k =
      let l = decode k in
      let inner = Hash_set.create (module String) in
      let succs = Hash_set.create (module String) in
      let rec expand l =
        List.iter out.(l) ~f:(fun (c, l', reset) ->
            exec c (fun () ->
                let olds = Array.map reset ~f:(fun s -> env.(s)) in
                Array.iter reset ~f:(fun s -> put s wide_unset);
                (if is_cut.(l') then Hash_set.add succs (key l')
                 else
                   let k' = key l' in
                   if not (Hash_set.mem inner k') then (
                     if Hash_set.length inner >= max_states then raise Bound;
                     Hash_set.add inner k';
                     expand l'));
                Array.iteri reset ~f:(fun i s -> put s olds.(i))))
      in
      expand l;
      Hash_set.to_list succs
    in
    let mark = Hashtbl.create (module String) in
    let k0 = key start_id in
    try
      Hashtbl.set mark ~key:k0 ~data:0;
      let stack = Stack.create () in
      Stack.push stack (k0, ref (macro_succs k0));
      while not (Stack.is_empty stack) do
        let k, rest = Stack.top_exn stack in
        match !rest with
        | [] ->
            Hashtbl.set mark ~key:k ~data:1;
            ignore (Stack.pop_exn stack : string * string list ref)
        | k' :: tl -> (
            rest := tl;
            match Hashtbl.find mark k' with
            | Some 0 -> raise Found
            | Some _ -> ()
            | None ->
                if Hashtbl.length mark >= max_states then raise Bound;
                Hashtbl.set mark ~key:k' ~data:0;
                Stack.push stack (k', ref (macro_succs k')))
      done;
      `Done (Terminates, Hashtbl.length mark)
    with
    | Found -> `Done (Infinite_run, Hashtbl.length mark)
    | Bound -> `Bound (Hashtbl.length mark)
    | Stop r -> `Stop r
  in
  let first = run ~concrete:false in
  (* one summary line of the abstract search: the state slots that never
     held a tag (kept concrete throughout) and those that did, the
     nondeterministic draws, the low-bit splits, the low-bit reads and the
     extensions of a tag that returned a value, and the cut locations *)
  Option.iter stats ~f:(fun f ->
      let state = List.filter (List.init n_slots ~f:Fn.id) ~f:(fun i -> not slot_draw.(i)) in
      let r = List.count state ~f:(fun i -> ever_tag.(i)) in
      f
        (sprintf
           "explicit-search-wide: K=%d R=%d draws=%d lowbits-splits=%d lowbits-reads=%d extends=%d cut-points=%d"
           (List.length state - r) r
           (Array.count slot_draw ~f:Fn.id)
           !n_splits !n_lowreads !n_extends (Array.count is_cut ~f:Fn.id)));
  match first with
  | `Done (Terminates, n) -> Wide_decided (Terminates, n)
  | `Bound n -> Wide_bound n
  | `Stop r -> Wide_stopped r
  | `Done (Infinite_run, n) -> (
      match run ~concrete:true with
      | `Done (Infinite_run, _) -> Wide_decided (Infinite_run, n)
      | `Done (Terminates, _) ->
          Wide_stopped "a cycle was found, but none over the concrete values tried"
      | `Bound _ -> Wide_stopped "a cycle was found; its concrete confirmation went past the bound"
      | `Stop r -> Wide_stopped ("a cycle was found; its concrete confirmation stopped: " ^ r))

(* [decide_wide ~max_states ~max_values lts]: the wide search's answer
   (above).  A [Wide_decided] verdict is the system's: [Terminates] from an
   exhaustive search of an abstraction every concrete step is simulated by,
   [Infinite_run] only when a search over concrete values closed a cycle,
   which is a real infinite run.  Every other answer is no answer.
   [offsets] (default false) turns on the shifted tags above; the contract
   is the same either way.  [stats], when given, receives one summary line
   of the abstract search once it ends (not when the input is declined). *)
let decide_wide ?offsets ?stats ~max_states ~max_values lts =
  try decide_wide_exn ?offsets ?stats ~max_states ~max_values lts with Wide_decline r -> Wide_declined r
