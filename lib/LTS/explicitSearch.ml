(* Explicit-state decision of termination for transition systems whose data
   is only ever compared with constants.

   THE SHAPE ([in_shape]).  Every variable an assignment writes is an integer
   variable, and
   - every assignment is [x := c] (an integer numeral), [x := y] (a copy) or
     [x := n] with [n] a nondeterministic value, unsized or sized (of a C
     type's range, which its name gives);
   - every guard is built with [not], [and], [or], [true] and [false] from
     atoms [t1 = t2] and [t1 <> t2] whose sides are variables or numerals;
     two distinct variables compared and a sized nondeterministic value are
     not both admitted.
   No error, cut-point or Buechi location is named.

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

let is_unsized_nondet x =
  let n = Ident.name_of_tvar x in
  String.is_prefix n ~prefix:nondet_prefix
  && not (String.contains n '_')

(* The range of a sized nondeterministic value [#nondetN_<bits>_<s|u>]
   ([Problem.mk_nondet]), when its name gives one *)
let sized_nondet_range x =
  let n = Ident.name_of_tvar x in
  if not (String.is_prefix n ~prefix:nondet_prefix) then None
  else
    match String.split ~on:'_' n with
    | [ _; bits; signed ] -> (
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

let side_of t =
  match int_const t with
  | Some n -> SConst n
  | None -> (
      match t with Term.Var (x, _, _) -> SVar x | _ -> raise Out_of_shape)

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
      if is_nondet x then raise Out_of_shape;
      match int_const t with
      | Some n -> CConst (x, n)
      | None -> (
          match t with
          | Term.Var (y, _, _)
            when is_nondet y
                 || not
                      (String.is_prefix (Ident.name_of_tvar y)
                         ~prefix:nondet_prefix) ->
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
