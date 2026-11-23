(* Labelled transition systems (control-flow automata whose edges carry guarded
   commands: assumptions, assignments, sequencing and nondeterministic choice),
   the common form of the T2 and integer-transition-system frontends, with the
   property to verify (safety, termination, their negations, mu-calculus or
   relational).  Beside the syntax and the type inference of its variables, this
   provides a weakest-precondition transformer over commands ([wp]), the
   bounding of sized nondeterministic values to their machine range
   ([bind_nondet]), and [analyze], which simplifies the automaton by contracting
   edges and pass-through locations and returns its live variables and a set of
   cut points covering every cycle.  Nondeterministic values are fresh variables
   whose names begin with [#nondet], and a sized one carries its width and
   signedness in its name, which [range_of_nondet] reads back. *)
open Core
open Graph
open Common.Ext
open Common.Util
open Common.Combinator
open Ast
open Ast.LogicOld

let nondet_count = Atomic.make 0 (* global-ok: linearizable process-wide fresh names *)
let nondet_prefix = "#nondet"

let mk_nondet size =
  let number = Atomic.fetch_and_add nondet_count 1 + 1 in
  match size with
  | None -> Ident.Tvar (nondet_prefix ^ string_of_int number)
  | Some (bits, signed) ->
      Ident.Tvar
        (nondet_prefix
        ^ string_of_int number
        ^ "_" ^ string_of_int bits
        ^ if signed then "_s" else "_u")

(* an input the grammar accepts but that states no transition system *)
exception Malformed of string

type lts =
  string option (* start *)
  * sort_env_list (* types *)
  * string option (* error *)
  * string option (* cutpoint *)
  * transition list
  * string list option
(* the Buechi locations of a [BUCHI] line, if one is given: the acceptance
   condition of the Buechi modes, which visit them infinitely often; every
   other mode ignores it, since it states a property, not the program *)

and transition = string * command * string

and command =
  | Skip
  | Assume of LogicOld.Formula.t
  | Subst of (Ident.tvar * LogicOld.Sort.t) * LogicOld.Term.t
  | Seq of command * command
  | Choice of command * command

(* [Buchi]: every run visits the [BUCHI] locations infinitely often (UB-PA of
   Chatterjee et al., FM 2024).  [ExBuchi]: some run does (their EB-PA).  A
   run is infinite; a state without a successor ends no run. *)
type mode = Safe | NonSafe | Term | NonTerm | MuCal | Rel | Buchi | ExBuchi
type t = lts * mode

let seq = function
  | [] -> Skip
  | c :: cs -> List.fold_left ~init:c cs ~f:(fun c1 c2 -> Seq (c1, c2))

let seq = List.filter ~f:(Stdlib.( <> ) Skip) >> seq

let choice = function
  | [] -> assert false
  | c :: cs -> List.fold_left ~init:c cs ~f:(fun c1 c2 -> Choice (c1, c2))

let subst = List.map2_exn ~f:(fun arg term -> Subst (arg, term))

let commands_of_formula ~print args rel =
  let rel =
    let rel =
      Typeinf.typeinf_formula ~print ~default:(Some T_int.SInt (*ToDo*)) rel
    in
    if Formula.is_quantifier_free rel then rel
    else Z3Smt.Z3interface.qelim ~id:None ~fenv:(LogicOld.get_fenv ()) rel
  in
  let args_set = Set.Poly.of_list @@ List.map ~f:fst args in
  let phis_cond, phis_rest =
    Set.partition_tf (Formula.conjuncts_of rel) ~f:(fun phi ->
        Set.are_disjoint (Formula.fvs_of phi) args_set)
  in
  let sub, phis_rest, phis_cond =
    let rec loop (sub, phis_rest, phis_cond) =
      let sub', phis_rest' =
        Set.partition_map phis_rest ~f:(fun phi ->
            try
              let t1, t2, _ = Formula.let_eq phi in
              (*ToDo: the following code is ad hoc*)
              if
                Term.is_var t1
                && Set.mem args_set (Term.tvar_of t1)
                && Set.are_disjoint (Term.fvs_of t2) args_set
              then First (fst @@ Term.let_var t1, t2)
              else if
                Term.is_var t2
                && Set.mem args_set (Term.tvar_of t2)
                && Set.are_disjoint (Term.fvs_of t1) args_set
              then First (fst @@ Term.let_var t2, t1)
              else Second phi
            with exn_ when not (Common.Timer.is_async exn_) -> Second phi)
      in
      if Set.is_empty sub' then (sub, phis_rest, phis_cond)
      else
        let sub', phiss_rest =
          List.unzip
          @@ List.map ~f:(fun res ->
              let arg = fst @@ List.hd_exn res in
              match List.map ~f:snd res with
              | [] -> assert false
              | t :: ts ->
                  ( (arg, t),
                    Set.Poly.of_list
                    @@ List.map ts
                         ~f:(Formula.eq (Tuple2.uncurry Term.mk_var arg)) ))
          @@ List.classify (fun x y -> Stdlib.(fst x = fst y))
          @@ Set.to_list sub'
        in
        let subst =
          Map.Poly.of_alist_exn @@ List.map sub' ~f:(fun ((x, _), t) -> (x, t))
        in
        loop
          ( Set.union sub @@ Set.Poly.of_list sub',
            Set.Poly.map phis_rest' ~f:(Formula.subst subst),
            Set.union phis_cond
            @@ Set.Poly.map ~f:(Formula.subst subst)
            @@ Set.Poly.union_list phiss_rest )
    in
    loop (Set.Poly.empty, phis_rest, phis_cond)
  in
  let sub = Map.of_set_exn sub in
  let phi_rest = Formula.and_of @@ Set.to_list phis_rest in
  Assume (Formula.and_of @@ Set.to_list phis_cond)
  :: List.map args ~f:(fun arg ->
      if Map.Poly.mem sub arg then Subst (arg, Map.Poly.find_exn sub arg)
      else Subst (arg, Term.mk_var (mk_nondet None (*ToDo*)) (snd arg)))
  @ [ Assume phi_rest ]

let rec term_sort_env_of_command = function
  | Skip -> Set.Poly.empty
  | Assume atm -> Formula.term_sort_env_of atm
  | Subst ((x, s), t) -> Set.add (Term.term_sort_env_of t) (x, s)
  | Seq (c1, c2) | Choice (c1, c2) ->
      Set.union (term_sort_env_of_command c1) (term_sort_env_of_command c2)

let term_sort_env_of_transition (_, c, _) = term_sort_env_of_command c

let term_sort_env_of (_, _, _, _, trs, _) =
  Set.Poly.union_list @@ List.map ~f:term_sort_env_of_transition trs

let rec tvs_of_command = function
  | Skip -> Set.Poly.empty
  | Assume atm -> Formula.tvs_of atm
  | Subst ((x, _s), t) -> Set.add (Term.tvs_of t) x
  | Seq (c1, c2) | Choice (c1, c2) ->
      Set.union (tvs_of_command c1) (tvs_of_command c2)

let tvs_of_transition (_, c, _) = tvs_of_command c

let tvs_of (_, _, _, _, trs, _) =
  Set.Poly.union_list @@ List.map ~f:tvs_of_transition trs

(* whether a command divides: [/] and its signed and unsigned forms, read as
   the numeric division the parser builds before typing *)
let rec divides = function
  | Skip -> false
  | Assume phi -> Set.exists (Formula.funsyms_of phi) ~f:is_division
  | Subst (_, t) -> Set.exists (Term.funsyms_of t) ~f:is_division
  | Seq (c1, c2) | Choice (c1, c2) -> divides c1 || divides c2

and is_division = function
  | T_num.NDiv _ | T_int.Div _ | T_bv.BVDiv _ -> true
  | _ -> false

(* How [/] is read in a file with a [BUCHI] line, the dialect of LTL-VerP
   (Chatterjee et al., FM 2024), whose reader divides exactly by a constant (a
   rational coefficient), where T2's [/] truncates.  A file without a [BUCHI]
   line is T2's and is always read with truncation.
   - [Exact]: the rational reading, over integer variables ([exact_division]).
   - [Truncate]: T2's integer division, truncating towards zero.
   - [Refuse]: such a file is refused when it divides. *)
type division = Exact | Truncate | Refuse [@@deriving yojson]

(* How a linear-time property of a transition system is reduced to an
   acceptance condition on a product with an automaton ([-p ltsmucal]'s
   [(ltl ...)], and its [(automaton ... accepts)] with a nondeterministic
   automaton; every other form ignores the route).
   - [Existential_negation]: a nondeterministic Buechi automaton of the
     negated property (for [(automaton ... accepts)], Spot's complement of
     the given automaton); a run of the product that the automaton accepts
     is a violation, so the property holds iff no such run exists.  Exact
     for every automaton.
   - [Universal_deterministic]: a deterministic parity automaton of the
     property itself, with any number of priorities (for
     [(automaton ... accepts)], Spot's determinisation of the given
     automaton); the property holds iff the automaton accepts every run of
     the product.  Exact because the automaton is deterministic: a product
     fixes the automaton's choice from the past alone, which loses
     completeness for a nondeterministic one.  Where Spot gives no
     deterministic complete automaton of an LTL formula, the existential
     route is taken instead and standard error says so.
   Both routes give the same verdict; they differ in the size and shape of
   the equation system, so the choice moves only which answers a budget
   reaches. *)
type automaton_route = Existential_negation | Universal_deterministic
[@@deriving yojson]

type automaton = {
  route : automaton_route; [@default Existential_negation]
}
[@@deriving yojson]

let default_automaton = { route = Existential_negation }

(* Set by the reader for the file it reads. *)
let division = ref Exact

(* How the commands of one T2 block (a [FROM]/[TO] transition) are read.
   - [Sequential]: in their written order, each command on the state the
     previous one left, so an assignment's right-hand side reads every
     earlier assignment of the block.  This is T2's own reading (T2, at
     github.com/mmjb/T2, translates a block's commands in order by SSA, and
     its shipped inputs rely on it: [lt_21 := nondet(); x_18 := lt_21;]).
   - [Simultaneous]: every assignment's right-hand side is evaluated on the
     state the block is entered in, and the block assigns all its variables
     at once; [simultaneous_block] gives the exact definition and the shapes
     it refuses.  This is the reading of the transition systems of
     LTL-VerP (Chatterjee et al., FM 2024), whose model gives each
     transition one update function of the whole valuation, and whose
     translations from C rely on it ([t := i; i := j; j := i;] is the swap
     [i, j := j, i]).
   Nothing in a file says which reading its author meant, so the choice is
   the user's; it is never taken from the file's content. *)
type block_reading = Sequential | Simultaneous

(* The reading of the T2 files the user names (on the command line, or in a
   [.mucal] or [.rel] specification), set once from the configuration's
   frontend member before any file is read; [LTS.Parser.from_file] reads it as its default.  Text
   that CoAR's own translators write is read sequentially whatever this
   says, since it is written for T2's reading. *)
let file_block_reading = ref Sequential (* global-ok: set once per process *)

(* [simultaneous_block ~fresh cmds]: the commands of one block, in written
   order, rewritten so that reading the result sequentially is reading
   [cmds] simultaneously.

   Assumes: [cmds] holds only [Skip], [Assume] and [Subst] (the commands the
   T2 grammar builds for a block); [fresh w] is a variable that occurs
   nowhere in the file, the same one for every call with the same [w], and
   distinct for distinct [w].

   The simultaneous reading, for entry state [s]: an assignment [x := e]
   gives [x] the value of [e] in [s]; each [nondet()] in [e] is a fresh
   value of its own, as in the sequential reading (a nondet is not a state
   variable, so the two readings treat it alike); an [assume(c)] holds or
   blocks according to [c] in [s]; the successor state is [s] with every
   assigned variable updated at once.  Two shapes have no such meaning and
   are refused with [Malformed]:
   - a variable assigned twice in the block (which value it takes is
     undefined once the assignments are simultaneous);
   - an [assume] that reads a variable an earlier assignment of the block
     wrote (whether it constrains the entry value or the new one is
     undefined).
   An [assume] that reads no earlier-assigned variable means the same in
   either place, so it is kept where it is written.

   Guarantees: a variable [w] that is assigned and then read by a later
   assignment of the block is copied once, [fresh w := w], immediately
   before the block's first assignment (so on the entry state), and every
   read of [w] by an assignment written after [w]'s own assignment reads
   [fresh w] instead; copies come in the order of their first such read.
   A block where no assignment reads an earlier-assigned variable is
   returned unchanged (the same list), so on such blocks the two readings
   give the same problem. *)
let simultaneous_block ~fresh cmds =
  let need, _written, rev_cmds =
    List.fold cmds ~init:([], Set.Poly.empty, [])
      ~f:(fun (need, written, acc) -> function
      | Skip -> (need, written, Skip :: acc)
      | Assume phi as c ->
          (match Set.find (Formula.tvs_of phi) ~f:(Set.mem written) with
          | Some w ->
              raise
                (Malformed
                   (sprintf
                      "simultaneous assignment: an assume reads %s after the \
                       block assigned it, and whether it constrains the entry \
                       value or the new one is undefined"
                      (Ident.name_of_tvar w)))
          | None -> ());
          (need, written, c :: acc)
      | Subst ((x, s), t) ->
          if Set.mem written x then
            raise
              (Malformed
                 (sprintf
                    "simultaneous assignment: %s is assigned twice in one \
                     block, and its value is then undefined"
                    (Ident.name_of_tvar x)));
          let reads =
            List.filter (Set.to_list (Term.tvs_of t)) ~f:(Set.mem written)
          in
          let need =
            need
            @ List.filter reads ~f:(fun w ->
                not (List.mem need w ~equal:Ident.tvar_equal))
          in
          let t =
            if List.is_empty reads then t
            else
              Term.rename
                (Map.Poly.of_alist_exn
                   (List.map reads ~f:(fun w -> (w, fresh w))))
                t
          in
          (need, Set.add written x, Subst ((x, s), t) :: acc)
      | Seq _ | Choice _ ->
          (* the T2 grammar builds neither inside a block *)
          raise
            (Malformed
               "simultaneous assignment: a block holds a sequence or a choice"))
  in
  if List.is_empty need then cmds
  else
    let sort_of w =
      List.find_map cmds ~f:(function
        | Subst ((x, s), _) when Ident.tvar_equal x w -> Some s
        | _ -> None)
      |> Option.value_exn
    in
    let copies =
      List.map need ~f:(fun w ->
          let s = sort_of w in
          Subst ((fresh w, s), Term.mk_var w s))
    in
    let rec insert = function
      | Subst _ :: _ as rest -> copies @ rest
      | c :: rest -> c :: insert rest
      | [] -> copies
    in
    insert (List.rev rev_cmds)

(* [simultaneous_blocks ~reserved blocks]: [simultaneous_block] on every
   block of a file, [blocks] being its transitions with their commands in
   written order and [reserved] the variables the file mentions outside them
   (its TYPE declarations and its PRE).  The copy of [w] is named [__o_w],
   or [__o_w_<n>] with the least [n] that makes it fresh: distinct from
   every variable of the file and from every other copy, and the same in
   every block, which is sound because a copy is written before it is read
   in each block that reads it. *)
let simultaneous_blocks ~reserved blocks =
  let used =
    ref
      (Set.Poly.union_list
         (reserved
         :: List.concat_map blocks ~f:(fun (_, cmds, _) ->
             List.map cmds ~f:tvs_of_command)))
  in
  let copies = Hashtbl.Poly.create () in
  let fresh w =
    Hashtbl.find_or_add copies w ~default:(fun () ->
        let base = "__o_" ^ Ident.name_of_tvar w in
        let rec pick n =
          let v = Ident.Tvar (if n = 0 then base else sprintf "%s_%d" base n) in
          if Set.mem !used v then pick (n + 1) else v
        in
        let v = pick 0 in
        used := Set.add !used v;
        v)
  in
  List.map blocks ~f:(fun (f, cmds, t) ->
      (f, simultaneous_block ~fresh cmds, t))

(* [Inexact why]: a division the exact reading cannot state over integer
   variables, which the reader reports as a malformed input. *)
exception Inexact of string

(* The integer value of a closed, division-free constant term built from
   numerals by [-], [+], [*]; [None] for anything else. *)
let rec const_of = function
  | Term.FunApp (T_num.Value (n, _), [], _) -> (
      (* a rational numeral is not an integer constant *)
      try Some (Z.of_string n)
      with exn_ when not (Common.Timer.is_async exn_) -> None)
  | Term.FunApp (T_num.NNeg _, [ a ], _) -> Option.map (const_of a) ~f:Z.neg
  | Term.FunApp (T_num.NAdd _, [ a; b ], _) ->
      Option.map2 (const_of a) (const_of b) ~f:Z.add
  | Term.FunApp (T_num.NSub _, [ a; b ], _) ->
      Option.map2 (const_of a) (const_of b) ~f:Z.sub
  | Term.FunApp (T_num.NMul _, [ a; b ], _) ->
      Option.map2 (const_of a) (const_of b) ~f:Z.mul
  | _ -> None

(* [den t]: a positive integer d such that d * t, with [/] read as exact
   division, is a polynomial with integer coefficients in the variables of
   [t] (for d = 1, [t] has no division).  Raises [Inexact] for a division by
   anything but a nonzero integer constant, and for a division under an
   operator other than [-], [+], [*], whose exact value a scaling cannot
   reach. *)
let rec den t =
  match t with
  | Term.FunApp (T_num.NNeg _, [ a ], _) -> den a
  | Term.FunApp ((T_num.NAdd _ | T_num.NSub _), [ a; b ], _) ->
      Z.lcm (den a) (den b)
  | Term.FunApp (T_num.NMul _, [ a; b ], _) -> Z.mul (den a) (den b)
  | Term.FunApp (T_num.NDiv _, [ a; c ], _) -> (
      match const_of c with
      | Some c when not (Z.equal c Z.zero) -> Z.mul (den a) (Z.abs c)
      | _ ->
          raise
            (Inexact
               "a division whose divisor is not a nonzero integer constant"))
  | t ->
      if Set.exists (Term.funsyms_of t) ~f:is_division then
        raise (Inexact "a division under an operator other than -, +, *")
      else Z.one

let mul_const k t =
  if Z.equal k Z.one then t
  else if Z.equal k Z.minus_one then T_num.mk_nneg t
  else T_num.mk_nmul (T_num.mk_value (Z.to_string k)) t

(* [scale k t] assumes [den t] divides [k] (either sign) and returns a term
   without division equal to k * t for every integer (indeed rational)
   valuation, [/] in [t] read as exact division: by induction on [t], since
   den(a + b) and den(a - b) divide k, den(a * b) = den a * den b, and
   den(a / c) = den a * |c|. *)
let rec scale k t =
  if Z.equal (den t) Z.one then mul_const k t
  else
    match t with
    | Term.FunApp (T_num.NNeg _, [ a ], _) -> T_num.mk_nneg (scale k a)
    | Term.FunApp (T_num.NAdd _, [ a; b ], _) ->
        T_num.mk_nadd (scale k a) (scale k b)
    | Term.FunApp (T_num.NSub _, [ a; b ], _) ->
        T_num.mk_nsub (scale k a) (scale k b)
    | Term.FunApp (T_num.NMul _, [ a; b ], _) ->
        let da = den a in
        T_num.mk_nmul (scale da a) (scale (Z.divexact k da) b)
    | Term.FunApp (T_num.NDiv _, [ a; c ], _) ->
        scale (Z.divexact k (Option.value_exn (const_of c))) a
    | _ -> assert false (* [den] is 1 on every other shape, or raised *)

(* A comparison or an equation with a division, multiplied on both sides by
   the positive lcm of the sides' denominators, which preserves its truth
   value over the rationals, hence over integer valuations.  Any other atom
   must not divide. *)
let exact_atom atom =
  match atom with
  | Atom.App
      ( (Predicate.Psym
           ( T_bool.Eq | T_bool.Neq | T_num.NGeq _ | T_num.NLeq _
           | T_num.NGt _ | T_num.NLt _ ) as p),
        [ t1; t2 ],
        info ) ->
      let l = Z.lcm (den t1) (den t2) in
      if Z.equal l Z.one then atom
      else Atom.mk_app ~info p [ scale l t1; scale l t2 ]
  | atom ->
      if Set.exists (Formula.funsyms_of (Formula.mk_atom atom)) ~f:is_division
      then raise (Inexact "a division in an atom that is not a comparison")
      else atom

(* [exact_division ~tmp c]: [c] with [/] read as exact division by a
   constant over integer variables, stated without division.
   - In a guard, every comparison is scaled by [exact_atom].
   - An assignment [x := t] whose [den t] is d > 1 becomes
     [tmp := nondet; assume(d * tmp = d * t); x := tmp]: its successors are
     exactly those where [x] is the integer equal to [t], and there is none
     when [t] is not an integer.  The intermediate [tmp] is needed because
     the weakest precondition binds a nondet variable at the command it
     occurs in, so a nondet in the guard and the same nondet in the
     assignment would be bound separately.
   Assumes [tmp] is an integer variable that no command of the input
   mentions; then every read of [tmp] follows a write of it in the same
   sequence, so one such variable serves every rewritten assignment and is
   dead at every location.  Preserves: the integer successor states of every
   state, [tmp] projected away.  Raises [Inexact] (see [den]). *)
let rec exact_division ~tmp = function
  | Skip -> Skip
  | Assume phi -> Assume (Formula.map_atom phi ~f:(exact_atom >> Formula.mk_atom))
  | Subst ((x, s), t) as c ->
      let d = den t in
      if Z.equal d Z.one then c
      else
        let v = (tmp, T_int.SInt) in
        let nd = Term.mk_var (mk_nondet None) T_int.SInt in
        Seq
          ( Seq
              ( Subst (v, nd),
                Assume
                  (Formula.eq
                     (mul_const d (Term.mk_var (fst v) T_int.SInt))
                     (scale d t)) ),
            Subst ((x, s), Term.mk_var (fst v) T_int.SInt) )
  | Seq (c1, c2) -> Seq (exact_division ~tmp c1, exact_division ~tmp c2)
  | Choice (c1, c2) ->
      Choice (exact_division ~tmp c1, exact_division ~tmp c2)

let print_log = false

let rec cgen_command senv = function
  | Skip -> (senv, Set.Poly.empty)
  | Assume atm ->
      Typeinf.cgen_formula
        ~print:(fun s -> if print_log then print_endline (force s) else ())
        senv atm
  | Subst ((x, s), t) -> (
      let senv, s', constrs =
        Typeinf.cgen_term
          ~print:(fun s -> if print_log then print_endline (force s) else ())
          senv t
      in
      ( senv,
        match Map.Poly.find senv x with
        | None -> Set.add constrs (Typeinf.CEq (s, s'))
        | Some s'' ->
            Set.add
              (Set.add constrs (Typeinf.CEq (s'', s)))
              (Typeinf.CEq (s'', s')) ))
  | Seq (c1, c2) | Choice (c1, c2) ->
      let senv, cs1 = cgen_command senv c1 in
      let senv, cs2 = cgen_command senv c2 in
      (senv, Set.union cs1 cs2)

let cgen_transition senv (_, c, _) = cgen_command senv c

let rec subst_sorts_command senv map = function
  | Skip -> Skip
  | Assume atm -> Assume (Formula.subst_sorts map atm)
  | Subst ((x, s), t) ->
      Subst
        ( ( x,
            match Map.find senv x with
            | Some s -> s
            | None -> Term.subst_sorts_sort map s ),
          Term.subst_sorts map t )
  | Seq (c1, c2) ->
      Seq (subst_sorts_command senv map c1, subst_sorts_command senv map c2)
  | Choice (c1, c2) ->
      Choice (subst_sorts_command senv map c1, subst_sorts_command senv map c2)

let subst_sorts_trans senv map (f, c, t) = (f, subst_sorts_command senv map c, t)

let rec str_of_command = function
  | Skip -> "skip;\n"
  | Assume atom ->
      sprintf "assume(%s);\n" (LogicOld.Formula.str_of ~priority:20 atom)
  | Subst ((x, sort), t) ->
      if false then
        sprintf "%s := %s;\n" (Ident.name_of_tvar x) (LogicOld.Term.str_of t)
      else
        sprintf "%s : %s := %s;\n" (Ident.name_of_tvar x)
          (Term.str_of_sort sort) (LogicOld.Term.str_of t)
  | Seq (c1, c2) -> str_of_command c1 ^ str_of_command c2
  | Choice (c1, c2) ->
      "(\n" ^ str_of_command c1 ^ ") || (\n" ^ str_of_command c2 ^ ");\n"

let str_of_transition (from, c, to_) =
  sprintf "FROM: %s;\n%sTO: %s;\n\n" from (str_of_command c) to_

let str_of_lts (s, _ (*ToDo*), e, c, trans, b) =
  (match s with None -> "" | Some s -> sprintf "START: %s;\n" s)
  ^ (match e with None -> "" | Some e -> sprintf "ERROR: %s;\n" e)
  ^ (match b with
    | None -> ""
    | Some b -> sprintf "BUCHI: {%s};\n" (String.concat ~sep:", " b))
  ^ (match c with None -> "" | Some c -> sprintf "CUTPOINT: %s;\n" c)
  ^ String.concat_map_list ~f:str_of_transition trans

(* [resolve_bv_widths trans]: every bit-vector width and signedness the file
   leaves open, made explicit.  A sort [SBV None], and a bit-vector symbol whose
   width ([BVAnd None], [BVNum (None, _)], ...) or signedness ([BVLeq (_, None)])
   is [None], means the reading's default width and signedness ([width],
   [signed]: the [Bit_vector] reading's [default_width] and [default_signed]);
   here that reading is written into the terms.  An operation's open width is
   taken from a bit-vector operand whose width is known, and from [width]
   otherwise (a literal, [int_to_bv]).
   Why: a width left open reached the solver as the sort [bv?], while a model
   read back from Z3 gives the same variable the sort [bv32]; the readers of a
   model match a variable by name AND sort, so they dropped every such value, a
   counterexample's point became a parameter, and the synthesizer, grounding the
   parameter at the default point [0] where the counterexample's guard [x > 0]
   is false, received an example that excluded nothing and proposed the same
   candidate for ever.
   Contract: the result has no [SBV None] sort (also as an array's index or
   element) and no open width or signedness on a symbol matched below; it denotes what the input denoted under
   that width and signedness.  Each sort or symbol rewritten is counted as the
   phase-time event [lts/bv-default-width]. *)
let resolve_bv_widths ~width ~signed trans =
  let dflt = Some width in
  let dsigned = Some signed in
  let note () = Common.PhaseTime.event "lts/bv-default-width" in
  (* an array's index and element sorts too: a T2 array of bit-vectors is
     [SArray (SBV None, SBV None)] when nothing states their widths *)
  let rec sort = function
    | T_bv.SBV None ->
        note ();
        T_bv.SBV dflt
    | T_array.SArray (s1, s2) -> T_array.SArray (sort s1, sort s2)
    | s -> s
  in
  let signed = function
    | None ->
        note ();
        dsigned
    | s -> s
  in
  (* the width of the first operand whose bit-vector width is known *)
  let width_of args =
    match
      List.find_map args ~f:(fun t ->
          match Term.sort_of t with
          | T_bv.SBV (Some _ as w) -> Some w
          | _ -> None)
    with
    | Some w -> w
    | None -> dflt
  in
  let width args = function
    | None ->
        note ();
        width_of args
    | w -> w
  in
  let fsym args = function
    | T_bv.BVNum (None, n) ->
        note ();
        T_bv.BVNum (dflt, n)
    | T_bv.BVNot w -> T_bv.BVNot (width args w)
    | T_bv.BVAnd w -> T_bv.BVAnd (width args w)
    | T_bv.BVOr w -> T_bv.BVOr (width args w)
    | T_bv.BVXor w -> T_bv.BVXor (width args w)
    | T_bv.BVNand w -> T_bv.BVNand (width args w)
    | T_bv.BVNor w -> T_bv.BVNor (width args w)
    | T_bv.BVXnor w -> T_bv.BVXnor (width args w)
    | T_bv.BVNeg w -> T_bv.BVNeg (width args w)
    | T_bv.BVAdd w -> T_bv.BVAdd (width args w)
    | T_bv.BVSub w -> T_bv.BVSub (width args w)
    | T_bv.BVMul w -> T_bv.BVMul (width args w)
    | T_bv.BVDiv (w, s) -> T_bv.BVDiv (width args w, signed s)
    | T_bv.BVRem (w, s) -> T_bv.BVRem (width args w, signed s)
    | T_bv.BVSMod w -> T_bv.BVSMod (width args w)
    | T_bv.BVSHL w -> T_bv.BVSHL (width args w)
    | T_bv.BVLSHR w -> T_bv.BVLSHR (width args w)
    | T_bv.BVASHR w -> T_bv.BVASHR (width args w)
    | T_bv.BVEXTRACT (w, h, l) -> T_bv.BVEXTRACT (width args w, h, l)
    | T_bv.BVSEXT (w, ext) -> T_bv.BVSEXT (width args w, ext)
    | T_bv.BVZEXT (w, ext) -> T_bv.BVZEXT (width args w, ext)
    | T_bv.BVCONCAT (w1, w2) -> (
        match args with
        | [ t1; t2 ] -> T_bv.BVCONCAT (width [ t1 ] w1, width [ t2 ] w2)
        | _ -> T_bv.BVCONCAT (width [] w1, width [] w2))
    | T_irb.IntToBV w -> T_irb.IntToBV (width [] w)
    | T_irb.BVToInt (w, s) -> T_irb.BVToInt (width args w, signed s)
    | T_array.AConst (s1, s2) -> T_array.AConst (sort s1, sort s2)
    | T_array.AStore (s1, s2) -> T_array.AStore (sort s1, sort s2)
    | T_array.ASelect (s1, s2) -> T_array.ASelect (sort s1, sort s2)
    | sym -> sym
  in
  (* [map_term] rebuilds bottom-up, so an operand's width is resolved before
     its operation reads it *)
  let term =
    Term.map_term true ~f:(function
      | Term.Var (x, s, info) -> Term.mk_var x (sort s) ~info
      | Term.FunApp (sym, args, info) ->
          Term.mk_fsym_app (fsym args sym) args ~info
      | t -> t)
  in
  let psym args = function
    | T_bv.BVLeq (w, s) -> T_bv.BVLeq (width args w, signed s)
    | T_bv.BVGeq (w, s) -> T_bv.BVGeq (width args w, signed s)
    | T_bv.BVLt (w, s) -> T_bv.BVLt (width args w, signed s)
    | T_bv.BVGt (w, s) -> T_bv.BVGt (width args w, signed s)
    | sym -> sym
  in
  let formula phi =
    Formula.map_atom (Formula.map_term ~f:term phi) ~f:(function
      | Atom.App (Predicate.Psym sym, args, info) ->
          Formula.mk_atom (Atom.mk_psym_app (psym args sym) args ~info)
      | atm -> Formula.mk_atom atm)
  in
  let rec command = function
    | Skip -> Skip
    | Assume phi -> Assume (formula phi)
    | Subst ((x, s), t) -> Subst ((x, sort s), term t)
    | Seq (c1, c2) -> Seq (command c1, command c2)
    | Choice (c1, c2) -> Choice (command c1, command c2)
  in
  List.map trans ~f:(fun (f, c, t) -> (f, command c, t))

(* [typeinf ~integers lts]: the system with every variable and every
   operation given its sort.  Under [Mathematical] every integer-like sort
   left open is [Int], and a bit-vector [TYPE] binding is refused; under
   [Bit_vector d] it is a bit-vector of [d.default_width] bits and every
   width-less bit-vector sort and symbol gets that width and [d.default_signed] ([resolve_bv_widths]).  [integers] must be the
   reading the system was parsed under. *)
let typeinf ~(integers : IntegerReading.t) (s, types, e, c, trans, b) =
  let bv_mode = IntegerReading.is_bit_vector integers in
  let { IntegerReading.default_width; default_signed } =
    match integers with
    | IntegerReading.Bit_vector d -> d
    | IntegerReading.Mathematical -> IntegerReading.default_bit_vector
  in
  let types =
    if bv_mode then types
    else
      List.map types ~f:(function
        | _, T_bv.SBV _ -> failwith "not supported"
        | bind -> bind (*ToDo*))
  in
  let senv =
    Map.of_set_exn
    @@ Set.Poly.map
         (tvs_of (s, types, e, c, trans, b))
         ~f:(fun x ->
           match List.Assoc.find ~equal:Stdlib.( = ) types x with
           | None -> (x, Sort.mk_fresh_svar ())
           | Some s -> (x, s))
  in
  let _, constrs =
    List.fold trans ~init:(senv, Set.Poly.empty) ~f:(fun (senv, cs) tr ->
        let senv, cs' = cgen_transition senv tr in
        (senv, Set.union cs cs'))
  in
  let nums, map =
    (* The constraints are generated from the file alone, so when they have no
       solution the file is ill-sorted -- an array stored once with arrays as
       its elements and once with integers, as C-to-T2 converters write some
       two-dimensional C arrays -- and that is a refusal of the input, not a
       crash.  [Typeinf] reports it as a [Failure] (a unification clash, an
       occurs check, or a numeric sort variable bound to an array); no other
       exception is caught, so a timeout passes through. *)
    try
      Typeinf.solve constrs ~print:(fun s ->
          if print_log then print_endline (force s) else ())
    with Failure msg ->
      raise
        (Malformed
           ("the variables of this transition system cannot be given \
             consistent sorts: " ^ msg))
  in
  let default_size =
    Some default_width
  in
  let map =
    Typeinf.elim_nums ~to_sus:false
      ~default:(Some (if bv_mode then T_bv.SBV default_size else T_int.SInt))
      nums map
  in
  (*let map =
    Map.Poly.map map ~f:(function
      | T_bv.SBV None -> T_bv.SBV default_size
      | s (*ToDo*) -> s)
  in*)
  let svs = Set.diff (Typeinf.svs_of_constrs constrs) (Map.Poly.key_set map) in
  if false then
    print_endline
    @@ sprintf "unsolved vars: %s"
         (String.concat_map_set ~sep:", " ~f:Ident.name_of_svar svs);
  let map' =
    Map.of_set_exn
    @@ Set.Poly.map svs ~f:(fun svar ->
        (*print_endline @@ sprintf "adding svar %s" (Ident.name_of_svar svar);*)
        (svar, if bv_mode then T_bv.SBV default_size else T_int.SInt))
  in
  let map =
    Map.force_merge (Map.Poly.map map ~f:(Term.subst_sorts_sort map')) map'
  in
  let types =
    (*List.map ~f:(fun (x, s) -> (x, Term.subst_sorts_sort map s))*) types
  in
  let senv = Map.Poly.map senv ~f:(Term.subst_sorts_sort map) in
  if false then
    print_endline
    @@ sprintf "senv: %s"
         (String.concat_map_list ~sep:", "
            ~f:(fun (x, s) ->
              sprintf "%s: %s" (Ident.name_of_tvar x) (Term.str_of_sort s))
            (Map.to_alist senv));
  let trans = List.map trans ~f:(subst_sorts_trans senv map) in
  let trans =
    if bv_mode then
      resolve_bv_widths ~width:default_width ~signed:default_signed trans
    else trans
  in
  (s, types, e, c, trans, b)

let rec is_effect_free = function
  | Skip | Assume _ -> true
  | Subst ((_, _), t) ->
      Set.for_all (Term.tvs_of t) ~f:(fun x ->
          not @@ String.is_prefix (Ident.name_of_tvar x) ~prefix:nondet_prefix)
  | Seq (c1, c2) | Choice (c1, c2) -> is_effect_free c1 && is_effect_free c2

(* A weakest-precondition conversion clears and reuses this memo while it
   eliminates the nondeterministic variables of one domain.  A child starts
   with an empty memo: formulas and Z3 eliminations from a sibling operation
   are neither shared state nor useful history for it. *)
let qelim_records_key =
  Stdlib.Domain.DLS.new_key (fun () -> Hashtbl.PolyDeep.create ())

let qelim_records () = Stdlib.Domain.DLS.get qelim_records_key
let clean () = Hashtbl.Poly.clear (qelim_records ())

let qelim phi =
  let records = qelim_records () in
  match Hashtbl.Poly.find records phi with
  | Some rcd -> rcd
  | None ->
      let ret =
        Z3Smt.Z3interface.qelim ~id:None ~fenv:(LogicOld.get_fenv ()) phi
      in
      Hashtbl.Poly.set records ~key:phi ~data:ret;
      ret

(* the value range of a sized nondet variable [#nondetN_<bits>_<s|u>], if any *)
let range_of_nondet (x, s) =
  match (String.split ~on:'_' (Ident.name_of_tvar x), s) with
  | [ _; bits; signed ], T_int.SInt ->
      let bits = int_of_string bits in
      let is_signed = String.(signed = "s") in
      Some
        (Formula.and_of
        @@ Formula.mk_range (Term.mk_var x s) (min_num bits is_signed)
             (max_num bits is_signed))
  | [ _; bits; signed ], T_bv.SBV (Some width) ->
      (* BV mode: the variable is a [width]-bit vector.  A narrower nondet
         is extended to it (sign-extended if signed, zero-extended if not),
         so its values are exactly the C type's range, stated with signed
         bit-vector comparisons (the unsigned range [0, 2^bits - 1] lies
         below 2^(width-1), so the signed reading of it is the same set).  A
         nondet at least as wide as the variable, of either signedness, can
         leave every bit pattern of the variable, so it needs no constraint:
         the unsigned values [2^(width-1), 2^width) are the patterns with the
         sign bit set, which a signed comparison reads as negative and an
         unsigned one ([ult], ...) as large.  Requiring [x >=s 0] of an
         unsigned one dropped those states, and a path that only they reach
         was taken for unreachable. *)
      let bits = int_of_string bits in
      let is_signed = String.(signed = "s") in
      let size = Some width in
      let const n = T_bv.mk_bvnum ~size n in
      let v = Term.mk_var x s in
      let geq lo =
        Formula.mk_atom (T_bv.mk_bvgeq ~size ~signed:(Some true) v (const lo))
      in
      let leq hi =
        Formula.mk_atom (T_bv.mk_bvleq ~size ~signed:(Some true) v (const hi))
      in
      if bits < width then
        Some
          (Formula.mk_and
             (geq (min_num bits is_signed))
             (leq (max_num bits is_signed)))
      else None
  | _ (*ToDo*) -> None

let bind_nondet nondet_senv phi =
  let nondet_senv =
    let tvs = Formula.tvs_of phi in
    List.filter nondet_senv ~f:(fst >> Set.mem tvs)
  in
  let range = List.filter_map nondet_senv ~f:range_of_nondet in
  Formula.mk_forall_if_bounded nondet_senv
  @@
  if List.is_empty range then phi
  else Formula.mk_imply (Formula.and_of range) phi

(* Whether [wp] collects only the nondet variables of a weakest precondition
   (on) or all of its variables and then keeps the nondet ones (off).  The two
   give the same set; off, the whole environment is rebuilt by set unions at
   every step of a sequence, which is most of the conversion's time on a long
   transition system (47 s of a 50 s conversion on one 2.5 MB T2 input).  Off only for
   checking that equality ([COAR_WP_COLLECT_ALL] set). *)
let wp_collect_nondets_only =
  Atomic.make (Option.is_none (Sys.getenv "COAR_WP_COLLECT_ALL"))

let wp_skip_composite =
  Atomic.make (Option.is_none (Sys.getenv "COAR_WP_CHECK_COMPOSITE"))

(* Whether [wp] applies a run of consecutive substitutions of a sequence as one
   composed simultaneous substitution (on) or one substitution per command, each
   walking the whole precondition (off: [COAR_WP_SEQUENTIAL_SUBST] set, for
   checking that the two give the same precondition). *)
let wp_compose_substs =
  Atomic.make (Option.is_none (Sys.getenv "COAR_WP_SEQUENTIAL_SUBST"))

(* Whether [wp] of a choice keeps the continuation's precondition shared
   between the branches (on) or copies it into each branch (off).  It comes from
   the backend's configuration ([set_wp_share_choice], called before the
   conversion: MuVal's, MuStrat's and MuCyc's [wp_share_choice], all on by
   default, MuStrat's above a larger size); a backend that sets nothing
   (Mu2CHC, whose answers on shared conversions have not been measured) gets
   the copying form.  [COAR_WP_SHARE_CHOICE] overrides it, as
   a debugging override only: [0] forces it off, any other value on.  The size
   threshold below is [wp_share_choice_min_size].

   Off, [wp (c1 [] c2) phi] is [wp c1 phi /\ wp c2 phi] with the implications
   merged by right-hand side, so [phi] is copied once per branch, and once more
   with different substitutions where the branches assign differently
   ([if b then t := 1 else t := 0]): a sequence of n choices gives a
   precondition of size 2^n |phi| (T2 inputs with 88 choices in one transition
   never finished their conversion).

   On, when [phi] has more than the threshold's formula nodes, no free nondet
   variable and no nullary predicate application named after a Boolean
   variable the choice substitutes, the branches are computed against a placeholder atom K(y) for
   [phi] (y the free variables of [phi]), which only collects the arguments
   each path passes, and [phi] is put back once:
     /\_i forall w_i. (L_i => K(t_i))
       <=> forall w v. (\/_i (L_i /\ v = t_i|D)) => phi[y := t[D := v]]
   where i ranges over the implications with a K-atom right-hand side, w_i are
   the universally bound variables lifted from above it (renamed fresh), D the
   argument positions on which the t_i disagree and v fresh variables, one per
   position in D.  Each step is a logical equivalence: [wp] commutes with
   substituting a formula for a predicate variable that occurs only positively
   in the postcondition (it substitutes terms for variables, adds hypotheses and
   binds fresh nondet variables, none of which looks inside the predicate), a
   universal quantifier over a fresh variable moves out of an implication's
   conclusion and over a conjunction, and the one-point rule gives the
   equality form.  The conjuncts the L_i share are factored out of the
   disjunction (distributivity).  So the precondition is equivalent to the
   copying one, with [phi] once per choice, and every other case of [wp] maps
   equivalent postconditions to equivalent preconditions; the converted problem
   differs in form only, never in meaning.  At or below the threshold, the old
   merge runs unchanged. *)
let wp_share_choice = Atomic.make false

let wp_share_choice_override =
  Option.map (Sys.getenv "COAR_WP_SHARE_CHOICE") ~f:(fun v ->
      not (String.equal (String.strip v) "0"))

type wp_choice_policy = { share : bool; min_size : int }

let wp_choice_policy_key =
  Stdlib.Domain.DLS.new_key ~split_from_parent:Fn.id (fun () -> None)

let default_wp_choice_policy () =
  { share = Atomic.get wp_share_choice; min_size = 256 }

let configured_wp_choice_policy () =
  Option.value (Stdlib.Domain.DLS.get wp_choice_policy_key)
    ~default:(default_wp_choice_policy ())

let set_wp_share_choice_policy share min_size =
  let share = Option.value wp_share_choice_override ~default:share in
  let min_size =
    match Option.bind (Sys.getenv "COAR_WP_SHARE_CHOICE") ~f:Int.of_string_opt with
    | Some n when n > 1 -> n
    | _ -> min_size
  in
  Stdlib.Domain.DLS.set wp_choice_policy_key (Some { share; min_size })

let set_wp_share_choice on =
  let policy = configured_wp_choice_policy () in
  set_wp_share_choice_policy on policy.min_size

let () = set_wp_share_choice false

(* The threshold of [wp_share_choice]: a choice is shared only when its
   postcondition has more than this many formula nodes.  Read only when the
   switch is on.  It comes from the backend's configuration
   ([set_wp_share_choice_min_size], called before the conversion; 256 for a
   backend that sets nothing); a numeric value greater than 1 of
   [COAR_WP_SHARE_CHOICE] overrides it, as a debugging override only.
   Why 256: the inputs whose conversion is exponential without sharing share
   choices whose postconditions are far larger, and still convert in seconds
   at 256; at 64, one small input (a postcondition of 128 to 256 nodes) got a
   shared form whose recursive calls take fresh universally bound arguments
   tied to the state by a disjunction of equalities, which the fixpoint solver
   answered in half of the runs where the copied form answered in nine of ten. *)
let wp_share_choice_min_size = Atomic.make 256

let wp_share_choice_min_size_override =
  match Option.bind (Sys.getenv "COAR_WP_SHARE_CHOICE") ~f:Int.of_string_opt with
  | Some n when n > 1 -> Some n
  | _ -> None

let set_wp_share_choice_min_size n =
  let policy = configured_wp_choice_policy () in
  set_wp_share_choice_policy policy.share n

let () = set_wp_share_choice_min_size 256

(* Whether [phi] has more than [n] formula nodes (atoms and connectives),
   counted only up to [n + 1]. *)
let formula_size_exceeds n phi =
  let count = ref 0 in
  let exception Exceeded in
  let rec go phi =
    incr count;
    if !count > n then raise Exceeded;
    match phi with
    | Formula.UnaryOp (_, phi, _) | Formula.Bind (_, _, phi, _) -> go phi
    | Formula.BinaryOp (_, phi1, phi2, _) -> go phi1; go phi2
    | Formula.LetFormula (_, _, _, phi, _) -> go phi
    | Formula.LetRec (_, phi, _) -> go phi
    | Formula.Atom _ -> ()
  in
  try go phi; false with Exceeded -> true

(* The left-hand side merged for one right-hand side from the left-hand sides
   [lhss_list] (each a conjunction given as a set) of the implications with that
   right-hand side: their disjunction, with the conjuncts all of them share
   factored out (see [wp_share_choice]).  With nothing shared it is the plain
   merge's disjunction of [Evaluator.simplify_and]s. *)
let merge_choice_lhss lhss_list =
  let plain () =
    List.map lhss_list ~f:Evaluator.simplify_and
    |> Set.Poly.of_list |> Set.to_list |> Formula.or_of
  in
  match lhss_list with
  | [] | [ _ ] -> plain ()
  | _ -> (
      let flat =
        List.map lhss_list ~f:(fun lhss ->
            Set.Poly.union_list
            @@ List.map (Set.to_list lhss) ~f:Formula.conjuncts_of)
      in
      match flat with
      | [] -> assert false
      | f :: fs ->
          let common = List.fold fs ~init:f ~f:Set.inter in
          if Set.is_empty common then plain ()
          else
            let rests =
              List.map flat ~f:(fun cs ->
                  Evaluator.simplify_and (Set.diff cs common))
            in
            if List.exists rests ~f:Formula.is_true then
              Evaluator.simplify_and common
            else
              let rests = List.filter rests ~f:(Fn.non Formula.is_false) in
              if List.is_empty rests then Formula.mk_false ()
              else
                Evaluator.simplify_and
                  (Set.add common
                     (Formula.or_of
                        (Set.to_list (Set.Poly.of_list rests)))))

(* Raised by the composed substitution when it reaches a binder (see
   [compose_rfvs]); the run is then replayed one command at a time. *)
exception Compose_abort

(* The range-free-variable argument of [Formula.subst_rfvs] and
   [Term.subst_rfvs] is forced exactly when a binder is reached while some
   substitution key is still unbound under it, which is the only place a
   substitution may rename a binder.  Forcing this one aborts instead, so a
   substitution that returns has renamed nothing and is plain first-order
   replacement. *)
let compose_rfvs () = lazy (raise Compose_abort)

(* A term made of variables and function symbols other than a function
   variable, a formula or an array lambda: substituting into it touches only
   its [Term.tvs_of] variables and reaches no binder, so a substitution whose
   key is not among them returns the same term. *)
let rec plain_term = function
  | Term.Var _ -> true
  | Term.FunApp ((FVar _ | T_bool.Formula _ | T_array.ALambda _), _, _) -> false
  | Term.FunApp (_, ts, _) -> List.for_all ts ~f:plain_term
  | Term.LetTerm _ -> false

(* A composed substitution [theta] with an index of which entries a later
   substitution must rewrite: [users] maps a variable to the keys whose (plain)
   value mentions it, and [opaque] holds the keys whose value is not plain and
   is rewritten at every step.  Invariant: for every key [k] of [theta], either
   [k] is in [opaque], or [theta(k)] is plain and [k] is in [users(v)] exactly
   for the [v] in [Term.tvs_of (theta(k))]. *)
type composed = {
  theta : (Ident.tvar, Term.t) Map.Poly.t;
  users : (Ident.tvar, Ident.tvar Set.Poly.t) Map.Poly.t;
  opaque : Ident.tvar Set.Poly.t;
}

let composed_empty =
  { theta = Map.Poly.empty; users = Map.Poly.empty; opaque = Set.Poly.empty }

let composed_remove k cm =
  match Map.Poly.find cm.theta k with
  | None -> cm
  | Some u ->
      if Set.mem cm.opaque k then
        { cm with theta = Map.Poly.remove cm.theta k; opaque = Set.remove cm.opaque k }
      else
        {
          cm with
          theta = Map.Poly.remove cm.theta k;
          users =
            Set.fold (Term.tvs_of u) ~init:cm.users ~f:(fun users v ->
                Map.Poly.change users v ~f:(function
                  | None -> None
                  | Some ks ->
                      let ks = Set.remove ks k in
                      if Set.is_empty ks then None else Some ks));
        }

let composed_set k u cm =
  let cm = composed_remove k cm in
  let theta = Map.Poly.set cm.theta ~key:k ~data:u in
  if plain_term u then
    {
      cm with
      theta;
      users =
        Set.fold (Term.tvs_of u) ~init:cm.users ~f:(fun users v ->
            Map.Poly.update users v ~f:(function
              | None -> Set.Poly.singleton k
              | Some ks -> Set.add ks k));
    }
  else { cm with theta; opaque = Set.add cm.opaque k }

(* theta followed by [x := t]: theta'(y) = theta(y)[x := t] for y in
   dom theta, theta'(x) = t when x is not in dom theta.  Only the entries
   whose value mentions [x] (or is not plain) are rewritten; the others are
   the same terms.  Raises [Compose_abort] where a substitution reaches a
   binder. *)
let composed_then cm x t =
  let sigma = Map.Poly.singleton x t in
  let affected =
    Set.union cm.opaque
      (Option.value ~default:Set.Poly.empty (Map.Poly.find cm.users x))
  in
  let cm =
    Set.fold affected ~init:cm ~f:(fun cm k ->
        composed_set k
          (Term.subst_rfvs (compose_rfvs ()) sigma (Map.Poly.find_exn cm.theta k))
          cm)
  in
  if Map.Poly.mem cm.theta x then cm else composed_set x t cm

(* The names of the Boolean variables [c] substitutes. *)
let bool_substituted c =
  let rec go acc = function
    | Skip | Assume _ -> acc
    | Subst ((Ident.Tvar x, s), _) ->
        if Term.is_bool_sort s then Set.add acc x else acc
    | Seq (c1, c2) | Choice (c1, c2) -> go (go acc c1) c2
  in
  go Set.Poly.empty c

let rec seq_list c acc =
  match c with Seq (c1, c2) -> seq_list c1 (seq_list c2 acc) | c -> c :: acc

let rec wp ?(post_clean = false) c phi =
  if print_log then
    print_endline
    @@ sprintf "command:\n%spost: %s\n" (str_of_command c) (Formula.str_of phi);
  let phi =
    match c with
    | Skip -> phi
    | Assume phi' -> Formula.mk_imply phi' phi
    | Subst ((x, _s), t) ->
        (if false then Evaluator.simplify_keep_imply else Fn.id)
        @@ Formula.apply_pred (x, phi) t
    | Seq _ when Atomic.get wp_compose_substs && Atomic.get wp_skip_composite
      ->
        wp_seq ~post_clean (seq_list c []) phi
    | Seq (c1, c2) -> wp ~post_clean:true c1 (wp ~post_clean c2 phi)
    | Choice (c1, c2)
      when (configured_wp_choice_policy ()).share
           && formula_size_exceeds (configured_wp_choice_policy ()).min_size phi
           && Set.is_empty
                (Formula.term_sort_env_of
                   ~keep:
                     (Ident.name_of_tvar
                     >> String.is_prefix ~prefix:nondet_prefix)
                   phi)
           &&
           let bools = bool_substituted c in
           Set.is_empty bools
           || Set.for_all (Formula.pred_sort_env_of phi)
                ~f:(fun (Ident.Pvar name, sorts) ->
                  not (List.is_empty sorts && Set.mem bools name)) ->
        wp_choice_shared ~post_clean c1 c2 phi
    | Choice (c1, c2) ->
        Set.union
          (Formula.implies_of (wp ~post_clean c1 phi))
          (Formula.implies_of (wp ~post_clean c2 phi))
        |> Set.fold ~init:Map.Poly.empty ~f:(fun map (lhss, rhs) ->
            let lhs = Evaluator.simplify_and lhss in
            Map.Poly.update map rhs ~f:(function
              | None -> Set.Poly.singleton lhs
              | Some lhss -> Set.add lhss lhs))
        |> Map.Poly.map ~f:(Set.to_list >> Formula.or_of)
        |> Map.Poly.to_alist
        |> List.filter_map ~f:(fun (rhs, lhs) ->
            if Formula.is_false lhs || Formula.is_true rhs then None
            else if Formula.is_true lhs then Some rhs
            else Some (Formula.mk_imply lhs rhs))
        |> Formula.and_of
  in
  if print_log then
    print_endline @@ sprintf "wp: %s" (LogicOld.Formula.str_of phi);
  let is_nondet = Ident.name_of_tvar >> String.is_prefix ~prefix:nondet_prefix in
  let nondet_senv_of phi =
    if Atomic.get wp_collect_nondets_only then
      (* the same set: the restriction is applied while collecting *)
      Formula.term_sort_env_of ~keep:is_nondet phi
    else Set.filter (Formula.term_sort_env_of phi) ~f:(fst >> is_nondet)
  in
  (* Invariant: [wp c phi] never has a free nondet variable, whatever [phi].
     Where the precondition built below has one, every free one is bound
     ([bind_nondet]: the elimination keeps subformulas of the precondition
     and quantifier eliminations of them, which introduce no variable);
     where it has none, it is returned as it is.  Hence the search below can
     only find nothing, and is skipped, in two cases: at a sequence or a
     choice, whose precondition only combines results of [wp] on its parts
     (a choice through [implies_of] and [simplify_and], which introduce no
     variable); and at a leaf whose postcondition is itself a result of [wp]
     ([post_clean]: the first command of a sequence) when the leaf's own
     assumed formula or substituted term has no nondet variable (a
     substitution renames binders to fresh names, never to nondet ones).
     The search walks the whole precondition, at every step of a sequence,
     and was most of the conversion's time on long sequences.
     [COAR_WP_CHECK_COMPOSITE] searches at every step; with
     COAR_EXACT_CROSSCHECK a skipped search is made anyway and a found
     variable reported. *)
  let known_clean =
    Atomic.get wp_skip_composite
    &&
    match c with
    | Seq _ | Choice _ -> true
    | Skip -> post_clean
    | Assume phi' ->
        post_clean && Set.is_empty (Formula.term_sort_env_of ~keep:is_nondet phi')
    | Subst (_, t) ->
        post_clean && Set.is_empty (Term.term_sort_env_of ~keep:is_nondet t)
  in
  let nondet_senv =
    if known_clean then (
      if PropLogic.Formula.crosscheck then (
        PropLogic.Formula.crosscheck_tick ();
        if not (Set.is_empty (nondet_senv_of phi)) then
          prerr_endline "exact-crosscheck: LTS wp skipped search FINDS nondets");
      Set.Poly.empty)
    else nondet_senv_of phi
  in
  if Set.is_empty nondet_senv then phi
  else
    let res =
      let nondet_senv_int =
        (* integer and bit-vector nondets: both carry a width range *)
        Set.filter nondet_senv ~f:(fun (_, s) ->
            LogicOld.Term.is_int_sort s || LogicOld.Term.is_bv_sort s)
      in
      if Set.is_empty nondet_senv_int then phi
      else (
        clean ();
        Formula.and_of @@ Set.to_list
        @@ Set.Poly.filter_map ~f:(fun (lhss, rhs) ->
            if Formula.is_true rhs then None
            else if Set.is_empty lhss then Some rhs
            else
              let lhs =
                (if true then Set.to_list >> Formula.and_of
                 else Evaluator.simplify_and)
                  lhss
              in
              if Formula.is_false lhs then None
              else
                let nondet_senv_int_lhs =
                  let tvs = Formula.tvs_of rhs in
                  Set.filter nondet_senv_int ~f:(fst >> Set.mem tvs >> not)
                in
                let lhs =
                  (* the eliminated nondet variables keep their value range:
                     [bind_nondet] only sees the variables that survive, so
                     without this a sized nondet was unbounded exactly when
                     it was eliminated here *)
                  let ranges =
                    List.filter_map
                      (Set.to_list nondet_senv_int_lhs)
                      ~f:range_of_nondet
                  in
                  qelim
                  @@ Formula.mk_exists_if_bounded
                       (Set.to_list nondet_senv_int_lhs)
                       (Formula.and_of (lhs :: ranges))
                in
                if Formula.is_false lhs then None
                else if Formula.is_true lhs then Some rhs
                else Some (Formula.mk_imply lhs rhs))
        @@ Formula.implies_of phi)
    in
    if print_log then
      print_endline @@ sprintf "simplified wp: %s" (LogicOld.Formula.str_of res);
    bind_nondet (Set.to_list nondet_senv) res

(* [wp_choice_shared ~post_clean c1 c2 phi] is a formula equivalent to
   [wp ~post_clean (Choice (c1, c2)) phi] with [phi] occurring once (see
   [wp_share_choice] for the construction and the equivalence argument).
   Assumes [phi] has no free nondet variable, so the placeholder atom has none
   either and the branches bind exactly the nondet variables they bind
   against [phi]; and no nullary predicate application named after a Boolean
   variable the choice substitutes, since such a substitution also replaces a
   nullary application of the same name, which the placeholder's arguments
   (the free term variables) would not carry (a location with no live
   variable is a nullary application too, and is kept). *)
and wp_choice_shared ~post_clean c1 c2 phi =
  let senv = Set.to_list (Formula.term_sort_env_of phi) in
  let pvar = Ident.mk_fresh_pvar ~prefix:(Some "#wpk") () in
  let k = Formula.mk_atom (Atom.pvar_app_of_senv pvar senv) in
  let k_args = function
    | Formula.Atom (Atom.App (Predicate.Var (p, _), args, _), _)
      when Stdlib.( = ) p pvar ->
        Some args
    | _ -> None
  in
  (* Implications [lhss => rhs] of the branches, with every universal
     quantifier above a K-atom lifted (its variables renamed fresh, so that it
     captures nothing in the hypotheses it moves over or in the other
     branch). *)
  let rec collect (bound, items, others) (lhss, rhs) =
    match k_args rhs with
    | Some args -> (bound, (lhss, args) :: items, others)
    | None -> (
        match rhs with
        | Formula.Bind (Formula.Forall, params, body, _) ->
            let ren =
              List.map params ~f:(fun (x, s) -> (x, Ident.mk_fresh_tvar (), s))
            in
            let body =
              Formula.subst
                (Map.Poly.of_alist_exn
                   (List.map ren ~f:(fun (x, y, s) -> (x, Term.mk_var y s))))
                body
            in
            let bound = List.map ren ~f:(fun (_, y, s) -> (y, s)) @ bound in
            Set.fold (Formula.implies_of body) ~init:(bound, items, others)
              ~f:(fun acc (l, r) -> collect acc (Set.union lhss l, r))
        | _ -> (bound, items, (lhss, rhs) :: others))
  in
  let bound, items, others =
    Set.fold
      (Set.union
         (Formula.implies_of (wp ~post_clean c1 k))
         (Formula.implies_of (wp ~post_clean c2 k)))
      ~init:([], [], []) ~f:collect
  in
  let instantiate =
    Formula.subst_preds (Map.Poly.singleton pvar (senv, phi))
  in
  let others =
    List.filter_map others ~f:(fun (lhss, rhs) ->
        if Formula.is_true rhs then None
        else
          let rhs = instantiate rhs in
          if Set.is_empty lhss then Some rhs
          else Some (Formula.mk_imply (Formula.and_of (Set.to_list lhss)) rhs))
  in
  let term_equal t1 t2 =
    try Stdlib.( = ) t1 t2 with Invalid_argument _ -> false
  in
  let merged, fresh =
    match items with
    | [] -> ([], [])
    | (_, args0) :: _ ->
        (* per argument position: [None] where every item passes the same
           term, [Some v] (a fresh variable) where they disagree *)
        let positions =
          List.mapi senv ~f:(fun j (_, s) ->
              let t0 = List.nth_exn args0 j in
              if
                List.for_all items ~f:(fun (_, args) ->
                    term_equal (List.nth_exn args j) t0)
              then (t0, None)
              else (t0, Some (Ident.mk_fresh_tvar (), s)))
        in
        let fresh = List.filter_map positions ~f:snd in
        let lhss_list =
          List.map items ~f:(fun (lhss, args) ->
              List.fold2_exn positions args ~init:lhss
                ~f:(fun lhss (_, v) t ->
                  match v with
                  | None -> lhss
                  | Some (v, s) -> Set.add lhss (Formula.eq (Term.mk_var v s) t)))
        in
        let lhs = merge_choice_lhss lhss_list in
        let rhs =
          Formula.subst
            (Map.Poly.of_alist_exn
               (List.map2_exn senv positions ~f:(fun (y, _) (t0, v) ->
                    ( y,
                      match v with
                      | None -> t0
                      | Some (v, s) -> Term.mk_var v s ))))
            phi
        in
        if Formula.is_false lhs then ([], fresh)
        else if Formula.is_true lhs then ([ rhs ], fresh)
        else ([ Formula.mk_imply lhs rhs ], fresh)
  in
  Formula.mk_forall_if_bounded (bound @ fresh)
    (Formula.and_of (others @ merged))

(* [wp_seq ~post_clean cs phi] is [wp ~post_clean (Seq (c1, Seq (c2, ...))) phi]
   for [cs = [c1; c2; ...]], the same formula, computed with fewer walks of the
   precondition.  [wp] of a sequence applies its commands from the last to the
   first, and a substitution walks the whole precondition built so far, so a
   sequence of n substitutions in front of a large postcondition cost n walks of
   it (a T2 input whose blocks rename two dozen variables twice per transition
   spent its whole conversion there).  Here a run of commands that [wp] would
   not search for nondet variables -- a substitution [x := t] with [t] free of
   nondet variables and [x] not Boolean, an assumption free of nondet variables,
   [Skip], each with a postcondition that is itself a result of [wp] -- is kept
   as a pair (psi, theta) standing for psi theta:
   - [x := t]: (psi theta)[x := t] = psi theta' with theta'(y) = theta(y)[x := t]
     for y in dom theta, and theta'(x) = t when x is not in dom theta;
   - [assume g] where g theta = g (checked on the terms):
     g => psi theta = (g => psi) theta.
   theta is applied once, when a command outside the run (or the start of the
   sequence) needs the formula.  Both identities are identities of terms, not
   only of meanings, provided no substitution renames a binder: every
   substitution here runs with [compose_rfvs], which aborts at the first binder
   that could be renamed, and the run is then replayed through [wp] one command
   at a time, as before.  Every binder at which one of the one-at-a-time
   substitutions would have looked for a clash is also reached by the
   composition with a key still unbound (every key of those substitutions is a
   key of theta, and every term they insert is substituted into while theta is
   built), so a composition that does not abort stands for a sequence that
   renamed nothing.  A Boolean [x] is excluded because a
   nullary predicate application is replaced by [Formula.of_bool_term] of the
   value, which need not commute with the later substitutions. *)
and wp_seq ~post_clean cs phi =
  let is_nondet = Ident.name_of_tvar >> String.is_prefix ~prefix:nondet_prefix in
  (* the same tests as [wp]'s, so that a command is absorbed exactly when [wp]
     would skip the nondet search after it *)
  let clean_formula g =
    Set.is_empty (Formula.term_sort_env_of ~keep:is_nondet g)
  in
  let clean_term t = Set.is_empty (Term.term_sort_env_of ~keep:is_nondet t) in
  (* the run being composed: [base] is the formula at its start, [cmds] its
     commands from the last applied to the first, and [psi] and [theta] the
     composed form of [cmds] applied to [base] *)
  let replay base cmds =
    List.fold_right cmds ~init:base ~f:(fun c phi -> wp ~post_clean:true c phi)
  in
  let materialize (base, cmds, psi, cm) =
    let theta = cm.theta in
    if Map.Poly.is_empty theta then psi
    else
      let composed =
        try Some (Formula.subst_rfvs (compose_rfvs ()) theta psi)
        with Compose_abort -> None
      in
      match composed with
      | None when (configured_wp_choice_policy ()).share ->
          (* The composed substitution reached a binder.  Replaying the run
             gives the same formula as the term-identical path; with the
             shared choices on, only equivalence is required, and one
             capture-avoiding simultaneous substitution of the composed theta
             is, up to the names of renamed binders, the run of substitutions
             it composes: psi theta1 ... thetan =alpha psi (theta1; ...;
             thetan).  The shared choices put fresh universal binders into
             the precondition, so without this every later run of
             substitutions over it was replayed one command at a time, each
             walking the whole precondition. *)
          Formula.subst theta psi
      | None -> replay base cmds
      | Some res ->
          (if PropLogic.Formula.crosscheck then (
             PropLogic.Formula.crosscheck_tick ();
             let seq = replay base cmds in
             if
               not
                 (try Stdlib.(seq = res)
                  with Invalid_argument _ -> false)
             then prerr_endline "exact-crosscheck: LTS wp_seq composed DIFFERS"));
          res
  in
  let start phi = (phi, [], phi, composed_empty) in
  let step ((base, cmds, psi, cm) as run) ~post_clean c =
    match c with
    | (Skip | Assume _ | Subst _) when not post_clean ->
        start (wp ~post_clean c (materialize run))
    | Skip -> (base, c :: cmds, psi, cm)
    | Assume g when clean_formula g ->
        let unchanged =
          (* g theta = g, checked on the terms themselves *)
          Map.Poly.is_empty cm.theta
          ||
          try Stdlib.(Formula.subst_rfvs (compose_rfvs ()) cm.theta g = g)
          with Compose_abort | Invalid_argument _ -> false
        in
        if unchanged then (base, c :: cmds, Formula.mk_imply g psi, cm)
        else
          let phi = materialize run in
          (phi, [ c ], Formula.mk_imply g phi, composed_empty)
    | Subst ((x, s), t)
      when (not (Term.is_bool_sort s))
           && (not (Term.is_bool_sort (Term.sort_of t)))
           && clean_term t -> (
        match
          try Some (composed_then cm x t) with Compose_abort -> None
        with
        | Some cm' -> (base, c :: cmds, psi, cm')
        | None ->
            let phi = materialize run in
            (phi, [ c ], phi, composed_set x t composed_empty))
    | _ -> start (wp ~post_clean c (materialize run))
  in
  List.foldi (List.rev cs) ~init:(start phi) ~f:(fun i run c ->
      (* the last command keeps the caller's flag, as in [wp] of a [Seq] *)
      step run ~post_clean:(if i = 0 then post_clean else true) c)
  |> materialize

let used_vars c =
  let rec aux env = function
    | Skip -> env
    | Assume phi ->
        let env' =
          Set.filter
            (Formula.term_sort_env_of phi)
            ~f:
              (fst >> Ident.name_of_tvar
              >> String.is_prefix ~prefix:nondet_prefix
              >> not)
        in
        Set.union env' env
    | Subst ((x, _), t) ->
        let env' =
          Set.filter (Term.term_sort_env_of t)
            ~f:
              (fst >> Ident.name_of_tvar
              >> String.is_prefix ~prefix:nondet_prefix
              >> not)
        in
        Set.union env' (Set.filter env ~f:(fun (y, _) -> Stdlib.(x <> y)))
    | Seq (c1, c2) -> aux (aux env c2) c1
    | Choice (c1, c2) -> Set.union (aux env c1) (aux env c2)
  in
  aux Set.Poly.empty c

let defined_vars c =
  let rec aux env = function
    | Skip -> env
    | Assume _ -> env
    | Subst ((x, _), _) -> Set.add env x
    | Seq (c1, c2) -> aux (aux env c2) c1
    | Choice (c1, c2) -> Set.inter (aux env c1) (aux env c2)
  in
  aux Set.Poly.empty c

module V (*: Sig.COMPARABLE*) = struct
  type t = string

  let compare = String.compare
  let hash = String.hash
  let equal = String.equal
end

module E (*: Sig.ORDERED_TYPE_DFT*) = struct
  type t = command

  let compare = Stdlib.compare
  let default = Skip
end

module G = Imperative.Digraph.ConcreteBidirectionalLabeled (V) (E)
module DFS = Traverse.Dfs (G)

let graph_of (trans : transition list) =
  let g = G.create () in
  List.iter trans ~f:(fun (f, c, t) ->
      let v1 = G.V.create f in
      let v2 = G.V.create t in
      G.add_vertex g v1;
      G.add_vertex g v2;
      G.add_edge_e g (G.E.create v1 c v2));
  g

let of_graph cfa : transition list =
  G.fold_edges_e (fun tr trans -> tr :: trans) cfa []

exception Found_Edges of G.edge list

let contract_edges ~print cfa =
  try
    G.iter_edges
      (fun s d ->
        let edges = G.find_all_edges cfa s d in
        if List.length edges > 1 then raise (Found_Edges edges) else ())
      cfa;
    false
  with
  | Found_Edges [] -> assert false
  | Found_Edges ((s, _, d) :: _ as es) ->
      print @@ lazy (sprintf "eliminating edge (%s, %s)" s d);
      let c = choice @@ List.map es ~f:snd3 in
      G.remove_edge cfa s d;
      G.add_edge_e cfa (s, c, d);
      true

exception Found_Vertex_1_1 of G.edge * G.vertex * G.edge

let contract_vertex_1_1 ~print keep cfa =
  try
    G.iter_vertex
      (fun v ->
        if
          keep v
          (* ignore the start node and the Buechi locations *)
          || Fn.non List.is_empty
             @@ G.find_all_edges cfa v v (* ignore vertex with a self-loop *)
        then ()
        else
          match (G.pred_e cfa v, G.succ_e cfa v) with
          | [ e1 ], [ e2 ] -> raise (Found_Vertex_1_1 (e1, v, e2))
          | _ -> ())
      cfa;
    false
  with Found_Vertex_1_1 ((s, c1, _d), v, (_s, c2, d)) ->
    print @@ lazy (sprintf "eliminating vertex %s" v);
    G.remove_vertex cfa v;
    G.add_edge_e cfa (s, seq [ c1; c2 ], d);
    true

exception Found_Vertex_1_n of G.edge * G.vertex * G.edge list

let contract_vertex_1_n ~print keep cfa =
  try
    G.iter_vertex
      (fun v ->
        if
          keep v
          (* ignore the start node and the Buechi locations *)
          || Fn.non List.is_empty
             @@ G.find_all_edges cfa v v (* ignore vertex with a self-loop *)
        then ()
        else
          match (G.pred_e cfa v, G.succ_e cfa v) with
          | [ ((_, c, _) as e) ], es when is_effect_free c ->
              raise (Found_Vertex_1_n (e, v, es))
          | _ -> ())
      cfa;
    false
  with Found_Vertex_1_n ((s, c1, _d), v, es) ->
    print @@ lazy (sprintf "eliminating vertex %s" v);
    G.remove_vertex cfa v;
    List.iter es ~f:(fun (_s, c2, d) -> G.add_edge_e cfa (s, seq [ c1; c2 ], d));
    true

exception Found_Vertex_n_1 of G.edge list * G.vertex * G.edge

let contract_vertex_n_1 ~print keep cfa =
  try
    G.iter_vertex
      (fun v ->
        if
          keep v
          (* ignore the start node and the Buechi locations *)
          || Fn.non List.is_empty
             @@ G.find_all_edges cfa v v (*ignore vertex with a self-loop*)
        then ()
        else
          match (G.pred_e cfa v, G.succ_e cfa v) with
          | es, [ ((_, c, _) as e) ] when is_effect_free c ->
              raise (Found_Vertex_n_1 (es, v, e))
          | _ -> ())
      cfa;
    false
  with Found_Vertex_n_1 (es, v, (_s, c2, d)) ->
    print @@ lazy (sprintf "eliminating vertex %s" v);
    G.remove_vertex cfa v;
    List.iter es ~f:(fun (s, c1, _d) -> G.add_edge_e cfa (s, seq [ c1; c2 ], d));
    true

(* [keep v] holds of the vertices that must survive: the start location, and
   the Buechi locations, whose visits are what a Buechi mode counts (merging a
   path through one into an edge would hide them).  Every other contraction
   preserves the infinite runs and which kept vertices each visits. *)
let rec simplify ~print keep cfa =
  if
    contract_edges ~print cfa
    || contract_vertex_1_1 ~print keep cfa
    || contract_vertex_1_n ~print keep cfa
    || contract_vertex_n_1 ~print keep cfa
  then simplify ~print keep cfa
  else cfa

(* [simplify_worklist ~print keep cfa] performs the same contractions as
   [simplify], in the same order, and leaves [cfa] equal to what [simplify]
   leaves: the same vertices in the same table order and the same labelled
   edges.  [simplify] rescans the whole graph for its next contraction, so it
   costs about (vertices x edges) table look-ups; on a transition system of
   5,746 locations and 9,189 transitions (an embedded controller's scheduler
   unrolled by the translator, with branching on every havocked value) that
   was 126 s, against 0.8 s for one of 965 locations, and the solver was
   never reached within 120 s.  Here the next contraction is read off
   candidate sets that a contraction updates only around the vertices it
   touches.

   Why the order is the same.  [simplify] takes, at each step, the first
   applicable rule among: parallel edges, a vertex with one predecessor and
   one successor, one effect-free predecessor edge, one effect-free successor
   edge; and within a rule the first match in the graph's iteration order.
   That order is the vertex table's, and the table only loses vertices during
   contraction (an edge is added between vertices already present, which
   replaces a table entry in place, and a removal leaves the other entries
   where they are), so it is the order the vertices had on entry, which
   [rank] records.  For parallel edges the iteration visits a source's
   successors in increasing name order, so the first pair is the least
   [(rank source, name target)].  Whether a vertex matches a rule depends
   only on its own incoming and outgoing edges, and a contraction changes
   those only for the vertices at the ends of the edges it removes or adds,
   which are the ones re-examined below.

   Assumes: [keep] is a fixed predicate (it does not depend on the graph)
   and [cfa] is not modified by anyone else meanwhile.  Guarantees: [cfa]
   afterwards has exactly the vertices, in the same table order, and the
   labelled edges that [simplify ~print keep] leaves on a copy of the input
   ([G.copy] copies the table with its order), and the same sequence of
   [print] messages is issued; the result is [cfa] itself.  Preserves: every
   contraction is one of [simplify]'s, so the infinite runs and which [keep]
   vertices each visits are those of the input.  Cost: each contraction
   re-examines only the vertices adjacent to it, so the work is about the
   number of contractions times the degree, plus the size of the commands
   built (which [simplify] builds too).  It is the default; the environment
   variable [COAR_LTS_SIMPLIFY] selects [simplify] ([old]) or runs both and
   compares ([check]). *)
let simplify_worklist ~print keep cfa =
  let rank_of = Hashtbl.create (module String) in
  let vertex_of = Hashtbl.create (module Int) in
  let n = ref 0 in
  G.iter_vertex
    (fun v ->
      Hashtbl.set rank_of ~key:v ~data:!n;
      Hashtbl.set vertex_of ~key:!n ~data:v;
      incr n)
    cfa;
  let rank v = Hashtbl.find_exn rank_of v in
  (* the candidates of each rule, by rank; the parallel-edge pairs by
     (rank of the source, name of the target), and per source the targets
     currently in that set, so that a source's pairs can be withdrawn *)
  let pairs = ref Set.Poly.empty in
  let pairs_of = Hashtbl.create (module Int) in
  let c11 = ref Int.Set.empty in
  let c1n = ref Int.Set.empty in
  let cn1 = ref Int.Set.empty in
  let withdraw r =
    (match Hashtbl.find pairs_of r with
    | Some ds ->
        List.iter ds ~f:(fun d -> pairs := Set.remove !pairs (r, d));
        Hashtbl.remove pairs_of r
    | None -> ());
    c11 := Set.remove !c11 r;
    c1n := Set.remove !c1n r;
    cn1 := Set.remove !cn1 r
  in
  let examine v =
    let r = rank v in
    withdraw r;
    if G.mem_vertex cfa v then (
      let succs = G.succ_e cfa v in
      let multi =
        List.map succs ~f:trd3
        |> List.sort_and_group ~compare:String.compare
        |> List.filter_map ~f:(function
             | d :: _ :: _ -> Some d
             | _ -> None)
      in
      if not (List.is_empty multi) then (
        Hashtbl.set pairs_of ~key:r ~data:multi;
        List.iter multi ~f:(fun d -> pairs := Set.add !pairs (r, d)));
      if keep v || Fn.non List.is_empty @@ G.find_all_edges cfa v v then ()
      else
        let preds = G.pred_e cfa v in
        (match (preds, succs) with
        | [ _ ], [ _ ] -> c11 := Set.add !c11 r
        | _ -> ());
        (match preds with
        | [ (_, c, _) ] when is_effect_free c -> c1n := Set.add !c1n r
        | _ -> ());
        match succs with
        | [ (_, c, _) ] when is_effect_free c -> cn1 := Set.add !cn1 r
        | _ -> ())
  in
  G.iter_vertex examine cfa;
  let neighbours v =
    List.map (G.pred_e cfa v) ~f:fst3 @ List.map (G.succ_e cfa v) ~f:trd3
  in
  let rec loop () =
    match Set.min_elt !pairs with
    | Some (r, d) ->
        let s = Hashtbl.find_exn vertex_of r in
        let es = G.find_all_edges cfa s d in
        print @@ lazy (sprintf "eliminating edge (%s, %s)" s d);
        let c = choice @@ List.map es ~f:snd3 in
        G.remove_edge cfa s d;
        G.add_edge_e cfa (s, c, d);
        examine s;
        examine d;
        loop ()
    | None -> (
        let pick set =
          Option.map (Set.min_elt set) ~f:(Hashtbl.find_exn vertex_of)
        in
        let contract v ~f =
          let around = neighbours v in
          print @@ lazy (sprintf "eliminating vertex %s" v);
          f ();
          examine v;
          List.iter around ~f:examine;
          loop ()
        in
        match pick !c11 with
        | Some v -> (
            match (G.pred_e cfa v, G.succ_e cfa v) with
            | [ (s, c1, _) ], [ (_, c2, d) ] ->
                contract v ~f:(fun () ->
                    G.remove_vertex cfa v;
                    G.add_edge_e cfa (s, seq [ c1; c2 ], d))
            | _ -> assert false)
        | None -> (
            match pick !c1n with
            | Some v -> (
                match G.pred_e cfa v with
                | [ (s, c1, _) ] ->
                    let es = G.succ_e cfa v in
                    contract v ~f:(fun () ->
                        G.remove_vertex cfa v;
                        List.iter es ~f:(fun (_s, c2, d) ->
                            G.add_edge_e cfa (s, seq [ c1; c2 ], d)))
                | _ -> assert false)
            | None -> (
                match pick !cn1 with
                | Some v -> (
                    match G.succ_e cfa v with
                    | [ (_, c2, d) ] ->
                        let es = G.pred_e cfa v in
                        contract v ~f:(fun () ->
                            G.remove_vertex cfa v;
                            List.iter es ~f:(fun (s, c1, _d) ->
                                G.add_edge_e cfa (s, seq [ c1; c2 ], d)))
                    | _ -> assert false)
                | None -> cfa)))
  in
  loop ()

(* [COAR_LTS_SIMPLIFY], a diagnostic switch: [worklist] (unset: the default)
   runs [simplify_worklist], [old] runs [simplify], [check] runs [simplify] on
   a copy and [simplify_worklist] on the graph and fails if their results
   differ (the vertex order and every printed transition).  Read by both
   simplifications of [analyze]: the main one and the one after a
   finite-control split. *)
let simplify_mode =
  match Sys.getenv "COAR_LTS_SIMPLIFY" with
  | None | Some "worklist" -> `Worklist
  | Some "old" -> `Rescan
  | Some "check" -> `Check
  | Some other -> failwithf "COAR_LTS_SIMPLIFY: unknown mode %s" other ()

let vertex_list cfa = G.fold_vertex (fun v acc -> v :: acc) cfa []

let simplify_by_mode ~print keep cfa =
  match simplify_mode with
  | `Rescan -> simplify ~print keep cfa
  | `Worklist -> simplify_worklist ~print keep cfa
  | `Check ->
      let other = G.copy cfa in
      let t0 = Stdlib.Sys.time () in
      let a = simplify ~print keep other in
      let t1 = Stdlib.Sys.time () in
      let b = simplify_worklist ~print keep cfa in
      let t2 = Stdlib.Sys.time () in
      let strs g =
        G.fold_edges_e (fun tr acc -> str_of_transition tr :: acc) g []
      in
      if
        not
          (Stdlib.( = ) (vertex_list a) (vertex_list b)
          && Stdlib.( = ) (strs a) (strs b))
      then failwith "COAR_LTS_SIMPLIFY=check: the two simplifications differ";
      eprintf
        "lts-simplify check: identical (%d vertices, %d edges); rescan %.3f \
         s, worklist %.3f s (CPU)\n%!"
        (G.nb_vertex b) (G.nb_edges b) (t1 -. t0) (t2 -. t1);
      b

(* commands keyed by physical identity (see [LiveVariables.def_use]) *)
module PhysCmd = Stdlib.Hashtbl.Make (struct
  type t = command

  let equal = phys_equal
  let hash = Stdlib.Hashtbl.hash_param 100 1000
end)

let live_vars_recompute =
  Option.is_some (Sys.getenv "COAR_LIVE_VARS_RECOMPUTE")

module LiveVariables =
  Graph.Fixpoint.Make
    (G)
    (struct
      type vertex = G.E.vertex
      type edge = G.E.t
      type g = G.t
      type data = sort_env_set

      let direction = Graph.Fixpoint.Backward
      let equal = Set.equal
      let join = Set.union

      (* the defined and used variables of an edge's command, computed once
         per command object: the fixpoint asks them of every edge at every
         pass, and on a large transition system recomputing them was most of
         the analysis (a pure function of the command, so the result is the
         same).  Keyed by physical identity, hashed deeply so that commands
         alike in their first nodes do not share a bucket.  The conversion
         runs on one domain, before any solver domain exists.
         [COAR_LIVE_VARS_RECOMPUTE] recomputes at every visit. *)
      let def_use_memo : (Ident.tvar Set.Poly.t * sort_env_set) PhysCmd.t =
        PhysCmd.create 1024

      let def_use c =
        if live_vars_recompute then (defined_vars c, used_vars c)
        else
          match PhysCmd.find_opt def_use_memo c with
          | Some r -> r
          | None ->
              let r = (defined_vars c, used_vars c) in
              PhysCmd.add def_use_memo c r;
              r

      let analyze (_, c, _) env =
        let def, use = def_use c in
        Set.union use (Set.filter env ~f:(fst >> Set.mem def >> not))
    end)

(* How [cut_points_of] breaks its ties, i.e. which of the many sets that
   meet every cycle it returns.

   - [Graph_order]: the order in which the graph's hash table lists its
     vertices.  It depends on the location names, so renaming the locations
     of a file can change the set.
   - [Loop_heads]: by the program's loop structure, independently of the hash
     table.  The loop heads are the targets of the back edges of a depth-first
     search from the start location (restarted at any vertex it does not
     reach), whose successors are visited in the order the locations first
     occur in the transitions; every cycle contains a back edge of such a
     search, so the heads alone meet every cycle.  A bypass then removes the
     vertices that are not heads before the heads, so that a head rather than
     a body vertex keeps the self-loop that makes it a cut point, and the
     largest-degree pick prefers a head; every remaining tie goes to the
     vertex that occurs first in the transitions.

   Both return a set that meets every cycle, and the termination encoding of
   a transition system has the same solution for every such set: a location
   outside the set can be read as a greatest fixpoint because every infinite
   run visits some cut point infinitely often.  So the choice never changes
   a verdict; it changes which locations carry a ranking obligation, and with
   it what the constraint solver has to find, and so its time.  On one
   termination input the hash order picked a body vertex where the loop head
   was available and MuVal stopped answering within 300 s, while MuStrat
   answered on that set and not on the loop heads: no rule is better for
   every engine. *)
type cut_point_choice = Graph_order | Loop_heads [@@deriving yojson]

(* [loop_heads g ~start ~rank]: the targets of the back edges of a
   depth-first search of [g] from [start] and then from every vertex not yet
   reached, both in increasing [rank], with each vertex's successors visited
   in increasing [rank].  Every cycle of [g] contains a back edge of the
   search, so the result meets every cycle.  Iterative: a simplified graph can
   have tens of thousands of vertices.  The result depends on [g]'s edges and
   on [rank] only, never on the hash table's order. *)
let loop_heads g ~start ~rank =
  let by_rank = List.sort ~compare:(fun a b -> Int.compare (rank a) (rank b)) in
  (* 0 white, 1 on the current path, 2 finished *)
  let color = Hashtbl.create (module String) in
  let get v = Option.value (Hashtbl.find color v) ~default:0 in
  let heads = ref Set.Poly.empty in
  let visit root =
    if get root = 0 then (
      Hashtbl.set color ~key:root ~data:1;
      let stack = Stack.create () in
      Stack.push stack (root, by_rank (G.succ g root));
      while not (Stack.is_empty stack) do
        match Stack.pop_exn stack with
        | v, [] -> Hashtbl.set color ~key:v ~data:2
        | v, w :: ws ->
            Stack.push stack (v, ws);
            let c = get w in
            if c = 1 then heads := Set.add !heads w
            else if c = 0 then (
              Hashtbl.set color ~key:w ~data:1;
              Stack.push stack (w, by_rank (G.succ g w)))
      done)
  in
  if G.mem_vertex g start then visit start;
  List.iter (by_rank (G.fold_vertex List.cons g [])) ~f:visit;
  !heads

(* [cut_points_of ?choice ?start ?rank g res]: [res] united with a set of
   vertices of [g] that meets every cycle of [g] (destroying [g]).  The Term
   encoding makes exactly these locations least fixpoints and reads every
   other one as a greatest fixpoint, so a cycle missed here is a loop taken to
   terminate.  Each step keeps the invariant that every cycle of the original
   graph either passes through a vertex already in [res] or maps to a cycle of
   the current graph: a vertex with a self-loop is moved to [res]; a vertex
   with at most one edge lies on no cycle; and a vertex [s] with one
   predecessor [p] and one successor [q], neither of them [s], is bypassed by
   an edge [p -> q], which turns every cycle through [s] into one through that
   edge.  The bypass is decided on the graph as it is when [s] is reached:
   deciding every bypass of a round up front and then applying them all
   removed the whole of a cycle whose vertices all had one predecessor and one
   successor (bypassing [b] in [a -> b -> c -> a] leaves [a -> c -> a], where
   [c]'s predecessor is no longer [b]), and the encoding answered that a loop
   that never exits terminates.

   The invariant holds whatever order the steps visit the vertices in, so
   [choice] (see [cut_point_choice]) changes which set is returned and never
   its property.  [start] and [rank] are read only by [Loop_heads]: the
   search's start and the order of first occurrence in the transitions; a
   vertex without a rank sorts after every ranked one, by name. *)
let cut_points_of ?(choice = Graph_order) ?start ?(rank = fun _ -> 0) g res =
  let heads, order =
    match choice with
    | Graph_order -> (Set.Poly.empty, None)
    | Loop_heads ->
        let heads =
          match start with
          | Some start -> loop_heads g ~start ~rank
          | None -> loop_heads g ~start:"" ~rank
        in
        (* heads last, then by rank, then by name: a total order *)
        let compare a b =
          match Bool.compare (Set.mem heads a) (Set.mem heads b) with
          | 0 -> (
              match Int.compare (rank a) (rank b) with
              | 0 -> String.compare a b
              | c -> c)
          | c -> c
        in
        (heads, Some compare)
  in
  let rec go g res =
    if DFS.has_cycle g then (
      let vertices_self_loop =
        G.fold_vertex
          (fun s vs -> if G.mem_edge g s s then Set.add vs s else vs)
          g Set.Poly.empty
      in
      Set.iter vertices_self_loop ~f:(G.remove_vertex g);
      let res = Set.union res vertices_self_loop in
      let vertices_deg_leq_1 =
        G.fold_vertex
          (fun s vs ->
            if G.in_degree g s + G.out_degree g s <= 1 then Set.add vs s
            else vs)
          g Set.Poly.empty
      in
      Set.iter vertices_deg_leq_1 ~f:(G.remove_vertex g);
      let visit_order =
        let vs = G.fold_vertex (fun s vs -> s :: vs) g [] in
        match order with None -> vs | Some compare -> List.sort vs ~compare
      in
      let bypassed =
        List.fold visit_order ~init:false ~f:(fun bypassed s ->
            if not (G.mem_vertex g s) then bypassed
            else
              match (G.pred g s, G.succ g s) with
              | [ pred ], [ succ ] when String.(pred <> s && succ <> s) ->
                  if not @@ G.mem_edge g pred succ then G.add_edge g pred succ;
                  G.remove_vertex g s;
                  true
              | _ -> bypassed)
      in
      if
        Set.is_empty vertices_self_loop
        && Set.is_empty vertices_deg_leq_1
        && not bypassed
      then (
        let v =
          match order with
          | None ->
              snd
              @@ G.fold_vertex
                   (fun s (deg0, s0) ->
                     let deg = G.in_degree g s + G.out_degree g s in
                     if deg > deg0 then (deg, s) else (deg0, s0))
                   g (-1, "")
          | Some _ ->
              (* the largest degree; among those a head; then by rank and
                 name *)
              let better (d1, h1, r1, n1) (d2, h2, r2, n2) =
                if d1 <> d2 then d1 > d2
                else if Bool.(h1 <> h2) then h1
                else if r1 <> r2 then r1 < r2
                else String.(n1 < n2)
              in
              let _, _, _, v =
                G.fold_vertex
                  (fun s best ->
                    let c =
                      ( G.in_degree g s + G.out_degree g s,
                        Set.mem heads s,
                        rank s,
                        s )
                    in
                    match best with
                    | Some b when not (better c b) -> best
                    | _ -> Some c)
                  g None
                |> Option.value_exn
              in
              v
        in
        G.remove_vertex g v;
        go g @@ Set.add res v)
      else go g res)
    else res
  in
  go g res

(* [rank_of trans start]: the position of each location's first occurrence
   in [start :: trans] (source before target), and [max_int] for any other
   name: the order [Loop_heads] breaks its ties by. *)
let rank_of trans start =
  let tbl = Hashtbl.create (module String) in
  let add v =
    if not (Hashtbl.mem tbl v) then
      Hashtbl.set tbl ~key:v ~data:(Hashtbl.length tbl)
  in
  add start;
  List.iter trans ~f:(fun (f, _, t) ->
      add f;
      add t);
  fun v -> Option.value (Hashtbl.find tbl v) ~default:Int.max_value

(* Finite-control splitting: a variable that only ever holds one of finitely
   many constants is moved from the data state into the control location.

   [Fc] is the greatest set of integer variables [z] such that every
   assignment [z := t] has [t] an integer constant or a variable of [Fc],
   cut down to the variables some guard reads and those copied into them
   (a smaller [Fc] is still exact: the others stay data).  The product
   automaton has a location
   [(l, rho)] for each location [l] and each partial valuation [rho] of [Fc]
   reachable from [(start, nothing known)], where a variable dead at [l] is
   forgotten (its value is never read before being overwritten).  Each edge
   [(l, c, l')] gives, from [(l, rho)], one edge to [(l', rho')] per
   valuation [rho'] that [c] can produce from [rho], labelled by [c]
   specialised to the paths that produce it: reads of [Fc] replaced by their
   constants, assignments to [Fc] removed, and branches whose guard becomes
   false dropped.

   Assumes: no command reads a variable of [Fc] whose value is unknown on
   some path (otherwise nothing is done).  Guarantees: the product,
   restricted to the states reachable from the start, and the original are
   related by a bijection between runs that maps [(l, sigma)] to
   [((l, rho), sigma)] with [rho] the known part of [sigma] on [Fc] and
   preserves every step, so a run is infinite in one exactly when it is in
   the other: termination and non-termination are preserved, not
   approximated.  It changes where a ranking function is looked for: a loop
   whose control cycles through finitely many values of a variable becomes a
   cycle of locations, and the cut point then sees the composed effect of
   the whole cycle (a ranking argument over a period of several iterations
   becomes one over a single one).  This is the special case, with the
   equalities [z = c] as the properties, of control-flow refinement by
   partial evaluation with property-based abstraction (J. J. Domenech,
   J. P. Gallagher, S. Genaim, "Control-Flow Refinement by Partial
   Evaluation, and its Application to Termination and Cost Analysis", TPLP
   19(5-6):990-1005, 2019).

   Returns [None] (and the caller keeps the original) when [Fc] is empty or
   read by no guard, when a read of an unknown value occurs, when the
   product would exceed [finite_control_max_locations] locations or
   [finite_control_max_factor] times the original's, when a command's paths
   end in more valuations than that or the specialisation visits more than
   [finite_control_max_work] paths in all, or when no location is split
   (nothing to gain). *)
let finite_control_max_locations = 64
let finite_control_max_factor = 8
let finite_control_max_work = 100_000

exception Finite_control_abort

let finite_control_split ~print ~start cfa =
  let edges = G.fold_edges_e List.cons cfa [] in
  let rec substs acc = function
    | Skip | Assume _ -> acc
    | Subst ((x, s), t) -> (x, s, t) :: acc
    | Seq (c1, c2) | Choice (c1, c2) -> substs (substs acc c1) c2
  in
  let rec guard_vars acc = function
    | Assume phi -> Set.union acc (Formula.tvs_of phi)
    | Skip | Subst _ -> acc
    | Seq (c1, c2) | Choice (c1, c2) -> guard_vars (guard_vars acc c1) c2
  in
  let assigns = List.concat_map edges ~f:(fun (_, c, _) -> substs [] c) in
  let guarded =
    List.fold edges ~init:Set.Poly.empty ~f:(fun acc (_, c, _) ->
        guard_vars acc c)
  in
  (* the integer value of a closed term, if it is an integer numeral *)
  let int_const t =
    match t with Term.FunApp (T_int.Int n, [], _) -> Some n | _ -> const_of t
  in
  let fc =
    let cand =
      Set.Poly.of_list
      @@ List.filter_map assigns ~f:(fun (x, s, _) ->
          match s with T_int.SInt -> Some x | _ -> None)
    in
    let rec fix fc =
      let ok x =
        List.for_all assigns ~f:(fun (y, s, t) ->
            (not (Stdlib.( = ) x y))
            || (match s with T_int.SInt -> true | _ -> false)
               && (Option.is_some (int_const t)
                  ||
                  match t with
                  | Term.Var (z, _, _) -> Set.mem fc z
                  | _ -> false))
      in
      let fc' = Set.filter fc ~f:ok in
      if Set.length fc' = Set.length fc then fc else fix fc'
    in
    (* only the variables a guard reads, and those copied into one: a
       constant-valued variable no guard depends on has nothing to decide
       and only multiplies the valuations (a large program can have dozens
       of such flags) *)
    let fc = fix cand in
    let rec cone rel =
      let rel' =
        List.fold assigns ~init:rel ~f:(fun acc (x, _, t) ->
            match t with
            | Term.Var (y, _, _) when Set.mem acc x && Set.mem fc y ->
                Set.add acc y
            | _ -> acc)
      in
      if Set.length rel' = Set.length rel then rel else cone rel'
    in
    cone (Set.inter fc guarded)
  in
  if Set.is_empty fc then None
  else
    try
      let live = LiveVariables.analyze (fun _ -> Set.Poly.empty) cfa in
      let live_fc l =
        Set.Poly.filter_map (live l) ~f:(fun (x, _) ->
            if Set.mem fc x then Some x else None)
      in
      (* a valuation: every variable of [fc], [None] when unknown *)
      let unknown =
        Map.Poly.of_alist_exn
          (List.map (Set.to_list fc) ~f:(fun x -> (x, None)))
      in
      let forget l rho =
        let lv = live_fc l in
        Map.Poly.mapi rho ~f:(fun ~key ~data ->
            if Set.mem lv key then data else None)
      in
      let known rho =
        Map.Poly.filter_map rho ~f:(Option.map ~f:(fun n -> T_int.mk_int n))
      in
      let check_reads rho tvs =
        if
          Set.exists tvs ~f:(fun x ->
              match Map.Poly.find rho x with Some None -> true | _ -> false)
        then raise Finite_control_abort
      in
      let mentions_fc tvs = Set.exists tvs ~f:(Set.mem fc) in
      let key rho = Map.Poly.to_alist rho in
      (* the commands [c] runs from [rho], grouped by the valuation they end
         in, each specialised to [rho] *)
      let work = ref 0 in
      let group l =
        (* the work is bounded: a command whose paths end in more
           valuations than the product may have locations, or a split whose
           specialisation has visited [finite_control_max_work] paths in
           all, is abandoned (on a 2,000-line input the unbounded split did
           not finish in 60 s) *)
        let n = List.length l in
        work := !work + n;
        if n > finite_control_max_locations || !work > finite_control_max_work
        then raise Finite_control_abort;
        let tbl = Hashtbl.Poly.create () in
        let order = ref [] in
        List.iter l ~f:(fun (rho, c) ->
            let k = key rho in
            match Hashtbl.Poly.find tbl k with
            | Some (r, cs) -> Hashtbl.Poly.set tbl ~key:k ~data:(r, c :: cs)
            | None ->
                order := k :: !order;
                Hashtbl.Poly.set tbl ~key:k ~data:(rho, [ c ]));
        List.rev_map !order ~f:(fun k ->
            let rho, cs = Hashtbl.Poly.find_exn tbl k in
            (rho, choice (List.rev cs)))
      in
      let rec spec rho = function
        | Skip -> [ (rho, Skip) ]
        | Assume phi ->
            let tvs = Formula.tvs_of phi in
            if not (mentions_fc tvs) then [ (rho, Assume phi) ]
            else (
              check_reads rho tvs;
              let phi' = Evaluator.simplify (Formula.subst (known rho) phi) in
              if Formula.is_false phi' then []
              else if Formula.is_true phi' then [ (rho, Skip) ]
              else [ (rho, Assume phi') ])
        | Subst ((x, _), t) when Set.mem fc x ->
            let v =
              match int_const t with
              | Some n -> Some n
              | None -> (
                  match t with
                  | Term.Var (y, _, _) -> Map.Poly.find_exn rho y
                  | _ -> raise Finite_control_abort)
            in
            [ (Map.Poly.set rho ~key:x ~data:v, Skip) ]
        | Subst ((x, s), t) ->
            let tvs = Term.tvs_of t in
            if not (mentions_fc tvs) then [ (rho, Subst ((x, s), t)) ]
            else (
              check_reads rho tvs;
              [ (rho, Subst ((x, s), Term.subst (known rho) t)) ])
        | Seq (c1, c2) ->
            group
            @@ List.concat_map (spec rho c1) ~f:(fun (rho1, c1') ->
                List.map (spec rho1 c2) ~f:(fun (rho2, c2') ->
                    (rho2, seq [ c1'; c2' ])))
        | Choice (c1, c2) -> group (spec rho c1 @ spec rho c2)
      in
      let n_orig = G.nb_vertex cfa in
      let limit =
        Int.min finite_control_max_locations (finite_control_max_factor * n_orig)
      in
      let names = Hashtbl.Poly.create () in
      let taken = Hash_set.Poly.of_list (G.fold_vertex List.cons cfa []) in
      let count = Hashtbl.create (module String) in
      let name_of (l, rho) =
        let k = (l, key rho) in
        match Hashtbl.Poly.find names k with
        | Some n -> (n, false)
        | None ->
            if Hashtbl.Poly.length names >= limit then
              raise Finite_control_abort;
            let n =
              (* the first copy of a location keeps its name, so that an
                 unsplit location reads as before *)
              if not (Hashtbl.mem count l) then l
              else
                let rec fresh i =
                  let c = sprintf "%s_fc%d" l i in
                  if Hash_set.mem taken c then fresh (i + 1) else c
                in
                fresh (Option.value (Hashtbl.find count l) ~default:0)
            in
            Hashtbl.update count l ~f:(function None -> 1 | Some i -> i + 1);
            Hash_set.add taken n;
            Hashtbl.Poly.set names ~key:k ~data:n;
            (n, true)
      in
      let pg = G.create () in
      let start_rho = forget start unknown in
      let start_name, _ = name_of (start, start_rho) in
      G.add_vertex pg start_name;
      let queue = Queue.create () in
      Queue.enqueue queue (start, start_rho, start_name);
      while not (Queue.is_empty queue) do
        let l, rho, n = Queue.dequeue_exn queue in
        List.iter (G.succ_e cfa l) ~f:(fun (_, c, l') ->
            List.iter (spec rho c) ~f:(fun (rho', c') ->
                let rho' = forget l' rho' in
                let n', fresh = name_of (l', rho') in
                if fresh then (
                  G.add_vertex pg n';
                  Queue.enqueue queue (l', rho', n'));
                G.add_edge_e pg (G.E.create n c' n')))
      done;
      let split = Hashtbl.exists count ~f:(fun i -> i > 1) in
      if not split then None
      else (
        print
        @@ lazy
             (sprintf "finite-control splitting on %s: %d locations from %d"
                (String.concat_map_set ~sep:", " fc ~f:Ident.name_of_tvar)
                (G.nb_vertex pg) n_orig);
        Some pg)
    with Finite_control_abort -> None

let analyze ~print ?(cut_point_choice = Graph_order) ?(finite_control = false)
    ((s, types, e, c, trans, b) as lts) =
  print @@ lazy "************* simplifying LTS ***************";
  print @@ lazy (sprintf "input LTS:\n%s" @@ str_of_lts lts);
  let trans_with_error =
    match e with
    | Some error_state -> (error_state, Skip, error_state) :: trans
    | None -> trans
  in
  match s with
  | None ->
      ((fun _ -> Set.Poly.empty), Set.Poly.empty, (s, types, e, c, trans, b))
  | Some s ->
      let graph = graph_of trans_with_error in
      (* a start location no transition mentions is a vertex too: a run from
         it ends at once, and the encoding asks for its live variables *)
      G.add_vertex graph s;
      let cfa =
        Common.PhaseTime.with_phase "lts-simplify" @@ fun () ->
        let buchi = Set.Poly.of_list (Option.value b ~default:[]) in
        simplify_by_mode ~print
          (fun v -> String.(s = v) || Set.mem buchi v)
          graph
      in
      (* only with no error, cut-point or Buechi location named: those name
         original locations, which the split renames *)
      let cfa =
        if
          finite_control && Option.is_none e && Option.is_none c
          && Option.is_none b
        then
          Common.PhaseTime.with_phase "finite-control-split" @@ fun () ->
          match finite_control_split ~print ~start:s cfa with
          | Some pg -> simplify_by_mode ~print (fun v -> String.(s = v)) pg
          | None -> cfa
        else cfa
      in
      let live_vars =
        Common.PhaseTime.with_phase "live-vars" @@ fun () ->
        LiveVariables.analyze (fun _ -> Set.Poly.empty) cfa
      in
      let cut_points =
        Common.PhaseTime.with_phase "cut-points" @@ fun () ->
        match cut_point_choice with
        | Graph_order -> cut_points_of (G.copy cfa) Set.Poly.empty
        | Loop_heads ->
            cut_points_of ~choice:Loop_heads ~start:s
              ~rank:(rank_of trans_with_error s) (G.copy cfa) Set.Poly.empty
      in
      let lts' = (Some s, types, e, c, of_graph cfa, b) in
      print @@ lazy (sprintf "simplified LTS:\n%s" @@ str_of_lts lts');
      print
      @@ lazy
           (sprintf "cut points%s: %s"
              (match cut_point_choice with
              | Graph_order -> ""
              | Loop_heads -> " (loop heads)")
           @@ String.concat_set ~sep:", " cut_points);
      (live_vars, cut_points, lts')

(* [scc_restriction lts]: the restriction of [lts] to the nontrivial strongly
   connected components of its control graph (a component of two or more
   locations, or one location with a transition to itself), entered anywhere:
   the transitions of [lts] whose two ends lie in one such component, and a
   fresh start location with a [Skip] transition to every location of every
   such component; no error, cut-point or Buechi location, and [lts]'s
   variables, unconstrained at the fresh start as at any start.  [None] when
   [lts] has no such component.  Its runs are exactly the runs of [lts] that
   stay inside one component, started at any of its locations in any state
   (after the one [Skip] step): no transition joins two components, so a run
   never leaves the component it entered.

   The termination fact this serves: if the restriction terminates (no
   infinite run), so does [lts] when it names no error location; and an
   [lts] with no component terminates.  An infinite run of [lts] passes from
   one component to another only along the acyclic graph of components, so it
   changes component finitely often and from some step on stays in one
   component C, which is nontrivial since the run takes infinitely many steps
   in it; that suffix, from its first location in its state there, is an
   infinite run of the restriction.  The converse fails (the restriction
   starts from states [lts] may never reach), so this decides only [YES].  An
   error location is excluded because the termination encoding gives it a
   self-loop that is not among the transitions. *)
module SCC = Components.Make (G)

let scc_restriction ((_s, types, _e, _c, trans, _b) : lts) : lts option =
  let g = graph_of trans in
  let comp_of = Hashtbl.create (module String) in
  SCC.scc_list g
  |> List.filter ~f:(function
       | [ v ] -> not (List.is_empty (G.find_all_edges g v v))
       | [] -> false
       | _ -> true)
  |> List.iteri ~f:(fun i comp ->
         List.iter comp ~f:(fun v -> Hashtbl.set comp_of ~key:v ~data:i));
  if Hashtbl.is_empty comp_of then None
  else
    let rec fresh n =
      let name = sprintf "scc_entry_%d" n in
      if G.mem_vertex g name then fresh (n + 1) else name
    in
    let entry = fresh 0 in
    let inside =
      List.filter trans ~f:(fun (f, _, t) ->
          match (Hashtbl.find comp_of f, Hashtbl.find comp_of t) with
          | Some i, Some j -> i = j
          | _ -> false)
    in
    let entries =
      Hashtbl.keys comp_of
      |> List.sort ~compare:String.compare
      |> List.map ~f:(fun v -> (entry, Skip, v))
    in
    Some (Some entry, types, None, None, entries @ inside, None)

(* [stutter_dead_ends lts]: [lts] with a [Skip] self-loop at every location
   that has no outgoing transition (the start location included), so that a
   run reaching one repeats its final state for ever instead of ending.
   Guarantees: the result's transitions are [lts]'s followed by one
   [(l, Skip, l)] per such location, in the order of the location names, and
   a location that has an outgoing transition gets none -- a state there
   whose transitions are all disabled still has no successor.  Every other
   component is unchanged.  This is the reading of a final state that T2's
   CTL checker and LTL-VerP's terminal location give; without it a run that
   reaches such a location is not a run at all. *)
let stutter_dead_ends ((start, types, error, cutpoint, trans, buchi) : lts) :
    lts =
  let sources = String.Set.of_list (List.map trans ~f:fst3) in
  let dead =
    String.Set.of_list (Option.to_list start @ List.map trans ~f:trd3)
    |> Set.filter ~f:(Fn.non (Set.mem sources))
    |> Set.to_list
  in
  (start, types, error, cutpoint, trans @ List.map dead ~f:(fun l -> (l, Skip, l)), buchi)
