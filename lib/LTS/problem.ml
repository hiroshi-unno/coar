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
  frozen_location_invariants : bool; [@default false]
      (** the exact rewrites of the automaton product, all together: for
         [(ltl ...)], before the product is built, (1) every atom of the
         formula over never-written variables whose truth the initial
         condition decides is replaced by that truth, (2) each such fact
         guards every transition, and (3) every transition out of a location
         is guarded with the atoms over never-written variables that hold at
         every reachable state of that location; and, for [(ltl ...)] on the
         universal route and for [(automaton ...)], (4) an automaton state
         that accepts every word gets no copy of the program in the parity
         product (the [LtsLtl] functions [fix_frozen_atoms],
         [assume_frozen_facts], [frozen_location_invariants] and
         [parity_product]).  Each is exact: no step of any run is removed or
         added, so only which answers a budget reaches moves.
         One field, not one per rewrite: each rewrite moves the answers on
         its own, and they interact.  On an LTL-VerP program whose loop has
         a linear ranking only under a guard its entry asserts, (1), (2) and
         (4) without (3) lost the answer the plain reduction gives within
         600 s, and all four gave it again.  Of the combinations, only
         "none" and "all four" were run without a loss against the plain
         reduction, so they are the only two a configuration can select. *)
}
[@@deriving yojson]

let default_automaton =
  { route = Existential_negation; frozen_location_invariants = false }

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

(* [check_bv_literals map trans]: raises [Malformed] naming the first integer
   literal of [trans] that the sort substitution [map] makes a bit-vector too
   narrow to hold it, and returns unit otherwise.
   Why: [subst_sorts_command] turns such a literal into a bit-vector value, and
   a literal that needs more bits than its width (two's complement for a
   negative one, the plain binary length for a positive one, as the conversion
   itself counts) has no bit-vector value, so the conversion raised a
   [Failure] from inside the substitution and the reader crashed.  The files
   that do this are written over the integers: they spell out 32-bit
   wrap-around as [x % 4294967296] and guards as [x > 2147483647], which under
   a 32-bit reading would denote a different program even where every literal
   fitted, so the input is refused and the refusal names the integer reading;
   wrapping the literal to the width instead would read [x % 4294967296] as a
   remainder by zero.
   Contract: [map] is the substitution [subst_sorts_command] is then given; on
   return every literal it sends to [SBV size] fits in [T_bv.bits_of size]
   bits, which is exactly the representability the conversion asks.  A literal
   that is not an integer numeral is left to the conversion. *)
let check_bv_literals map trans =
  let check where fsyms =
    Set.iter fsyms ~f:(function
      | T_num.Value (value, svar) -> (
          match Term.subst_sorts_sort map (Sort.SVar svar) with
          | T_bv.SBV size -> (
              let bits = T_bv.bits_of size in
              match Z.of_string value with
              | z when required_bits z > bits ->
                  raise
                    (Malformed
                       (sprintf
                          "the integer literal %s (in %s) needs %d bits and \
                           this run reads the file's integers as %d-bit \
                           bit-vectors; a file whose literals exceed the \
                           width is read over the integers, with a solver \
                           configuration whose t2_integers is Mathematical \
                           (as config/solver/muval.json)"
                          value (force where) (required_bits z) bits))
              | _ -> ()
              | exception exn_ when not (Common.Timer.is_async exn_) -> ())
          | _ -> ())
      | _ -> ())
  in
  let rec command = function
    | Skip -> ()
    | Assume phi ->
        check
          (lazy (sprintf "assume(%s)" (Formula.str_of phi)))
          (Formula.funsyms_of phi)
    | Subst ((x, _), t) ->
        check
          (lazy (sprintf "the assignment to %s" (Ident.name_of_tvar x)))
          (Term.funsyms_of t)
    | Seq (c1, c2) | Choice (c1, c2) ->
        command c1;
        command c2
  in
  List.iter trans ~f:(fun (_, c, _) -> command c)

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
   width-less bit-vector sort and symbol gets that width and [d.default_signed] ([resolve_bv_widths]); an integer literal
   too wide for the bit-vector sort it receives is refused as [Malformed] ([check_bv_literals]).  [integers] must be the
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
  if bv_mode then check_bv_literals map trans;
  let trans = List.map trans ~f:(subst_sorts_trans senv map) in
  let trans =
    if bv_mode then
      resolve_bv_widths ~width:default_width ~signed:default_signed trans
    else trans
  in
  (s, types, e, c, trans, b)

(* ---- Folding a range reduction written as a two-sided diamond ----

   llvm2kittel writes the reduction of an integer [v] into a range [lo, hi]
   of [m = hi - lo + 1] integers (the signed 32-bit wrap: lo = -2^31,
   hi = 2^31 - 1) not as one assignment but as seven transitions through
   four locations of their own:

     X   --assume(v > hi)-->  B1   B1  --T := lo + ((v - hi - 1) % m), temps--> E
     X   --assume(v <= hi)--> B2   B2  --T := v--> B2e
     B2e --assume(v < lo)-->  B3   B3  --T := hi - ((lo - v - 1) % m), temps--> E
     B2e --assume(v >= lo)--> E

   Its guards mention [v], so no later slicing of irrelevant arguments can
   remove the diamond, and each of its locations stays a predicate of the
   fixpoint problem built from the system.  [fold_wrap_diamonds] replaces each
   such diamond by the one transition [X --T := red(v)--> E], where
     red(v) = ite(lo <= v <= hi, v, lo + ((v - lo) mod m))
   with [mod] the Euclidean remainder ([T_int.Rem Euclidean], SMT-LIB's
   [mod]), one remainder per fold.  The term keeps the diamond's own case
   split: on the in-range branch, the one an ordinary step takes, it is the
   linear term v, so an SMT query about such a step meets no remainder
   unless the solver explores the out-of-range branch.  Exactness: the
   else-branch lo + ((v - lo) mod m) alone already equals red(v) for every
   integer v, and on [lo, hi] it equals v, so the ite has the same value as
   that branch everywhere.  It is not written with the truncating [%] of
   the T2 reader, as ((((v - lo) % m) + m) % m) + lo, although that term has
   the same value for every integer v: an SMT solver encodes each
   truncating remainder as a Euclidean one plus a case split on the signs,
   and with two of them on every step a lasso search's queries that decided
   in under two seconds on the unfolded diamond no longer decided within
   thirty.  red(v) lies in [lo, hi], is congruent to v modulo m, and is v
   itself on [lo, hi].

   Contract.  Assumes a system after [typeinf] under the mathematical integer
   reading (integer-sorted terms built from [T_int] symbols); on any other
   input no diamond matches and the system is returned unchanged.
   Guarantees: the result has the same runs as the input projected on the
   locations other than the folded B1, B2, B2e, B3 and on the variables other
   than the folded diamonds' temporaries, so every mode whose property
   names neither those locations nor those variables (termination,
   non-termination, safety, the Buechi modes) has the same answer.  Why that
   holds, checked per diamond before it is folded:
   - B1, B2, B2e, B3 and X are distinct; B1, B2, B2e, B3 are not the start,
     the error location, the cut point or a Buechi location; E is none of
     the four; B1 and B2 are entered only from X, B2e only from B2 and B3
     only from B2e; B1, B2 and B3 have one outgoing transition, B2e two.
     So every run through the diamond enters at X, leaves at E after two to
     four steps, and no cycle passes inside it.
   - Each pair of guards is complementary over the integers (v >= hi + 1
     against v <= hi; v <= lo - 1 against v >= lo, read after B2's
     assignment), so the diamond blocks no state and adds no choice.
   - B2 assigns exactly T := v.  B1's and B3's commands are assignments only;
     executed symbolically (B3 after B2), the final value of T is a
     remainder of an affine term in [v] alone, of the form
       B1: lo + ((v + b) % m),  b = -lo (mod m),  v + b >= 0 for v >= hi + 1;
       B3: hi - ((b' - v) % m), b' = lo - 1 (mod m), b' - v >= 0 for v <= lo - 1;
     so the dividend is non-negative wherever the branch is taken (the
     remainder's rounding then does not matter; the ceiling mode, whose
     remainder of a positive dividend can be negative, is not accepted), and
     on its guard each value is red(v); on the middle branch v is in
     [lo, hi] and red(v) = v.
   - Every other variable B1 or B3 assigns (a temporary) is not [v], not T,
     and is mentioned by no transition outside the diamond, so its value
     never reaches a guard or another variable.
   A diamond is folded only when all of this holds; each fold is exact on the
   system it is applied to, so a sequence of folds is exact.  Returns the
   system and the number of diamonds folded. *)

(* [affine_in v t] is [Some (a, b)] when [t] denotes a * v + b on every
   integer value of [v] ([v = None]: [t] mentions no variable and a = 0),
   [t] built from integer literals, [v], [+], [-], negation and
   multiplication with a literal side; [None] for anything else *)
let rec affine_in v t =
  let both t1 t2 f =
    match (affine_in v t1, affine_in v t2) with
    | Some p1, Some p2 -> f p1 p2
    | _ -> None
  in
  match t with
  | Term.FunApp (T_int.Int n, [], _) -> Some (Z.zero, n)
  | Term.Var (x, T_int.SInt, _) -> (
      match v with
      | Some v when Ident.tvar_equal x v -> Some (Z.one, Z.zero)
      | _ -> None)
  | Term.FunApp (T_int.Add, [ t1; t2 ], _) ->
      both t1 t2 (fun (a1, b1) (a2, b2) -> Some (Z.(a1 + a2), Z.(b1 + b2)))
  | Term.FunApp (T_int.Sub, [ t1; t2 ], _) ->
      both t1 t2 (fun (a1, b1) (a2, b2) -> Some (Z.(a1 - a2), Z.(b1 - b2)))
  | Term.FunApp (T_int.Neg, [ t1 ], _) ->
      Option.map (affine_in v t1) ~f:(fun (a, b) -> (Z.neg a, Z.neg b))
  | Term.FunApp (T_int.Mul, [ t1; t2 ], _) ->
      both t1 t2 (fun (a1, b1) (a2, b2) ->
          if Z.equal a1 Z.zero then Some (Z.(b1 * a2), Z.(b1 * b2))
          else if Z.equal a2 Z.zero then Some (Z.(a1 * b2), Z.(b1 * b2))
          else None)
  | _ -> None

(* [remainder_form v t] is [Some (c, k, (a, b), m)] when [t] denotes
   c + k * ((a * v + b) % m) with [k] = 1 or -1, [m] a positive literal and
   [%] a remainder whose rounding is Euclidean, truncating or flooring (the
   three agree on a non-negative dividend and a positive divisor) *)
let remainder_form v t =
  let rec summands sign t acc =
    match t with
    | Term.FunApp (T_int.Add, [ t1; t2 ], _) ->
        summands sign t1 (summands sign t2 acc)
    | Term.FunApp (T_int.Sub, [ t1; t2 ], _) ->
        summands sign t1 (summands (Z.neg sign) t2 acc)
    | Term.FunApp (T_int.Neg, [ t1 ], _) -> summands (Z.neg sign) t1 acc
    | t -> (sign, t) :: acc
  in
  let rems, rest =
    List.partition_tf (summands Z.one t []) ~f:(function
      | _, Term.FunApp (T_int.Rem _, _, _) -> true
      | _ -> false)
  in
  let consts = List.map rest ~f:(fun (s, t) -> (s, affine_in None t)) in
  if List.exists consts ~f:(fun (_, c) -> Option.is_none c) then None
  else
    let c =
      List.fold consts ~init:Z.zero ~f:(fun acc (s, c) ->
          match c with Some (_, b) -> Z.(acc + (s * b)) | None -> acc)
    in
    match rems with
    | [
     ( k,
       Term.FunApp
         ( T_int.Rem (Value.Euclidean | Value.Truncated | Value.Flooring),
           [ dividend; divisor ],
           _ ) );
    ] -> (
        match (affine_in (Some v) dividend, affine_in None divisor) with
        | Some ab, Some (_, m) when Z.gt m Z.zero -> Some (c, k, ab, m)
        | _ -> None)
    | _ -> None

(* [bound_of phi] is [Some (v, `Lower c)] when [phi] is v >= c over the
   integers and [Some (v, `Upper c)] when it is v <= c, for an integer
   variable [v] compared with a literal by one of < <= > >= on either side *)
let bound_of = function
  | Formula.Atom (Atom.App (Predicate.Psym psym, [ t1; t2 ], _), _) -> (
      let var = function Term.Var (x, T_int.SInt, _) -> Some x | _ -> None in
      let lit t = Option.map (affine_in None t) ~f:snd in
      let oriented psym x c =
        match psym with
        | T_int.Gt -> Some (x, `Lower (Z.succ c))
        | T_int.Geq -> Some (x, `Lower c)
        | T_int.Lt -> Some (x, `Upper (Z.pred c))
        | T_int.Leq -> Some (x, `Upper c)
        | _ -> None
      in
      let flip = function
        | T_int.Gt -> Some T_int.Lt
        | T_int.Geq -> Some T_int.Leq
        | T_int.Lt -> Some T_int.Gt
        | T_int.Leq -> Some T_int.Geq
        | _ -> None
      in
      match (var t1, lit t2, var t2, lit t1) with
      | Some x, Some c, _, _ -> oriented psym x c
      | _, _, Some x, Some c ->
          Option.bind (flip psym) ~f:(fun p -> oriented p x c)
      | _ -> None)
  | _ -> None

(* the final value of every variable a command of assignments only assigns,
   as a term over the values before it, and the set of variables assigned;
   [None] when the command assumes or chooses *)
let rec exec_assignments (map, assigned) = function
  | Skip -> Some (map, assigned)
  | Subst ((x, _), t) ->
      Some (Map.Poly.set map ~key:x ~data:(Term.subst map t), Set.add assigned x)
  | Seq (c1, c2) ->
      Option.bind (exec_assignments (map, assigned) c1) ~f:(fun st ->
          exec_assignments st c2)
  | Assume _ | Choice _ -> None

(* read once at start-up: a census of the files where the fold acts reads
   this line, one per file read, on stderr *)
let wrap_fold_trace =
  Option.is_some (Stdlib.Sys.getenv_opt "COAR_WRAP_FOLD_TRACE")

(* one diamond of the shape above in the system, as the indices of its seven
   transitions and the transition replacing them, or [None] *)
let find_wrap_diamond (start, _, error, cutpoint, trans, buchi) =
  let trs = Array.of_list trans in
  let n = Array.length trs in
  let out_of = Hashtbl.Poly.create () in
  let in_of = Hashtbl.Poly.create () in
  Array.iteri trs ~f:(fun i (src, _, dst) ->
      Hashtbl.add_multi out_of ~key:src ~data:i;
      Hashtbl.add_multi in_of ~key:dst ~data:i);
  let outs l = List.rev (Hashtbl.find_multi out_of l) in
  let ins l = Hashtbl.find_multi in_of l in
  let src i = Tuple3.get1 trs.(i) in
  let cmd i = Tuple3.get2 trs.(i) in
  let dst i = Tuple3.get3 trs.(i) in
  let is l = Option.exists ~f:(String.equal l) in
  let reserved l =
    is l start || is l error || is l cutpoint
    || Option.exists buchi ~f:(fun bs -> List.mem bs l ~equal:String.equal)
  in
  let guard i = match cmd i with Assume phi -> Some phi | _ -> None in
  let only_entry l i = match ins l with [ j ] -> j = i | _ -> false in
  let single = function [ i ] -> Some i | _ -> None in
  let check b = if b then Some () else None in
  let ( let* ) x f = Option.bind x ~f in
  let try_pair i1 i2 =
    (* i1: X --v >= hi + 1--> B1 and i2: X --v <= hi--> B2 *)
    let* phi1 = guard i1 in
    let* phi2 = guard i2 in
    let* v, lower = bound_of phi1 in
    let* v', upper = bound_of phi2 in
    let* hi =
      match (lower, upper) with
      | `Lower h1, `Upper hi when Ident.tvar_equal v v' && Z.equal h1 (Z.succ hi)
        ->
          Some hi
      | _ -> None
    in
    let x = src i1 and b1 = dst i1 and b2 = dst i2 in
    let* j1 = single (outs b1) in
    let* j2 = single (outs b2) in
    let* () = check (only_entry b1 i1 && only_entry b2 i2) in
    let b2e = dst j2 in
    (* B2: exactly T := v *)
    let* sort_t =
      match cmd j2 with Subst ((_, s), _) -> Some s | _ -> None
    in
    let* map2, assigned2 = exec_assignments (Map.Poly.empty, Set.Poly.empty) (cmd j2) in
    let* t = match Set.to_list assigned2 with [ t ] -> Some t | _ -> None in
    let* () =
      match Map.Poly.find map2 t with
      | Some (Term.Var (y, T_int.SInt, _)) when Ident.tvar_equal y v -> Some ()
      | _ -> None
    in
    (* B2e: v <= lo - 1 to B3, v >= lo to E, read after B2 *)
    let* () = check (only_entry b2e j2) in
    let* k1, k2 = match outs b2e with [ k1; k2 ] -> Some (k1, k2) | _ -> None in
    let after_b2 i =
      let* phi = guard i in
      let* y, bound = bound_of (Formula.subst map2 phi) in
      if Ident.tvar_equal y v then Some bound else None
    in
    let* (k_lo, lo_m1), (k_in, lo) =
      match (after_b2 k1, after_b2 k2) with
      | Some (`Upper c1), Some (`Lower c2) -> Some ((k1, c1), (k2, c2))
      | Some (`Lower c1), Some (`Upper c2) -> Some ((k2, c2), (k1, c1))
      | _ -> None
    in
    let* () = check (Z.equal lo (Z.succ lo_m1) && Z.leq lo hi) in
    let b3 = dst k_lo and e = dst j1 in
    let* j3 = single (outs b3) in
    let* () =
      check
        (only_entry b3 k_lo && String.equal (dst j3) e
        && String.equal (dst k_in) e)
    in
    let inner = [ b1; b2; b2e; b3 ] in
    let* () =
      check
        (List.length (List.dedup_and_sort ~compare:String.compare (x :: inner))
         = 5
        && (not (List.mem inner e ~equal:String.equal))
        && not (List.exists inner ~f:reserved))
    in
    let m = Z.(hi - lo + one) in
    (* B1, entered with X's state *)
    let* map1, assigned1 =
      exec_assignments (Map.Poly.empty, Set.Poly.empty) (cmd j1)
    in
    let* c, k, (a, b), m1 =
      Option.bind (Map.Poly.find map1 t) ~f:(remainder_form v)
    in
    let* () =
      check
        (Z.equal c lo && Z.equal k Z.one && Z.equal a Z.one && Z.equal m1 m
        && Z.equal (Z.erem Z.(b + lo) m) Z.zero
        && Z.geq Z.(hi + one + b) Z.zero)
    in
    (* B3, entered with B2's state *)
    let* map3, assigned3 = exec_assignments (map2, Set.Poly.empty) (cmd j3) in
    let* c', k', (a', b'), m3 =
      Option.bind (Map.Poly.find map3 t) ~f:(remainder_form v)
    in
    let* () =
      check
        (Z.equal c' hi && Z.equal k' Z.minus_one && Z.equal a' Z.minus_one
        && Z.equal m3 m
        && Z.equal (Z.erem Z.(b' - lo + one) m) Z.zero
        && Z.geq Z.(b' - lo + one) Z.zero)
    in
    (* the temporaries are dead outside the diamond *)
    let temps = Set.remove (Set.union assigned1 assigned3) t in
    let diamond = [ i1; i2; j1; j2; k1; k2; j3 ] in
    let* () =
      check
        ((not (Set.mem temps v))
        && List.for_all (List.range 0 n) ~f:(fun i ->
               List.mem diamond i ~equal:Int.equal
               || Set.are_disjoint temps (tvs_of_transition trs.(i))))
    in
    (* red(v) = ite(lo <= v <= hi, v, lo + ((v - lo) mod m)), the remainder
       Euclidean: in [lo, hi] for every v, and v itself on [lo, hi] *)
    let int = T_int.mk_int in
    let tv = Term.mk_var v T_int.SInt in
    let red =
      T_bool.ifte
        (Formula.and_of
           [
             Formula.mk_atom (T_int.mk_leq (int lo) tv);
             Formula.mk_atom (T_int.mk_leq tv (int hi));
           ])
        tv
        (T_int.mk_add (int lo)
           (T_int.mk_rem Value.Euclidean
              (T_int.mk_add tv (int (Z.neg lo)))
              (int m)))
    in
    Some (diamond, (x, Subst ((t, sort_t), red), e))
  in
  List.find_map (List.range 0 n) ~f:(fun i1 ->
      List.find_map (outs (src i1)) ~f:(fun i2 ->
          if i1 = i2 then None else try_pair i1 i2))

let fold_wrap_diamonds lts =
  let rec loop ((s, types, e, c, trans, b) as lts) count =
    match find_wrap_diamond lts with
    | None -> (lts, count)
    | Some (diamond, folded) ->
        let first = List.fold diamond ~init:Int.max_value ~f:Int.min in
        let trans =
          List.filter_mapi trans ~f:(fun i tr ->
              if i = first then Some folded
              else if List.mem diamond i ~equal:Int.equal then None
              else Some tr)
        in
        loop (s, types, e, c, trans, b) (count + 1)
  in
  let lts, count = loop lts 0 in
  if wrap_fold_trace then (
    Stdlib.prerr_endline (sprintf "[wrap-fold] folded %d" count);
    Stdlib.flush Stdlib.stderr);
  (lts, count)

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

(* [determined_widths lts]: the width in bits of each variable of [lts] whose
   width the system itself determines, for a system as the bit-vector
   grammar returns it, before [typeinf] (its width operators still carry
   their widths and no default width has been given).

   A variable's width is determined by a [TYPE x: bv(n)] line, by being the
   operand of [sign_extend(n, _, _)], [zero_extend(n, _, _)], [sbv2real(n, _)]
   or [ubv2real(n, _)] (width n), or by being assigned the result of one of
   the width operators ([sign_extend(n, m, _)] and [zero_extend(n, m, _)]
   give m bits, [extract(h, l, _)] gives h - l + 1); and widths are shared
   along the equalities of a well-sorted bit-vector program: an assignment
   [x := t] and a comparison [t1 op t2] give every variable that is [t], or
   an operand of [t]'s width-preserving arithmetic ([+], [-], [*], [/],
   [%], negation and the bit-vector logic and shift operators), the width of
   the others.  [extract(h, l, x)] says only that x has at least h + 1 bits,
   so it determines nothing of x; an array read or write, a conversion to the
   reals, a function call and every other operation pass no width between
   their operands and their result.

   Guarantees: x is in the result with width n exactly when x is connected
   to a width-n fact by those equalities and to no fact of another width (a
   variable connected to two widths is left out: the file is not a
   well-sorted bit-vector program there, and nothing is claimed of it).  A
   variable connected to no fact is left out, so a file with no width
   operator and no [TYPE] line gets the empty map, whatever the bit-vector
   reading's default width would be. *)
let determined_widths ((_, types, _, _, trans, _) : lts) =
  let parent = Hashtbl.Poly.create () in
  let rec find x =
    match Hashtbl.find parent x with
    | None -> x
    | Some y ->
        let r = find y in
        Hashtbl.set parent ~key:x ~data:r;
        r
  in
  let union x y =
    let rx = find x and ry = find y in
    if not (Stdlib.( = ) rx ry) then Hashtbl.set parent ~key:rx ~data:ry
  in
  let seen = Hash_set.Poly.create () in
  let facts = ref [] in
  let fact n x =
    Hash_set.add seen x;
    facts := (x, n) :: !facts
  in
  (* [scan t] = (the variables whose width is [t]'s, [t]'s width if a width
     operator fixes it); records the facts of the width operators inside [t] *)
  let rec scan t =
    match t with
    | Term.Var (x, _, _) ->
        Hash_set.add seen x;
        ([ x ], None)
    | Term.FunApp (T_bv.(BVSEXT (Some n, ext) | BVZEXT (Some n, ext)), [ a ], _)
      ->
        let vs, _ = scan a in
        List.iter vs ~f:(fact n);
        ([], Some (n + ext))
    | Term.FunApp (T_bv.BVEXTRACT (_, h, l), [ a ], _) ->
        ignore (scan a);
        ([], Some (h - l + 1))
    | Term.FunApp (T_irb.BVToInt (Some n, _), [ a ], _) ->
        let vs, _ = scan a in
        List.iter vs ~f:(fact n);
        ([], None)
    | Term.FunApp
        ( ( T_num.(NNeg _ | NAdd _ | NSub _ | NMul _ | NDiv _ | NRem _)
          | T_int.(Neg | Add | Sub | Mul | Div _ | Rem _)
          | T_bv.(
              ( BVNot _ | BVAnd _ | BVOr _ | BVXor _ | BVNand _ | BVNor _
              | BVXnor _ | BVNeg _ | BVAdd _ | BVSub _ | BVMul _ | BVDiv _
              | BVRem _ | BVSMod _ | BVSHL _ | BVLSHR _ | BVASHR _ )) ),
          args,
          _ ) ->
        List.fold args ~init:([], None) ~f:(fun (vs, w) a ->
            let vs', w' = scan a in
            (vs' @ vs, Option.first_some w w'))
    | Term.FunApp (_, args, _) ->
        List.iter args ~f:(fun a -> ignore (scan a));
        ([], None)
    | _ -> ([], None)
  in
  (* the terms in [classes] have one width *)
  let same classes =
    let all = List.concat_map classes ~f:fst in
    (match all with x :: rest -> List.iter rest ~f:(union x) | [] -> ());
    List.iter classes ~f:(fun (_, w) ->
        Option.iter w ~f:(fun n -> List.iter all ~f:(fact n)))
  in
  let rec command = function
    | Skip -> ()
    | Assume phi ->
        Formula.iter_atom phi ~f:(function
          | Atom.App (Predicate.Psym _, args, _) -> same (List.map args ~f:scan)
          | _ -> ())
    | Subst ((x, _), t) ->
        Hash_set.add seen x;
        same [ ([ x ], None); scan t ]
    | Seq (c1, c2) | Choice (c1, c2) ->
        command c1;
        command c2
  in
  List.iter types ~f:(function
    | x, T_bv.SBV (Some n) -> fact n x
    | _ -> ());
  List.iter trans ~f:(fun (_, c, _) -> command c);
  let class_width = Hashtbl.Poly.create () in
  List.iter !facts ~f:(fun (x, n) ->
      Hashtbl.update class_width (find x) ~f:(function
        | None -> Some n
        | Some (Some m) when m = n -> Some n
        | Some _ -> None));
  Hash_set.fold seen ~init:Map.Poly.empty ~f:(fun acc x ->
      match Hashtbl.find class_width (find x) with
      | Some (Some n) -> Map.Poly.set acc ~key:x ~data:n
      | _ -> acc)

(* [confine_draws widths lts]: [lts] with every assignment [x := nondet()] of
   an unsized draw to a variable of width n in [widths] made a draw of a
   signed n-bit value ([mk_nondet (Some (n, true))], whose range
   [-2^(n-1), 2^(n-1)) [range_of_nondet] adds wherever the draw is bound or
   eliminated).  For a system read over the integers, where a value of an
   n-bit variable is its signed representative: the range is exactly the n-bit
   values, so the draw keeps every value the program's variable can hold, of
   either C signedness, and no other.  Every other command is unchanged. *)
let confine_draws widths ((s, types, e, c, trans, b) : lts) : lts =
  let unsized x =
    let n = Ident.name_of_tvar x in
    String.is_prefix n ~prefix:nondet_prefix
    && not (String.mem n '_')
  in
  let rec command = function
    | Subst ((x, sort), Term.Var (nd, _, _)) as cmd when unsized nd -> (
        match Map.Poly.find widths x with
        | Some n when n >= 1 ->
            Subst
              ((x, sort), Term.mk_var (mk_nondet (Some (n, true))) T_int.SInt)
        | _ -> cmd)
    | Seq (c1, c2) -> Seq (command c1, command c2)
    | Choice (c1, c2) -> Choice (command c1, command c2)
    | cmd -> cmd
  in
  if Map.Poly.is_empty widths then (s, types, e, c, trans, b)
  else (s, types, e, c, List.map trans ~f:(fun (f, cm, t) -> (f, command cm, t)), b)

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

(* Syntactic equality for the terms passed to the shared continuation of a
   choice.  Sorts are compared by their structural keys because [SPoly]
   contains a [Set.Poly], whose comparator is a closure and therefore makes
   polymorphic equality raise.  Function symbols are extensible, so the
   conservative fallback says that an unsupported symbol differs instead of
   inventing an equality.  [info] is metadata and does not affect a term's
   meaning. *)
let rec equal_wp_choice_term t1 t2 =
  phys_equal t1 t2
  ||
  match (t1, t2) with
  | Term.Var (x1, s1, _), Term.Var (x2, s2, _) ->
      Ident.tvar_equal x1 x2 && equal_wp_choice_sort s1 s2
  | Term.FunApp (f1, a1, _), Term.FunApp (f2, a2, _) ->
      equal_wp_choice_fsym f1 f2 && List.equal equal_wp_choice_term a1 a2
  | ( Term.LetTerm (x1, s1, d1, b1, _),
      Term.LetTerm (x2, s2, d2, b2, _) ) ->
      Ident.tvar_equal x1 x2
      && equal_wp_choice_sort s1 s2
      && equal_wp_choice_term d1 d2
      && equal_wp_choice_term b1 b2
  | _ -> false

and equal_wp_choice_sort s1 s2 =
  phys_equal s1 s2
  ||
  try
    Sexp.equal
      (Datatype.structural_sort_key s1)
      (Datatype.structural_sort_key s2)
  with exn_ when not (Common.Timer.is_async exn_) ->
    (try Stdlib.( = ) s1 s2 with Invalid_argument _ -> false)

and equal_wp_choice_fsym f1 f2 =
  phys_equal f1 f2
  || try Stdlib.( = ) f1 f2 with Invalid_argument _ -> false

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

(* Whether [wp] of a choice first factors out the commands its alternatives
   share (on) or walks every alternative whole (off: [COAR_WP_FACTOR_CHOICE]
   set to [0], for checking that the two give equivalent preconditions); see
   [factor_choice]. *)
let wp_factor_choice =
  Atomic.make
    (match Sys.getenv "COAR_WP_FACTOR_CHOICE" with
    | Some v -> not (String.equal (String.strip v) "0")
    | None -> true)

(* [factor_choice c], for a choice [c], is [Some c'] with [c'] a command of
   the same meaning in which commands that several alternatives of [c] share
   physically occur once, or [None] when no two alternatives share their last
   or their first command.

   Why.  The contractions of [simplify] append one physical command to every
   edge entering a contracted vertex ([n_1]) and prepend one to every edge
   leaving it ([1_n]); merging parallel edges then puts these copies of one
   command into the alternatives of a choice, so the command is a DAG whose
   tree is far larger (a generated transition system: 9-12 thousand physical
   nodes, 640-710 thousand as a tree).  [wp] walks a command as a tree, and
   worse, the postcondition at a choice whose alternatives end in the same
   large command [d] is the small one after [d], so each alternative
   computes [wp d phi] again and the choice copies it once per alternative
   under that alternative's substitutions: a precondition of 85 million
   nodes where the same program written with the join kept had 0.2 million.
   Factored, [d] is walked once, and the choice before it sees [wp d phi]
   as its postcondition, which [wp_share_choice] can then keep shared.

   The rewrite.  The alternatives a_1 .. a_n of the choice tree (nested
   choices flattened), each read as its sequence of commands, are grouped by
   their last command (physical equality, in order of first appearance); a
   group of two or more with longest common suffix s and remainders r_i
   becomes [Seq (r_1 [] .. [] r_k, s)], an empty remainder being [Skip] and
   physically equal remainders kept once; the groups form the new choice.
   When no group has two members, the same is done with the first command
   and the longest common prefix, giving [Seq (p, r_1 [] .. [] r_k)].
   Exactness: with commands read as relations, [Choice] is union and [Seq]
   composition, so (r_1;s) U (r_2;s) = (r_1 U r_2);s, p;r_1 U p;r_2 =
   p;(r_1 U r_2), c U c = c, and union is associative and commutative; and
   [wp] satisfies the same equations up to equivalence (it is conjunctive:
   [wp p A /\ wp p B <=> wp p (A /\ B)], since every command's wp is a
   substitution, an implication or a universal binding of fresh nondet
   variables, and a choice's is the conjunction of its alternatives').  So
   the precondition is equivalent to the unfactored one; its form differs.

   Contract.  Assumes [c] is a [Choice].  Guarantees: [Some c'] only when
   some command is factored out, so [c'] has fewer command occurrences (as
   a tree) than [c] and repeated factoring terminates; [None] exactly when
   no two alternatives share their first or last command, which then holds
   of every choice built from a subset of the alternatives too (the
   recursive calls on a choice's own nested choices skip the test).
   Preserves the meaning of [c] (above).  Cost: one pass over the
   alternatives' top-level sequences, quadratic in the number of
   alternatives only through the grouping by physical equality. *)
let factor_choice c =
  let rec alts c acc =
    match c with Choice (c1, c2) -> alts c1 (alts c2 acc) | c -> c :: acc
  in
  let seqs = List.map (alts c []) ~f:(fun a -> (a, seq_list a [])) in
  (* groups of [items] by [key], in order of first appearance *)
  let group_by key items =
    List.fold items ~init:[] ~f:(fun groups ((_, cs) as item) ->
        let k = key cs in
        match
          List.find groups ~f:(fun (k', _) -> phys_equal k k')
        with
        | Some _ ->
            List.map groups ~f:(fun ((k', members) as g) ->
                if phys_equal k k' then (k', item :: members) else g)
        | None -> (k, [ item ]) :: groups)
    |> List.rev_map ~f:(fun (_, members) -> List.rev members)
  in
  (* longest common prefix of command lists, by physical equality *)
  let rec common_prefix = function
    | [] -> []
    | l :: ls -> (
        match l with
        | [] -> []
        | c :: _ ->
            if
              List.for_all ls ~f:(function
                | c' :: _ -> phys_equal c c'
                | [] -> false)
            then c :: common_prefix (List.map (l :: ls) ~f:List.tl_exn)
            else [])
  in
  let dedup cs =
    List.fold cs ~init:[] ~f:(fun acc c ->
        if List.mem acc c ~equal:phys_equal then acc else c :: acc)
    |> List.rev
  in
  let factor ~suffix =
    let key cs = if suffix then List.last_exn cs else List.hd_exn cs in
    let groups = group_by key seqs in
    if List.for_all groups ~f:(fun g -> List.length g < 2) then None
    else
      Some
        (choice
        @@ List.map groups ~f:(function
             | [ (a, _) ] -> a
             | members ->
                 let lists =
                   List.map members ~f:(fun (_, cs) ->
                       if suffix then List.rev cs else cs)
                 in
                 let shared = common_prefix lists in
                 let n = List.length shared in
                 let rests =
                   dedup
                   @@ List.map lists ~f:(fun cs ->
                       let rest = List.drop cs n in
                       seq (if suffix then List.rev rest else rest))
                 in
                 let rest = choice rests in
                 if suffix then seq [ rest; seq (List.rev shared) ]
                 else seq [ seq shared; rest ]))
  in
  match factor ~suffix:true with
  | Some c' -> Some c'
  | None -> factor ~suffix:false

(* [wp c phi] is the weakest precondition of [c] for [phi].  [no_factor]
   skips [factor_choice] at [c] itself; it is set only on the alternatives of a
   choice that [factor_choice] has just found nothing to factor in, where it
   cannot find anything either (see its contract). *)
let rec wp ?(post_clean = false) ?(no_factor = false) c phi =
  if print_log then
    print_endline
    @@ sprintf "command:\n%spost: %s\n" (str_of_command c) (Formula.str_of phi);
  let factored =
    match c with
    | Choice _ when (not no_factor) && Atomic.get wp_factor_choice ->
        factor_choice c
    | _ -> None
  in
  let phi =
    match (factored, c) with
    | Some c', _ -> wp ~post_clean c' phi
    | None, c ->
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
          (Formula.implies_of (wp ~post_clean ~no_factor:true c1 phi))
          (Formula.implies_of (wp ~post_clean ~no_factor:true c2 phi))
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
         (Formula.implies_of (wp ~post_clean ~no_factor:true c1 k))
         (Formula.implies_of (wp ~post_clean ~no_factor:true c2 k)))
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
                    equal_wp_choice_term (List.nth_exn args j) t0)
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

let finite_control_split ?(dag_walk = false) ~print ~start cfa =
  let edges = G.fold_edges_e List.cons cfa [] in
  (* The edge commands are DAGs: the contractions put one physical command
     into several alternatives and sequences (see [factor_choice]), so a walk
     as a tree visits a shared command once per path to it.  On a generated
     transition system (an SV-COMP reachability program converted for
     termination) the assignment list so collected passed 3.9 GB, where the
     commands themselves held a few MB, and the run reached a 6 GB cap
     before the split.  Both collectors below are read only as sets (which
     variables are assigned, to what, and which variables a guard reads:
     [Set.of_list], [List.for_all] and folds that add to a set until a
     fixpoint), so with [dag_walk] each physical compound command is walked
     once over all edges: the same sets, without the copies, hence the same
     [fc], the same split and the same result. *)
  let seen = Stdlib.Hashtbl.create 1024 in
  (* the number of revisits of a shared command the walk skipped: printed
     once with [dag_walk] in the verbose trace, so a run shows whether the
     option acted on it *)
  let skipped = ref 0 in
  let first_visit c =
    (not dag_walk)
    ||
    match c with
    | Seq _ | Choice _ ->
        let h = Stdlib.Hashtbl.hash_param 30 100 c in
        if List.exists (Stdlib.Hashtbl.find_all seen h) ~f:(phys_equal c) then (
          incr skipped;
          false)
        else (
          Stdlib.Hashtbl.add seen h c;
          true)
    | _ -> true
  in
  let rec substs acc c =
    if not (first_visit c) then acc
    else
      match c with
      | Skip | Assume _ -> acc
      | Subst ((x, s), t) -> (x, s, t) :: acc
      | Seq (c1, c2) | Choice (c1, c2) -> substs (substs acc c1) c2
  in
  let rec guard_vars acc c =
    if not (first_visit c) then acc
    else
      match c with
      | Assume phi -> Set.union acc (Formula.tvs_of phi)
      | Skip | Subst _ -> acc
      | Seq (c1, c2) | Choice (c1, c2) -> guard_vars (guard_vars acc c1) c2
  in
  let assigns = List.concat_map edges ~f:(fun (_, c, _) -> substs [] c) in
  Stdlib.Hashtbl.reset seen;
  let guarded =
    List.fold edges ~init:Set.Poly.empty ~f:(fun acc (_, c, _) ->
        guard_vars acc c)
  in
  if dag_walk then
    print
    @@ lazy
         (sprintf "finite-control split: dag walk skipped %d shared visits"
            !skipped);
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
      (* [spec rho c] is a function of [c] and [rho] alone (it reads no
         other state but [work], which only decides whether to give up), and
         [c] is a DAG whose shared subcommands the contractions put into
         several alternatives and sequences (see [factor_choice]); walked as a
         tree, the specialisation of a generated transition system took
         19-34 s and ended without a split.  So a compound command's result is
         memoised by the physical command and the valuation, together with
         the work it added; a hit adds that work again and gives up where the
         recomputation would have.  Since [work] only grows, the recomputation
         crosses the bound exactly when the sum does, and every other way of
         giving up (a group too large, an unknown read, an unsupported
         assignment) would have ended the first computation, which then left
         no entry.  So the split, its abandonment and every specialised
         command are those of the unmemoised walk; the commands are shared
         where they were copies. *)
      let memo = Stdlib.Hashtbl.create 1024 in
      let rec spec rho c =
        match c with
        | Seq _ | Choice _ -> (
            let k = key rho in
            let h = Stdlib.Hashtbl.hash_param 30 100 (c, k) in
            match
              List.find (Stdlib.Hashtbl.find_all memo h) ~f:(fun (c', k', _, _) ->
                  phys_equal c c' && Stdlib.( = ) k k')
            with
            | Some (_, _, res, delta) ->
                work := !work + delta;
                if !work > finite_control_max_work then
                  raise Finite_control_abort;
                res
            | None ->
                let before = !work in
                let res = spec_compound rho c in
                Stdlib.Hashtbl.add memo h (c, k, res, !work - before);
                res)
        | _ -> spec_compound rho c
      and spec_compound rho = function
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
    ?(finite_control_dag_walk = false) ((s, types, e, c, trans, b) as lts) =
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
          match
            finite_control_split ~dag_walk:finite_control_dag_walk ~print
              ~start:s cfa
          with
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

(* [scc_restriction ?entry lts]: the restriction of [lts] to the nontrivial
   strongly connected components of its control graph (a component of two or
   more locations, or one location with a transition to itself): the
   transitions of [lts] whose two ends lie in one such component, a fresh
   start location, and the transitions out of it that [entry] chooses; no
   error, cut-point or Buechi location, and [lts]'s variables, unconstrained
   at the fresh start as at any start.  No transition of the result joins two
   components, so a run of it never leaves the component it entered.
   - [Every_location] (the default): a [Skip] transition to every location of
     every component, so a component is entered anywhere in any state.
   - [Entry_edges]: for every entry edge [(f, c, l)] of a component (an edge
     of [lts] from a location outside the component to [l] inside it) the
     transition [assume(A(f)); c] to [l], where [A] is [entry_abstraction lts];
     and a [Skip] transition to the start location when it lies in a
     component.  When [lts] states no start location this falls back to
     [Every_location].
   [None] when the result would have no transition out of its fresh start:
   [lts] has no component, or ([Entry_edges]) no component is entered and the
   start location lies in none.

   The termination fact this serves, for an [lts] that names no error
   location (the termination encoding gives an error location a self-loop
   that is not among the transitions): if the restriction terminates (no
   infinite run), so does [lts], and [None] means that [lts] terminates.  An
   infinite run of [lts] passes from one component to another only along the
   acyclic graph of components, so it changes component finitely often and
   from some step on stays in one component C, which is nontrivial since the
   run takes infinitely many steps in it.  With [Every_location] that suffix,
   from its first location in its state there, is an infinite run of the
   restriction.  With [Entry_edges] take the first step at which the run is in
   C for good: either it is the start (in C, reached by the [Skip]
   transition), or the step before it took an entry edge [(f, c, l)] of C
   from a state reachable at [f], which satisfies [A(f)] since [A] is an
   entry abstraction; so the restriction takes that same edge from that same
   state and then follows the run.  A component no run enters contributes no
   transition, and a run of [lts] that enters none ends.  The converse fails
   in both modes ([A] and every-location entry admit states [lts] may never
   reach), so this decides only [YES].  Every run of the [Entry_edges]
   restriction is, after its first step, a run of the [Every_location] one,
   so the former terminates whenever the latter does: it asks a weaker
   question, which the solver may still answer in a different time. *)
type scc_entry = Every_location | Entry_edges [@@deriving yojson]

module SCC = Components.Make (G)

(* [entry_abstraction lts]: a map from locations of [lts] to formulas [A(f)]
   such that every state reachable at [f] (the last state of a finite run of
   [lts] from its start location, in any state, that ends at [f]) satisfies
   [A(f)]; a location absent from the map has [A(f) = true].  The guard and
   constant abstraction: [A(f)] is a conjunction of atoms taken from [lts]'s
   own commands (the conjuncts of an [Assume], and [x = t] for an assignment
   [x := t] whose [t] mentions neither [x] nor a nondeterministic value),
   computed in one forward pass over the locations that lie on no cycle of
   the control graph, in a topological order of them:
   - [A(f) = true] at the start location, at every location on a cycle (a
     state leaving a component is not tracked), and at a location with no
     incoming transition;
   - otherwise [A(f)] is the set of atoms common to [post c (A g)] over every
     incoming transition [(g, c, f)], where [post] over-approximates the
     strongest postcondition: [Skip] keeps the set, [Assume phi] adds [phi]'s
     conjuncts, [x := t] drops every atom that mentions [x] and then adds
     [x = t] under the condition above, [Seq] composes, and [Choice]
     intersects its two sides.
   Sound because each case of [post] holds of every post-state of a pre-state
   satisfying its input (an atom is dropped, a conjunct of an executed
   assumption holds after it, and after [x := t] with [x] not in [t] the
   equation holds while the kept atoms do not mention [x]), the intersection
   holds of every incoming edge's post-states, and every predecessor of a
   location off every cycle comes earlier in the order or lies on a cycle,
   where [true] holds.  An atom that mentions a nondeterministic value is
   never kept: that value is chosen afresh at each execution, so it says
   nothing of the state.  Two atoms are one when they are structurally equal;
   a comparison that cannot decide counts them as different, which only drops
   an atom.  No solver call, no time limit; linear in the transitions times
   the size of the atom sets.  The result is deterministic: atoms are kept in
   the order of their printed form. *)
let entry_abstraction ((start, _, _, _, trans, _) : lts) :
    (string, Formula.t) Hashtbl.t =
  let mentions_nondet vars =
    Set.exists vars ~f:(fun x ->
        String.is_prefix (Ident.name_of_tvar x) ~prefix:nondet_prefix)
  in
  (* an atom set: the atoms by their printed form; two atoms of one set that
     print alike keep one of them, which only drops an atom *)
  let same phi1 phi2 =
    phys_equal phi1 phi2
    || try Stdlib.( = ) phi1 phi2 with Invalid_argument _ -> false
  in
  let add atoms phi =
    if mentions_nondet (Formula.tvs_of phi) then atoms
    else Map.set atoms ~key:(Formula.str_of phi) ~data:phi
  in
  let inter a1 a2 =
    Map.filteri a1 ~f:(fun ~key ~data ->
        match Map.find a2 key with Some phi -> same data phi | None -> false)
  in
  let rec post atoms = function
    | Skip -> atoms
    | Assume phi -> List.fold (Formula.conjuncts_list_of phi) ~init:atoms ~f:add
    | Subst ((x, s), t) ->
        let atoms =
          Map.filter atoms ~f:(fun phi ->
              not (Set.mem (Formula.tvs_of phi) x))
        in
        let tvs = Term.tvs_of t in
        if Set.mem tvs x || mentions_nondet tvs then atoms
        else add atoms (Formula.eq (Term.mk_var x s) t)
    | Seq (c1, c2) -> post (post atoms c1) c2
    | Choice (c1, c2) -> inter (post atoms c1) (post atoms c2)
  in
  let g = graph_of trans in
  let on_cycle = Hash_set.create (module String) in
  SCC.scc_list g
  |> List.iter ~f:(function
       | [ v ] ->
           if not (List.is_empty (G.find_all_edges g v v)) then
             Hash_set.add on_cycle v
       | comp -> List.iter comp ~f:(Hash_set.add on_cycle));
  let fixed v =
    Hash_set.mem on_cycle v
    || match start with Some s -> String.equal s v | None -> true
  in
  (* Kahn's order over the locations that are not fixed at [true]: they lie
     on no cycle, so the transitions among them form an acyclic graph *)
  let pending = Hashtbl.create (module String) in
  G.iter_vertex
    (fun v ->
      if not (fixed v) then
        Hashtbl.set pending ~key:v
          ~data:
            (G.fold_pred (fun u n -> if fixed u then n else n + 1) g v 0))
    g;
  let ready =
    Hashtbl.fold pending ~init:[] ~f:(fun ~key ~data acc ->
        if data = 0 then key :: acc else acc)
    |> List.sort ~compare:String.compare
    |> Queue.of_list
  in
  let atoms_at = Hashtbl.create (module String) in
  let at v =
    Option.value ~default:String.Map.empty (Hashtbl.find atoms_at v)
  in
  while not (Queue.is_empty ready) do
    let v = Queue.dequeue_exn ready in
    let incoming =
      G.fold_pred_e (fun (u, c, _) acc -> post (at u) c :: acc) g v []
    in
    (match incoming with
    | [] -> ()
    | a :: rest -> Hashtbl.set atoms_at ~key:v ~data:(List.fold rest ~init:a ~f:inter));
    G.iter_succ
      (fun w ->
        Hashtbl.change pending w ~f:(function
          | Some n ->
              if n = 1 then Queue.enqueue ready w;
              Some (n - 1)
          | None -> None))
      g v
  done;
  let res = Hashtbl.create (module String) in
  Hashtbl.iteri atoms_at ~f:(fun ~key ~data ->
      if not (Map.is_empty data) then
        Hashtbl.set res ~key ~data:(Formula.and_of (Map.data data)));
  res

let scc_restriction ?(entry = Every_location)
    ((start, types, _e, _c, trans, _b) : lts) : lts option =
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
    let entry_loc = fresh 0 in
    let inside =
      List.filter trans ~f:(fun (f, _, t) ->
          match (Hashtbl.find comp_of f, Hashtbl.find comp_of t) with
          | Some i, Some j -> i = j
          | _ -> false)
    in
    let entries =
      match (entry, start) with
      | Every_location, _ | Entry_edges, None ->
          Hashtbl.keys comp_of
          |> List.sort ~compare:String.compare
          |> List.map ~f:(fun v -> (entry_loc, Skip, v))
      | Entry_edges, Some start ->
          let abs = entry_abstraction (Some start, types, None, None, trans, None) in
          let from_start =
            if Hashtbl.mem comp_of start then [ (entry_loc, Skip, start) ]
            else []
          in
          from_start
          @ List.filter_map trans ~f:(fun (f, c, l) ->
                match Hashtbl.find comp_of l with
                | None -> None
                | Some j -> (
                    match Hashtbl.find comp_of f with
                    | Some i when i = j -> None
                    | _ -> (
                        match Hashtbl.find abs f with
                        | None -> Some (entry_loc, c, l)
                        | Some a -> Some (entry_loc, seq [ Assume a; c ], l))))
    in
    if List.is_empty entries then None
    else Some (Some entry_loc, types, None, None, entries @ inside, None)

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

(* [scalarize_arrays ~print lts]: [lts] with every array-sorted variable whose
   cells are named only by constants replaced by one scalar variable per cell
   it names, and the names of the arrays replaced (with their cell counts).

   The constants are found by a forward constant propagation over the control
   graph: at the start location every variable is unknown (a run starts in any
   state); an assignment [x := t] makes [x] the value of [t] when every
   variable of [t] holds a known value at that point and [t] is built of
   numerals, bit-vector numerals and the operations of [value_of] alone, and
   unknown otherwise; at a location the facts of its incoming transitions are
   met (kept only where all agree).  A location no run reaches from the start
   keeps no fact.  A fact holds in every reachable state at its point.

   An array variable [m] (index sort [si], element sort [se]) is replaced when
   every occurrence of it is one of
   - [m := n] with [n] a nondeterministic value ([#nondet...]),
   - [m := m],
   - [m := const_array(e)] with [m] not in [e],
   - [m := store_array(m, k, e)] with [k] of known value at that point,
   - [select_array(m, k)] with [k] of known value at that point, outside every
     binder (a quantifier, a [let], an array lambda, an embedded formula);
   it then becomes the variables [m_cell<k>] for the set [K] of values its
   indices take: [m := n] becomes [m_k := n_k] with a fresh nondeterministic
   [n_k] per cell, [m := const_array(e)] becomes [m_k := e] per cell,
   [m := store_array(m, k, e)] becomes [m_k := e], and [select_array(m, k)]
   becomes [m_k].  Any other occurrence leaves [m] as it is.

   Exactness (a theorem, not a measurement): map a state of [lts] to the state
   of the result that keeps every other variable and reads [m_k] as [m[k]] for
   [k] in [K].  Two distinct values name two distinct cells and equal values
   one cell, every read and write of [m] goes to a cell of [K] whose index the
   facts fix in every reachable state, and [m] is never read whole, so on
   reachable states the map commutes with every transition (an assignment to a
   cell outside [K] is never observed, and none happens).  The map is onto the
   initial states (both sides start anywhere at the start location) and keeps
   the locations, so it is a functional bisimulation between the reachable
   parts: termination, non-termination, reachability of the error location
   and the Buechi conditions on locations are answered alike.  A property
   naming the array variable itself is not of this form, so the callers apply
   this only to questions about locations.

   Why: a T2 program written from LLVM keeps a C local's memory as an array
   indexed by an allocation counter (the converter's memory model); left as
   an array, the state carries an array-sorted variable and the synthesis of
   ranking functions and invariants goes through the array machinery, where
   the same program with its cells as integers is solved at once. *)
let scalarize_arrays ~print
    (((start, types, error, cutpoint, trans, buchi) as lts) : lts) :
    lts * (string * int) list =
  let key_of_value = function
    | Value.Int i -> Some ("i" ^ Z.to_string i)
    | Value.BV (Some w, i) when w > 0 ->
        Some (sprintf "b%d_%s" w (Z.to_string (Z.erem i (Z.shift_left Z.one w))))
    | _ -> None
  in
  let norm = function
    | Value.BV (Some w, i) when w > 0 ->
        Some (Value.BV (Some w, Z.erem i (Z.shift_left Z.one w)))
    | Value.Int _ as v -> Some v
    | _ -> None
  in
  let literal = function
    | Value.Int i -> T_int.mk_int i
    | Value.BV (size, i) -> T_bv.mk_bvnum ~size i
    | _ -> assert false
  in
  (* the value of [t] when [env] fixes every variable in it: only numerals and
     the total operations below are folded; division and remainder are not,
     since their value at a zero divisor is the frontend's reading, not a
     constant *)
  let rec value_of env t =
    match t with
    | Term.Var (x, _, _) -> Map.Poly.find env x
    | Term.FunApp (T_int.Int i, [], _) -> Some (Value.Int i)
    | Term.FunApp (T_bv.BVNum (Some w, i), [], _) -> norm (Value.BV (Some w, i))
    | Term.FunApp
        ( (( T_int.Neg | T_int.Nop | T_int.Add | T_int.Sub | T_int.Mul
           | T_bv.BVNeg _ | T_bv.BVAdd _ | T_bv.BVSub _ | T_bv.BVMul _
           | T_bv.BVSEXT _ | T_bv.BVZEXT _ | T_bv.BVEXTRACT _
           | T_irb.IntToBV _ | T_irb.BVToInt _ ) as fsym),
          args,
          info ) -> (
        match Option.all (List.map args ~f:(value_of env)) with
        | None -> None
        | Some vs -> (
            match
              Evaluator.eval_term
                (Term.mk_fsym_app ~info fsym (List.map vs ~f:literal))
            with
            | v -> norm v
            | exception exn_ when not (Common.Timer.is_async exn_) -> None))
    | _ -> None
  in
  let same v1 v2 =
    match (key_of_value v1, key_of_value v2) with
    | Some k1, Some k2 -> String.(k1 = k2)
    | _ -> false
  in
  let meet e1 e2 =
    Map.Poly.merge e1 e2 ~f:(fun ~key:_ -> function
      | `Both (v1, v2) when same v1 v2 -> Some v1
      | _ -> None)
  in
  let rec exec env = function
    | Skip | Assume _ -> env
    | Subst ((x, _), t) -> (
        match value_of env t with
        | Some v -> Map.Poly.set env ~key:x ~data:v
        | None -> Map.Poly.remove env x)
    | Seq (c1, c2) -> exec (exec env c1) c2
    | Choice (c1, c2) -> meet (exec env c1) (exec env c2)
  in
  (* the array-sorted state variables; a nondeterministic value ([#nondet...])
     is not one: it is fresh at each step, read only through the variable it
     is assigned to, and absent from [types], so counting it would make the
     report name an array on almost every input while the result is the input
     itself *)
  let arrays =
    Set.fold (term_sort_env_of lts) ~init:Map.Poly.empty ~f:(fun acc (x, s) ->
        match s with
        | T_array.SArray (_, se)
          when not
                 (String.is_prefix (Ident.name_of_tvar x) ~prefix:nondet_prefix)
          ->
            Map.Poly.set acc ~key:x ~data:se
        | _ -> acc)
  in
  match start with
  | None -> (lts, [])
  | Some _ when Map.Poly.is_empty arrays -> (lts, [])
  | Some s ->
      (* the facts at each location, by a worklist from the start *)
      let facts = Hashtbl.Poly.create () in
      let outgoing = Hashtbl.Poly.create () in
      List.iter trans ~f:(fun ((f, _, _) as tr) ->
          Hashtbl.Poly.add_multi outgoing ~key:f ~data:tr);
      Hashtbl.Poly.set facts ~key:s ~data:Map.Poly.empty;
      let queue = Queue.of_list [ s ] in
      while not (Queue.is_empty queue) do
        let l = Queue.dequeue_exn queue in
        let env = Hashtbl.Poly.find_exn facts l in
        List.iter (Hashtbl.Poly.find_multi outgoing l) ~f:(fun (_, c, d) ->
            let out = exec env c in
            match Hashtbl.Poly.find facts d with
            | None ->
                Hashtbl.Poly.set facts ~key:d ~data:out;
                Queue.enqueue queue d
            | Some old ->
                let m = meet old out in
                if Map.Poly.length m < Map.Poly.length old then (
                  Hashtbl.Poly.set facts ~key:d ~data:m;
                  Queue.enqueue queue d))
      done;
      (* the side condition, array by array: [bad] the arrays it fails for,
         [cells] the index values each array is read or written at *)
      let bad = Hash_set.Poly.create () in
      let cells = Hashtbl.Poly.create () in
      let is_array x = Map.Poly.mem arrays x in
      let mark_all tvs = Set.iter tvs ~f:(fun x -> if is_array x then Hash_set.add bad x) in
      let record env m k =
        match Option.bind (value_of env k) ~f:key_of_value with
        | Some key -> Hashtbl.Poly.update cells m ~f:(function
            | None -> String.Set.singleton key
            | Some ks -> Set.add ks key)
        | None -> Hash_set.add bad m
      in
      let rec scan_term env = function
        | Term.Var (x, _, _) -> if is_array x then Hash_set.add bad x
        | Term.FunApp (T_array.ASelect _, [ Term.Var (m, _, _); k ], _)
          when is_array m ->
            record env m k;
            scan_term env k
        | Term.FunApp ((T_array.ALambda _ | T_bool.Formula _), _, _) as t ->
            mark_all (Term.tvs_of t)
        | Term.FunApp (_, args, _) -> List.iter args ~f:(scan_term env)
        | Term.LetTerm _ as t -> mark_all (Term.tvs_of t)
      in
      let rec scan_formula env = function
        | Formula.Atom (Atom.App (_, args, _), _) ->
            List.iter args ~f:(scan_term env)
        | Formula.Atom _ -> ()
        | Formula.UnaryOp (_, phi, _) -> scan_formula env phi
        | Formula.BinaryOp (_, phi1, phi2, _) ->
            scan_formula env phi1;
            scan_formula env phi2
        | (Formula.Bind _ | Formula.LetRec _ | Formula.LetFormula _) as phi ->
            mark_all (Formula.tvs_of phi)
      in
      let is_nondet x =
        String.is_prefix (Ident.name_of_tvar x) ~prefix:nondet_prefix
      in
      let rec scan env = function
        | Skip -> env
        | Assume phi ->
            scan_formula env phi;
            env
        | Subst ((x, _), t) as c ->
            (if is_array x then (
               match t with
               | Term.Var (n, _, _) when is_nondet n || Stdlib.(n = x) -> ()
               | Term.FunApp (T_array.AConst _, [ e ], _) ->
                   if Set.mem (Term.tvs_of e) x then Hash_set.add bad x;
                   scan_term env e
               | Term.FunApp (T_array.AStore _, [ Term.Var (m, _, _); k; e ], _)
                 when Stdlib.(m = x) ->
                   record env x k;
                   scan_term env k;
                   scan_term env e
               | _ ->
                   Hash_set.add bad x;
                   scan_term env t)
             else scan_term env t);
            exec env c
        | Seq (c1, c2) -> scan (scan env c1) c2
        | Choice (c1, c2) -> meet (scan env c1) (scan env c2)
      in
      let env_at l = Option.value (Hashtbl.Poly.find facts l) ~default:Map.Poly.empty in
      List.iter trans ~f:(fun (f, c, _) -> ignore (scan (env_at f) c));
      let good =
        Map.Poly.filter_keys arrays ~f:(fun m -> not (Hash_set.mem bad m))
      in
      if Map.Poly.is_empty good then (lts, [])
      else
        let taken =
          Hash_set.Poly.of_list
            (List.map ~f:Ident.name_of_tvar (Set.to_list (tvs_of lts)))
        in
        let fresh base =
          let rec go name =
            if Hash_set.mem taken name then go (name ^ "_") else (
              Hash_set.add taken name;
              name)
          in
          go base
        in
        (* the cell variable of each (array, index key) *)
        let cell_vars =
          Map.Poly.mapi good ~f:(fun ~key:m ~data:_ ->
              Set.fold
                (Option.value (Hashtbl.Poly.find cells m) ~default:String.Set.empty)
                ~init:String.Map.empty ~f:(fun acc key ->
                  let suffix =
                    String.map key ~f:(function '-' -> 'm' | c -> c)
                  in
                  Map.set acc ~key
                    ~data:(Ident.Tvar (fresh (Ident.name_of_tvar m ^ "_cell" ^ suffix)))))
        in
        let cell_var env m k =
          let key =
            Option.value_exn (Option.bind (value_of env k) ~f:key_of_value)
          in
          Map.find_exn (Map.Poly.find_exn cell_vars m) key
        in
        let cell env m k = Term.mk_var (cell_var env m k) (Map.Poly.find_exn good m) in
        let rw_term env =
          Term.map_term_no_binders ~f:(function
            | Term.FunApp (T_array.ASelect _, [ Term.Var (m, _, _); k ], _)
              when Map.Poly.mem good m ->
                cell env m k
            | t -> t)
        in
        let rw_formula env =
          Formula.map_term_no_binders ~f:(function
            | Term.FunApp (T_array.ASelect _, [ Term.Var (m, _, _); k ], _)
              when Map.Poly.mem good m ->
                cell env m k
            | t -> t)
        in
        let all_cells m = Map.data (Map.Poly.find_exn cell_vars m) in
        let rec rw env = function
          | Skip -> (env, Skip)
          | Assume phi -> (env, Assume (rw_formula env phi))
          | Subst ((x, s), t) as c ->
              let c' =
                match Map.Poly.find good x with
                | None -> Subst ((x, s), rw_term env t)
                | Some se -> (
                    match t with
                    | Term.Var (n, _, _) when Stdlib.(n = x) -> Skip
                    | Term.Var _ ->
                        seq
                          (List.map (all_cells x) ~f:(fun y ->
                               Subst ((y, se), Term.mk_var (mk_nondet None) se)))
                    | Term.FunApp (T_array.AConst _, [ e ], _) ->
                        let e = rw_term env e in
                        seq (List.map (all_cells x) ~f:(fun y -> Subst ((y, se), e)))
                    | Term.FunApp (T_array.AStore _, [ _; k; e ], _) ->
                        Subst ((cell_var env x k, se), rw_term env e)
                    | _ -> assert false)
              in
              (exec env c, c')
          | Seq (c1, c2) ->
              let env, c1 = rw env c1 in
              let env, c2 = rw env c2 in
              (env, Seq (c1, c2))
          | Choice (c1, c2) ->
              let env1, c1 = rw env c1 in
              let env2, c2 = rw env c2 in
              (meet env1 env2, Choice (c1, c2))
        in
        let trans =
          List.map trans ~f:(fun (f, c, d) -> (f, snd (rw (env_at f) c), d))
        in
        let types =
          List.concat_map types ~f:(fun (x, s) ->
              match Map.Poly.find good x with
              | None -> [ (x, s) ]
              | Some se -> List.map (all_cells x) ~f:(fun y -> (y, se)))
        in
        let report =
          List.map (Map.Poly.to_alist good) ~f:(fun (m, _) ->
              (Ident.name_of_tvar m, List.length (all_cells m)))
        in
        print
        @@ lazy
             (sprintf "scalarized arrays: %s"
                (String.concat_map_list ~sep:", " report ~f:(fun (m, n) ->
                     sprintf "%s (%d cells)" m n)));
        ((start, types, error, cutpoint, trans, buchi), report)

(* What [relax_range_guards] took out of a system's assumptions. *)
type range_relaxation = {
  operation_guards : int;
      (** pairs [e >= -2^(w-1)], [e < 2^(w-1)] on a term [e] that applies an
          arithmetic operation: a signed operation that must not overflow *)
  value_ranges : int;
      (** with [~values], other range assumptions: a pair on a variable or a
          memory cell, a lone bound at a type's extreme, a disjunction whose
          one disjunct is such a pair *)
  typed_draws : int;
      (** with [~values], sized nondeterministic values ([nondet_int ()] and
          its siblings) read as unsized ones *)
}

(* [relax_range_guards ~values lts]: [lts] with machine-range assumptions
   taken out, and what was taken out; [None] when nothing was.

   Always taken out: every operation guard, a pair of conjuncts of one
   [Assume], [e >= -2^(w-1)] and [e < 2^(w-1)] for one term [e] that applies
   an arithmetic operation ([+], [-], [*], negation, division, remainder) and
   one width [w] of 8, 16, 32, 64 or 128 (either side may be written the
   other way round, [-2^(w-1) <= e], [2^(w-1) > e]): the form a C-to-T2
   translator writes, under mathematical integers, for "this signed
   operation does not overflow" (llvm2lts with signed overflow stopping the
   execution).

   With [~values], also the ranges a translator states of a typed value,
   which bound the value rather than guard an operation:
   - a sized nondeterministic value of integer sort (a variable
     [#nondetN_<bits>_<s|u>], whose range [wp] adds when it binds it) is
     renamed to the unsized [#nondetN], whose value is any integer;
   - a pair of conjuncts of one [Assume], [e >= lo] and [e < hi] (or
     [e <= hi - 1], [e > lo - 1], either side the other way round), for any
     term [e], [lo] one of [-2^(w-1)] and [0], [hi] one of [2^(w-1)] and
     [2^w] (the signed, unsigned and mixed ranges a translator writes of a
     variable or a memory cell whose signedness it does not know);
   - a lone bound [e < hi] or [e >= -2^(w-1)] (in any of those spellings,
     [e <= 2147483647] included) whose complement no [Assume] of [lts] states
     -- a bound whose complement is assumed elsewhere is a branch of the
     program ([if (c <= 127)]), not a fact about the machine, and is kept;
   - a conjunct that is a disjunction one of whose disjuncts consists of
     such pairs only ([drawn[i] == 0 || (t >= -2^31 && t < 2^31)]: a memory
     cell read is in range when it was drawn).
   The other conjuncts of an [Assume] stay, in their order; an [Assume] left
   with none becomes [Skip].  Every other component of [lts] is unchanged, and
   so is every other command, divisions' guards included.

   What it guarantees, for the termination question only: the result has the
   same locations, variables and transitions, each command differing only in
   assumptions it no longer makes and in draws whose values are no longer
   bounded, so each transition relates at least the states it related
   before, and every run of [lts] is a run of the result (an error location
   included).  Hence if the result terminates (no infinite run), so does
   [lts]; the converse fails -- a range can be what makes a loop finite, a
   counter that cannot pass the type's maximum --, so only a [YES] of the
   result is one of [lts], and a [NO] of the result says nothing about
   [lts].  Why it exists: each range adds a constant near 2^(w-1) to every
   question a template synthesis asks, and the counterexamples move to the
   ranges' boundaries; a solver can answer the result where it does not
   answer [lts] in time, although no range is needed by the runs that
   matter.  The value ranges are taken out only with [~values] because a
   value left unbounded can also make the relaxed system harder, which costs
   the copy's time and nothing else.

   Shape only: a range is recognised by its constants, never by where it came
   from, and nothing is decided about whether it is implied.  Assumes [lts]
   has been read and typed ([typeinf]): the constants are integer numerals,
   of either numeral symbol, and a sized nondeterministic value read over the
   integers has the sort [Int] (under the bit-vector reading its sort is a
   bit-vector and it is left alone). *)
let relax_range_guards ~values
    ((start, types, error, cutpoint, trans, buchi) : lts) :
    (lts * range_relaxation) option =
  let rec int_of = function
    | Term.FunApp (T_int.Int z, [], _) -> Some z
    | Term.FunApp (T_num.Value (n, _), [], _) -> (
        try Some (Z.of_string n)
        with exn_ when not (Common.Timer.is_async exn_) -> None)
    | Term.FunApp ((T_int.Neg | T_num.NNeg _), [ a ], _) ->
        Option.map (int_of a) ~f:Z.neg
    | _ -> None
  in
  let widths = [ 8; 16; 32; 64; 128 ] in
  let pow2 k = Z.shift_left Z.one k in
  (* the width [w] with [c = -2^(w-1)] ([~neg]) or [c = 2^(w-1)] *)
  let signed_width c ~neg =
    List.find widths ~f:(fun w ->
        let h = pow2 (w - 1) in
        Z.equal c (if neg then Z.neg h else h))
  in
  let is_operation = function
    | Term.FunApp
        ( ( T_int.Add | T_int.Sub | T_int.Mul | T_int.Neg | T_int.Div _
          | T_int.Rem _ | T_num.NAdd _ | T_num.NSub _ | T_num.NMul _
          | T_num.NNeg _ | T_num.NDiv _ | T_num.NRem _ ),
          _,
          _ ) ->
        true
    | _ -> false
  in
  (* [`Lo (e, c, native)] for an atom saying [e >= c], [`Hi (e, c, native)]
     for one saying [e < c]; [native] when it is written in an operation
     guard's own spelling ([e >= c], [c <= e], [e < c], [c > e]) *)
  let bound_of phi =
    match phi with
    | Formula.Atom (Atom.App (Predicate.Psym sym, [ a; b ], _), _) -> (
        let succ = Z.succ in
        match (sym, int_of a, int_of b) with
        | (T_int.Geq | T_num.NGeq _), None, Some c -> Some (`Lo (a, c, true))
        | (T_int.Geq | T_num.NGeq _), Some c, None ->
            Some (`Hi (b, succ c, false))
        | (T_int.Leq | T_num.NLeq _), None, Some c ->
            Some (`Hi (a, succ c, false))
        | (T_int.Leq | T_num.NLeq _), Some c, None -> Some (`Lo (b, c, true))
        | (T_int.Gt | T_num.NGt _), None, Some c ->
            Some (`Lo (a, succ c, false))
        | (T_int.Gt | T_num.NGt _), Some c, None -> Some (`Hi (b, c, true))
        | (T_int.Lt | T_num.NLt _), None, Some c -> Some (`Hi (a, c, true))
        | (T_int.Lt | T_num.NLt _), Some c, None ->
            Some (`Lo (b, succ c, false))
        | _ -> None)
    | _ -> None
  in
  let same_term e e' = Stdlib.( = ) e e' in
  (* an operation guard's half, with its width *)
  let op_half = function
    | `Lo (e, c, true) when is_operation e ->
        Option.map (signed_width c ~neg:true) ~f:(fun w -> `Lo (e, w))
    | `Hi (e, c, true) when is_operation e ->
        Option.map (signed_width c ~neg:false) ~f:(fun w -> `Hi (e, w))
    | _ -> None
  in
  let lo_ok c = Option.is_some (signed_width c ~neg:true) || Z.equal c Z.zero in
  let hi_ok c =
    Option.is_some (signed_width c ~neg:false)
    || List.exists widths ~f:(fun w -> Z.equal c (pow2 w))
  in
  (* a value range's half: any term, the constants of a type's range *)
  let value_half = function
    | `Lo (e, c, _) when lo_ok c -> Some (`Lo e)
    | `Hi (e, c, _) when hi_ok c -> Some (`Hi e)
    | _ -> None
  in
  (* the bounds whose complement some [Assume] states: [`Lo (e, c)] is
     listed when an [Assume] says [e < c] ([not (e >= c)] or the atom), and
     conversely *)
  let complements =
    if not values then []
    else
      let flip = function
        | `Lo (e, c, _) -> (`H, e, c)
        | `Hi (e, c, _) -> (`L, e, c)
      in
      let same = function
        | `Lo (e, c, _) -> (`L, e, c)
        | `Hi (e, c, _) -> (`H, e, c)
      in
      let rec of_command = function
        | Assume phi ->
            List.filter_map (Formula.conjuncts_list_of phi) ~f:(function
              | Formula.UnaryOp (Formula.Not, x, _) ->
                  Option.map (bound_of x) ~f:same
              | d -> Option.map (bound_of d) ~f:flip)
        | Seq (c1, c2) | Choice (c1, c2) -> of_command c1 @ of_command c2
        | Skip | Subst _ -> []
      in
      List.concat_map trans ~f:(fun (_, c, _) -> of_command c)
  in
  let is_branch b =
    let side, e, c =
      match b with `Lo (e, c, _) -> (`L, e, c) | `Hi (e, c, _) -> (`H, e, c)
    in
    List.exists complements ~f:(fun (side', e', c') ->
        Stdlib.( = ) side side' && Z.equal c c' && same_term e e')
  in
  let lone_ok = function
    | `Lo (_, c, _) as b ->
        Option.is_some (signed_width c ~neg:true) && not (is_branch b)
    | `Hi (_, c, _) as b -> hi_ok c && not (is_branch b)
  in
  (* for each bound of a list of conjuncts, whether it is a value range's
     half whose other half, on the same term, is in the list too *)
  let value_paired bounds =
    let halves = List.map bounds ~f:(Option.bind ~f:value_half) in
    List.map halves ~f:(function
      | Some (`Lo e) ->
          List.exists halves ~f:(function
            | Some (`Hi e') -> same_term e e'
            | _ -> false)
      | Some (`Hi e) ->
          List.exists halves ~f:(function
            | Some (`Lo e') -> same_term e e'
            | _ -> false)
      | None -> false)
  in
  let is_range_disjunct d =
    let cs = Formula.conjuncts_list_of d in
    (not (List.is_empty cs))
    && List.for_all (value_paired (List.map cs ~f:bound_of)) ~f:Fn.id
  in
  let operation_guards = ref 0 in
  let value_ranges = ref 0 in
  let relax_formula phi =
    let cs = Formula.conjuncts_list_of phi in
    let bounds = List.map cs ~f:bound_of in
    let ops = List.map bounds ~f:(Option.bind ~f:op_half) in
    (* an operation guard's half is dropped when the other half of its pair
       is present *)
    let op_paired =
      List.map ops ~f:(function
        | Some (`Lo (e, w)) ->
            List.exists ops ~f:(function
              | Some (`Hi (e', w')) -> w = w' && same_term e e'
              | _ -> false)
        | Some (`Hi (e, w)) ->
            List.exists ops ~f:(function
              | Some (`Lo (e', w')) -> w = w' && same_term e e'
              | _ -> false)
        | None -> false)
    in
    let paired =
      if values then value_paired bounds else List.map cs ~f:(fun _ -> false)
    in
    let decisions =
      List.map3_exn cs bounds (List.zip_exn op_paired paired)
        ~f:(fun c b (op, pair) ->
          if op then `Op
          else if not values then `Keep
          else if pair then (
            (* a pair is counted once, at its upper half *)
            match b with Some (`Lo _) -> `Value_uncounted | _ -> `Value)
          else
            match b with
            | Some b when lone_ok b -> `Value
            | Some _ -> `Keep
            | None ->
                let ds = Formula.disjuncts_list_of c in
                if List.length ds >= 2 && List.exists ds ~f:is_range_disjunct
                then `Value
                else `Keep)
    in
    let kept =
      List.filter_map (List.zip_exn cs decisions) ~f:(fun (c, d) ->
          match d with `Keep -> Some c | _ -> None)
    in
    let n_op = List.count decisions ~f:(function `Op -> true | _ -> false) in
    let n_value =
      List.count decisions ~f:(function `Value -> true | _ -> false)
    in
    if List.length kept = List.length cs then None
    else (
      (* two conjuncts make one guard *)
      operation_guards := !operation_guards + ((n_op + 1) / 2);
      value_ranges := !value_ranges + n_value;
      Some kept)
  in
  (* sized integer draws, renamed to unsized ones *)
  let draws =
    if not values then Map.Poly.empty
    else
      let rec senv_of = function
        | Assume phi -> Formula.term_sort_env_of phi
        | Subst (_, t) -> Term.term_sort_env_of t
        | Seq (c1, c2) | Choice (c1, c2) -> Set.union (senv_of c1) (senv_of c2)
        | Skip -> Set.Poly.empty
      in
      List.fold trans ~init:Set.Poly.empty ~f:(fun acc (_, c, _) ->
          Set.union acc (senv_of c))
      |> Set.to_list
      |> List.filter_map ~f:(fun (x, s) ->
          match (String.split ~on:'_' (Ident.name_of_tvar x), s) with
          | [ base; _; _ ], T_int.SInt
            when String.is_prefix base ~prefix:nondet_prefix
                 && Option.is_some (range_of_nondet (x, s)) ->
              Some (x, Ident.Tvar base)
          | _ -> None)
      |> Map.Poly.of_alist_reduce ~f:(fun a _ -> a)
  in
  let rename_formula phi =
    if Map.Poly.is_empty draws then phi else Formula.rename draws phi
  in
  let rename_term t = if Map.Poly.is_empty draws then t else Term.rename draws t in
  let rec relax = function
    | Assume phi -> (
        let phi = rename_formula phi in
        match relax_formula phi with
        | None -> Assume phi
        | Some [] -> Skip
        | Some kept -> Assume (Formula.and_of kept))
    | Subst (x, t) -> Subst (x, rename_term t)
    | Seq (c1, c2) -> Seq (relax c1, relax c2)
    | Choice (c1, c2) -> Choice (relax c1, relax c2)
    | Skip -> Skip
  in
  let trans' = List.map trans ~f:(fun (f, c, t) -> (f, relax c, t)) in
  let r =
    {
      operation_guards = !operation_guards;
      value_ranges = !value_ranges;
      typed_draws = Map.Poly.length draws;
    }
  in
  if r.operation_guards + r.value_ranges + r.typed_draws = 0 then None
  else Some ((start, types, error, cutpoint, trans', buchi), r)
