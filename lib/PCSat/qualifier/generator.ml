(* The qualifier generator: the atomic formulas a predicate's candidate
   solutions are built from.

   Two sources.  Extraction ([extract_pcsp]) reads atoms off the problem
   itself -- each clause, normalised so that every argument of an unknown is
   a fresh variable, gives the atoms of its pure part that mention one
   application's variables only, lifted to that unknown's parameters -- plus
   the candidate atoms the input declares; with [propagate_quals] the
   qualifiers of one unknown are carried to another along the clauses that
   pass arguments between them.  This is done once, when the functor is
   applied ([extracted_qualifiers]).  Generation reads the labelled examples
   through a list of abstract domains (interval, octagon, octahedron,
   polyhedron, SVM, ...), one domain per call: [generate pvar params labeled
   examples n] uses domain [n], of [num_of_domains], and returns the union of
   the extracted, the generated and the configured derived qualifiers
   (negations, argument permutations, homogeneous forms, reflections), all
   normalised and over [params].

   Contract: every qualifier returned is a formula over [params], save that
   a qualifier lifted to an array's cell may also mention the cell-column
   placeholders the templates bind; the flags derive variants and never drop an extracted atom except where
   [elim_neg] or a [filter_out_*] flag says so.  The derived families are a
   choice of hypothesis space, not a soundness matter: a candidate is always
   checked against the clauses. *)
open Core
open Common
open Common.Ext
open Common.Util
open Common.Combinator
open Ast
open Ast.LogicOld
open PCSP
open PCSatCommon

type qualifier = sort_env_list * Formula.t

module type QualifierType = sig
  val qualifiers_of :
    Ident.pvar ->
    Sort.t list ->
    (ExAtom.t * int) Set.Poly.t ->
    sort_env_map * VersionSpace.examples ->
    qualifier Set.Poly.t

  val str_of_domain : string
end

module type GeneratorType = sig
  val generate :
    Ident.pvar ->
    sort_env_list ->
    (ExAtom.t * int) Set.Poly.t ->
    sort_env_map * VersionSpace.examples ->
    int ->
    qualifier Set.Poly.t

  val elim_neg : qualifier Set.Poly.t -> qualifier Set.Poly.t
  val str_of_domain : int -> string
  val num_of_domains : int

  val normalized_problem : PCSP.Problem.t
  (** the problem qualifiers are extracted from: the input normalised when
      [normalize_pcsp] is set, the input otherwise *)

  val extracted_qualifiers :
    (Ident.pvar, (int Set.Poly.t * Formula.t) Set.Poly.t) Map.Poly.t
  (** the qualifiers read off [normalized_problem] (and the declared atoms),
      propagated when [propagate_quals] is set, per unknown, each with the
      positions of the parameters it mentions *)
end

module Config = struct
  type domain =
    | Null
    | Interval
    | Octagon
    | Octahedron
    | Polyhedron of int
    | Polynomial
    | SVM of int (* approx_level *) * float (* csvm *)
    | NN of
        int (* dummy parameter for neural network guided qualifier generation *)
    | Union of domain list
  [@@deriving yojson]

  (** Where the candidate atoms an input declares for an unknown
      ([(set-info :candidates ...)]) enter the qualifiers this generator
      offers. *)
  type declared_atoms =
    | Own_unknown
        (** a declared atom is a qualifier of the unknown it was declared for
            and of no other, so which declared atom matters can be measured one
            unknown at a time *)
    | Propagated
        (** the declared atoms take part in [propagate_quals] like extracted
            qualifiers *)
    | Houdini_only
        (** the declared atoms are kept out of the qualifiers, so the
            hypothesis space the synthesizer searches is the one extraction
            gives without the declarations; they are then read only by the
            validator's Houdini-style pre-pass, which takes them from the
            problem's parameters and not from here.  A declared atom widens the
            space every template hole searches, and on a Rust-derived loop that
            answers [sat] without its declarations (3 of 3 runs) the widened
            space was measured to lose the answer (0 of 3 at 60 s, sixteen
            atoms declared for the loop head, none of them the invariant); with
            this, what the declarations add is the pre-pass's attempt *)
  [@@deriving yojson]

  (** How the normalisation of a clause with several atoms builds each atom's
      copy of the pure part (rewritten for the variables the atom binds). *)
  type per_atom_copies =
    | Whole
        (** substitute into the whole pure part once per atom
            ([per_atom_disjuncts_whole]) *)
    | By_disjunct of {
        relevant_only : bool; [@default false]
            (** an atom's copy keeps only the disjuncts its substitution
                changes and that then mention a variable the atom binds.  The
                clause stays equivalent; the disjuncts, hence the qualifiers
                extracted from them, change *)
      }
        (** build the copy disjunct by disjunct, once for each distinct
            restriction of the atom's substitution to the disjunct's free
            variables ([per_atom_disjuncts_by_disjunct]).  The disjunct set is
            the same as [Whole]'s up to the names of bound variables: copies
            that differ only in those names are built once *)
  [@@deriving yojson]

  type normalize_per_atom = {
    copies : per_atom_copies; [@default Whole]
    extractable_only : bool; [@default true]
        (** an atom's copy of a disjunct of the pure part is kept only when
            the extraction can read a qualifier from it
            ([image_may_give_a_qualifier]): every atom of the simplified copy
            that mentions the variables of two or more applications gives none,
            since each application's arguments are fresh variables of its own.
            Read under either [copies].  The clause stays equivalent (it keeps
            the pure part and every disequality between variables of one
            class) and the qualifiers extracted from it are meant to be the
            same.  Why: in a clause of some 70 functional applications, each
            argument's class holds a copy per application, an atom's copy of a
            disjunct names the other applications' copies for every class the
            atom does not bind, and nine in ten atoms of the normalised clause
            spanned several applications.  On by default, being exact *)
  }
  [@@deriving yojson]

  (** Shortcuts that leave the clauses and the qualifiers the same values;
      each is independent of the others. *)
  type memos = {
    share_normalize_of_clauses : bool; [@default true]
        (** the normalisation of the clauses for extraction runs inside one
            scope of each node-address memo: the term conversions'
            ([Logic.ExtTerm.with_shared_term_conversion]), the simplifier's
            ([Evaluator.with_shared_simplify]), the normaliser's and the let
            passes' ([LogicOld.with_shared_let_passes]).  Each memo acts only
            when its own switch is on (the preprocessor's [sharing.formulas] at
            [Rebuilt_formulas], [sharing.let_passes]); each stores a result only
            when computing it drew no fresh name, so the clauses are the same
            values with the same draws, but shared where the input was.  Read
            only with [normalize_pcsp].  Why: a clause's pure part reached this
            normalisation shared, and every conversion and rebuild here made it
            a tree, once per clause and once more per atom.  On by default,
            being exact *)
    share_across_clauses : bool; [@default false]
        (** with [share_normalize_of_clauses], whether its memo scopes span
            all the clauses ([true]) or are opened for each clause in turn
            ([false]).  Exact either way: every
            memo returns the values and draws it returns without its scope,
            so the clauses are the same values with the same draws, and the
            scope decides only which equal nodes are physically one and how
            long the tables live.  Why per clause: a table keeps every node it
            was asked about, with its image, until its scope ends, so a scope
            over all clauses holds every intermediate of every clause; and
            without any scope each clause's output is a tree.  On a
            Rust-derived closure input of 409 clauses whose normalised
            clauses have thousands of disjuncts, the live heap at the 225th
            clause was 3.7 GB with one scope, 3.4 GB with none and 1.6 GB
            with a scope per clause, and only the last finished the
            normalisation under a 6 GB cap (the problem it built held 3.2 GB,
            and the deduplication after it still met the cap).  The cost is the sharing between
            clauses, which a clause normalised on its own does not keep
            anyway *)
    share_per_atom_copies : bool; [@default false]
        (** with [share_normalize_of_clauses], whether the memo scopes stay
            open while a clause with several atoms is rewritten per atom (the
            per-atom copies of its pure part, their conversion, simplification
            and the final let normalisation).  [false] closes them for that
            part ([Evaluator.without_shared_simplify] and its siblings) and
            reopens them after.  Exact either way: every memo returns the
            values and draws it returns without its scope, so the clauses are
            the same values with the same draws.  Why off: every copy is a new
            term (the substitution rebuilds the whole pure part and renames
            every binder), and the tables compare by identity, so no later
            call can meet a stored copy again; storing it only keeps it alive
            until the scope closes and makes the minor collector promote
            every node of it.  On a Rust-derived input of 30 clauses whose
            heaviest have 13-16 atoms over a pure part of about 17,000 nodes,
            the copies kept open doubled the per-atom step's time and the
            live heap reached about 1 GB before the scope closed, against
            about 0.56 GB with them closed *)
    share_step_preimages : bool; [@default true]
        (** in [families.step_preimages], eliminate each distinct question
            once: a question is a function of the clause's constraint, of the
            head's and the premise's arguments and of the qualifier, never of
            the unknown, and its free variables (the unknown's parameters)
            and bound variables (the clause's) are given canonical names, so
            questions that differ only in names are one formula.  A question
            met before is answered by the atoms its first elimination gave; a
            question whose elimination raised is not stored and is asked
            again.  The questions asked are the same with or without the memo
            (both name them canonically), so the qualifiers are the same.
            Why: the family asks one elimination per clause x same-unknown
            head/premise pair x relational equality qualifier, and a
            frontend's clauses repeat the same step for many unknowns of one
            shape; on the constraints RCaml generates for an eight-queens
            program the family asks 21,278 questions before the first CEGIS
            iteration, 13,262 of them equal to an earlier one.  An
            elimination has a one-second budget, so on a loaded machine one
            copy of a question can time out where another does not: the memo
            then keeps the first answer, which asking again might have lost
            or gained.  On by default: over 477 Rust-derived inputs at 120 s
            it changed no verdict and no input's answer rate beyond run-to-run
            variation, and the median per-input time ratio was 1.00.  A
            comparison on a heavily loaded machine gave different qualifier
            sets with and without it on the eight-queens constraints, which
            timed-out duplicates can explain but which was not shown to be
            only that *)
    instantiate_quals : bool; [@default true]
        (** in [families.instantiate_quantified], instantiate an atom at
            an application of an unknown only when no atom equal to it up to a
            renaming of its bound variables has been instantiated at that
            application in the same clause.  The instances are the same,
            since each bound variable ranges independently over the
            application's arguments of its sort.  Why: a Rust-derived clause
            of 2,000 atoms whose premises restate one quantified fact per
            obligation, each copy with its own bound names, was instantiated
            copy by copy at a dozen applications of thirty arguments, 90 s of
            the generator's 100 s.  On by default, being exact *)
    parity_pvar_apps_only : bool; [@default true]
        (** in [families.offset_parity]'s reading of the problem, simplify
            only the atoms that mention an unknown ([Formula.pvar_apps_of])
            rather than every atom of every clause, of which it uses only the
            applications of unknowns.  The applications found are the same
            (an atom that mentions no unknown cannot simplify into an
            application of one).  Why: on a Rust-derived input of 119 clauses
            with about 22,000 atoms and 570 applications, the reading took
            about 30 s of the qualifier generator's 60 s, every one of it
            spent simplifying atoms it then discarded.  On by default, being
            exact *)
    extract_atom_quals_once : bool; [@default true]
        (** in the qualifier extraction, build the quantified qualifier of a
            clause's atom (and decide whether its private variables occur in
            a division) once per atom rather than once per unknown
            application of the clause it is offered to.  Both are functions
            of the atom and of the variables it does not share with the
            applications, so the qualifiers are the same; the simplifier is
            run fewer times, which can change how many fresh names it draws.
            Why: a clause of a Rust-derived input holds hundreds of atoms and
            up to a dozen applications of unknowns with thirty arguments
            each, and the extraction rebuilt the same qualifier for each
            application.  On by default, being exact up to fresh names *)
  }
  [@@deriving yojson]

  (** Whether each halfspace is also offered approached from the other
      side: a space that holds [-t >= 0] and not [t >= 0] cannot put a
      boundary on the other piece of a partition, because the negation of
      [t <= 0] is the strict [t > 0] and excludes it.  A liveness property of
      a rotation in the plane over the reals needs it: its ranking is a
      constant on each quadrant, and the quadrant boundaries [v >= 0] and
      [v <= 0] are reached only by reflection.  It adds vocabulary only, so
      it cannot bear on soundness. *)
  type reflections =
    | Off
    | Real_only
        (** reflect the real halfspaces only; a problem with no real-sorted
            halfspace among its qualifiers is unchanged *)
    | All
        (** reflect the integer halfspaces too (on 120 integer CHC inputs it
            lost no answer and gained none, at 0.97 of the time) *)
  [@@deriving yojson]

  (** Whether each qualifier is also offered with pairs of the predicate's
      parameters of one sort swapped. *)
  type arg_transpositions =
    | Off
    | Transpositions of {
        keep_words : bool; [@default true]
            (** drop a form the swaps produced (the
                extracted qualifier itself is kept) that puts under
                [(_ int_to_bv n)] a parameter the problem never reads as a word,
                when the predicate has a parameter it does.  A parameter position
                is read as a word when some clause applies the predicate there to
                a variable that occurs directly under [int_to_bv] in the same
                clause.  On a loop counting the set bits of a 64-bit word
                ([inv w b k n1 n2], the counts [n1], [n2] never converted), the
                swaps of the one bit atom [bit_b(w) = 0] over five [Int]
                parameters put the counts under [int_to_bv] as well; each
                candidate carrying one then made the validation question split
                the count into an unbounded quotient and a word, and one such
                question was not answered in 30 s while the loop's other
                questions took well under a second. *)
      }
        (** also add, for each qualifier, the forms obtained by swapping a
            pair of the predicate's parameters that have the same sort *)
    | Paired_transpositions
        (** swap only the pairs of ARRAY-sorted parameter positions that some
            clause ties together: an application of the unknown whose two
            arguments there are the same variable or writes on the same variable
            ([T m (store m p v)]), or variables that the clause's pure part
            equates or separates, directly or through such writes
            ([e = store m p v], [e <> m]). Those are the positions of one memory
            before and after a step -- at a function's entry and at its exit --
            and an atom the clauses state about one of the two is the atom a
            summary needs about the other. Each pair is swapped once
            ([Qual.add_pair_swaps]). Two different memories of one sort are
            left alone: a program with several memory regions has many, and
            swapping every pair of them made string programs two to five times
            slower. Scalar positions are never paired: tied the same way, a
            program over many integers got a swap for most of its pairs, and
            two inputs of a nonlinear family that the plain space answers in
            two seconds and in ten were answered in one run of four and in
            none. *)
  [@@deriving yojson]

  (** Whether an atom about an array argument's contents is offered as a
      qualifier about that array's cell columns. *)
  type lift_index =
    | Off
    | Lift of {
        max_vars : int; [@default 1]
            (** how many out-of-scope variables an atom may mention and still be
                lifted.  Two variables both rewritten to the same index column say
                something the atom did not (they were distinct indices), which is a
                legal but wilder guess, so one is the default. *)
      }
        (** offer an atom about an ARRAY ARGUMENT'S CONTENTS as a qualifier
            about that array's cell columns.

            The ordinary rule keeps an atom only when every variable it
            mentions is an argument of some unknown applied in the clause, so
            the atoms that say what an array holds are exactly the ones it
            drops: [a[j] > bound] and its guards [0 <= j], [j <= i] mention the
            loop index [j], which the invariant does not take.  A predicate
            whose parameters have been extended by (index, value) cells CAN say
            those things -- about the cell rather than about [j] -- so an atom
            whose out-of-scope variables occur in this clause only as the index
            of a read of an in-scope array is kept, with the index variable
            rewritten to the array's index column and the read to its value
            column.  No equation between the two is needed: the column IS that
            variable renamed, and the guards travel with it, which is what
            makes the three atoms above into the three the solution uses.

            Instantiating is safe in the usual sense -- a qualifier is a
            candidate building block and every candidate is validated -- so the
            cost is a larger hypothesis space.  The result mentions placeholder
            columns and is therefore useless to any template that generates no
            cells, which drops it. *)
  [@@deriving yojson]

  (** The qualifiers about cell columns: the liftings of atoms about an
      array's or a sequence's contents. *)
  type lift = {
    index : lift_index; [@default Off]
        (** see [lift_index] *)
    read : bool; [@default false]
        (** also lift an atom that reads an in-scope array at a term the
            predicate already takes -- [a[i] = 0], say -- into the guarded form
            [#cidx = i => a[#cidx] = 0].  The unguarded lifting [index] does not
            apply to it, because it has no out-of-scope variable, and the atom
            itself is already a qualifier; what this adds is the same fact
            stated about the cell, which is the only form a celled example can
            evaluate. *)
    seq_nth : bool; [@default true]
        (** also collect the reads [seq.nth s j] of a sequence of integers, not
            only the array reads, for [index] and [read], so that an atom
            about a sequence's elements becomes one about that sequence's cell
            columns.  It matters only where the template gives sequences cells;
            elsewhere a schema naming a sequence's columns instantiates
            nothing.  A lifted result that still contains a [seq.nth] is
            dropped whenever this is on, because such a read has no range
            premise and its value outside [0 <= j < seq.len s] is one the
            theory leaves open; the cell columns themselves carry the range,
            since a sequence cell exists only inside it (or at the sentinel,
            whose value is a constant). *)
    clause_cell_disjunctions : bool; [@default true]
        (** offer, per clause, read index [j] and array [a] it indexes, the
            DISJUNCTION of the clause's disjuncts about [a]'s cell at [j] as one
            qualifier ([CellQual.clause_cell_disjunctions]): the disjuncts with
            no binder that mention [j] and otherwise only variables the
            clause's unknowns are applied to, lifted by the renaming
            [index] uses, when there are at least two.  A goal
            [I(a, i, n) /\ 0 <= j /\ j <= n /\ a[j] <> j => bot] then offers
            [#cidx < 0 \/ #cidx > n \/ #cval = #cidx], which is the body of
            the invariant's universal: with the atoms alone the template needs
            one disjunct of its own shape per atom.  At most one qualifier per
            (clause, read index, array), read off the problem.  It adds
            vocabulary only, so it cannot bear on soundness; such a qualifier
            is kept whole rather than split into its atoms after extraction. *)
  }
  [@@deriving yojson]

  (** Qualifier families added to what extraction and the numeric domains
      give, each independent of the others. *)
  type families = {
    offset_parity : bool; [@default false]
        (** add [x mod 2 = 0] for an integer argument position of an unknown
            that some clause reads at two constant offsets: two applications
            of the unknown in one clause's premise whose arguments there
            differ by a nonzero constant ([I i /\ I (i + 1) => false]), or a
            premise application and a conclusion application that differ there
            by a nonzero even constant ([I i => I (i + 2)]), the conclusion's
            argument read through a machine-word wrap
            ([I i => I ((i - 16) erem 2^32)], [Qual.strip_word_wrap]).  Such a clause
            separates values of that argument by their parity, which no linear
            atom states, while an ordinary step by one relates no two values
            of the same parity.  The same atom for every integer argument of
            every unknown ([add_mod2_quals] of the templates) was measured to
            answer the inputs that need it and to slow the rest down by a third;
            this adds it only where a clause asks for it. *)
    offset_modulus : int; [@default 0]
        (** when [m >= 2], add [x erem c = r], for every [0 <= r < c] ([r = 0]
            alone when [c = 2]), for an integer argument position of an unknown
            that some clause steps by a multiple of [c] with [2 <= c <= m]: a
            premise application and a conclusion application of the unknown
            whose arguments there differ by a linear sum whose coefficients and
            constant have gcd [c] ([I i => I (i + 3)], and [I i => I (i + 2 * n)]
            for any [n], which is how a step by an unknown even amount reads). It is
            [offset_parity] for strides other than two, and it reads the stride
            through a machine-word wrap of either argument
            ([I i => I ((i + 4) erem 2^32)], [Qual.strip_word_wrap]), which is
            how a frontend writes an unsigned counter's step. A loop that counts
            by [c] and is left on an equality, or whose property is about a
            residue, needs the residue of the counter, which no linear atom
            states. One clause's stride gives at most [c] atoms for one argument
            position, so the vocabulary is bounded by (stepping positions) x
            [m]. It adds vocabulary only. [0]: none *)
    stride_zero_residue : bool; [@default false]
        (** with [offset_modulus], read also a stride above [m] when it is a
            power of two, and offer for it the one atom [x erem c = 0]. A
            variable that only ever grows by multiples of [2^20] from zero has
            the residue zero, and the [c] atoms of the bounded case are not
            affordable there. One atom for one stride at one position. It
            adds vocabulary only. *)
    conserved_sums : bool; [@default false]
        (** for two integer argument positions of an unknown that one clause
            steps by opposite constants ([I c x => I (c + 1) (x - 1)], read
            through a machine-word wrap of either argument, and in each branch
            of a conditional value the conclusion argument is), offer
            [x_i + x_j <= 2^31 - 1] and [x_i + x_j <= 2^63 - 1]. A counter that
            goes up while another variable goes down stays in range because
            their sum does, and no clause states the sum: the range check
            mentions the counter alone. Two atoms for one such pair. It adds
            vocabulary only. *)
    conserved_sums_word_bound : bool; [@default false]
        (** with [conserved_sums], offer also [x_i + x_j <= 2^k - 1] for a
            pair of opposite constant strides when the conclusion or premise
            argument of either position is read through a wrap by the word
            modulus [2^k] ([u erem 2^k], or the conversion
            [if c then u - 2^k else u] a frontend writes for one period of an
            unsigned step). The two variables of such a pair are unsigned
            words of [k] bits, both in [[0, 2^k)]; a loop that moves one down
            and the other up by the same constant keeps their sum, and when
            the sum starts at most [2^k - 1] it stays there, which keeps the
            increment from wrapping. Neither [2^31 - 1] nor [2^63 - 1] states
            that bound for [k = 32] or [k = 64]. One atom for one pair and
            modulus. It adds vocabulary only. *)
    conserved_differences : bool; [@default false]
        (** with [conserved_sums], pair also two positions one clause steps by
            the same constant, and offer [x_i - x_j <= 2^31 - 1],
            [x_i - x_j >= -2^31] and the same two for [2^63]: two variables that
            move together keep their difference, and the one a guard bounds
            keeps the other in range. Four atoms for one such pair. *)
    counter_sums : bool; [@default false]
        (** with [conserved_sums], pair a position that a clause steps by a
            constant also with each integer position the same clause changes
            by an amount that is not a constant: the other variable may fall
            by a variable amount ([x = x - y] under [y > 0]). Positions the
            clause leaves alone are not paired: pairing a counter with every
            integer position lost answers on programs whose unknowns carry
            many unchanged integers. *)
    proportional_steps : int; [@default 0]
        (** with [conserved_sums] and a bound [m >= 1], pair two integer
            positions whose changes in one clause, written as linear sums
            [d_i] and [d_j], are proportional: [a * d_i = b * d_j] for coprime
            [a > 0] and [b] of magnitude at most [m]. Then [a * x_i - b * x_j]
            is kept by the clause, and the atoms offered are that term
            [<= 2^31 - 1], [>= -2^31], the same two for [2^63], and [<= 0] and
            [>= 0]. This covers strides of different sizes ([i += 2] beside
            [j += 1]) and changes that are not constants ([x += n] beside
            [y -= n]); two constant strides of equal magnitude are left to
            [conserved_sums] and [conserved_differences]. Six atoms for one
            such pair. [0] turns it off. It adds vocabulary only. *)
    store_readbacks : bool; [@default false]
        (** for a conclusion application whose argument at an array position is
            a write, [P ... (store a i v) ...], offer [x[i] = v] for that
            position's parameter [x], when [i] and [v] mention only variables
            that are themselves arguments of the application (read as the
            parameters at their positions), or none. A clause that passes a
            written array on states what the cell holds only as a term; the atom
            that the cell holds it -- the length a block was allocated with, the
            tag it was given -- is the one every later point's invariant has to
            carry, and extraction reads atoms, not terms. One atom per write in
            a conclusion argument. It adds vocabulary only. *)
    stride_related : bool; [@default false]
        (** with [offset_modulus], offer a stepping position's residue atoms
            also at the integer positions related to it: in one clause, a
            position that holds a variable a stepping position holds, or a
            variable that an atom of the clause's pure part mentions together
            with one, and so on to a fixed point over the clauses. A counter
            that steps by two and is compared with a bound makes the bound's
            parity decide how the loop is left ([i += 2] until [i >= w], then
            [i = w]), and the predicate the loop hands its values to needs the
            parity it was left with; neither position steps. Against
            [add_mod2_quals] of the templates, which offers a parity atom at
            every integer position of every unknown, a problem in which
            nothing steps by two or more gets no atom at all. *)
    reflections : reflections; [@default Real_only]
        (** see [reflections]; [Real_only] leaves a space with no real
            halfspace unchanged, so the default changes only real-valued
            problems *)
    arg_equalities : bool; [@default false]
        (** also offer, for each pair of the predicate's parameters that have
            the same non-array sort, the qualifier saying the two are equal --
            which no extraction reaches unless a clause already wrote it, and no
            numeric domain reaches at all for a datatype or an uninterpreted
            sort *)
    arg_transpositions : arg_transpositions; [@default Off]
        (** see [arg_transpositions] *)
    three_term_equations : int; [@default 0]
        (** offer at most this many equations [x = y - z] between three
            distinct integer terms the predicate's parameters reach (integer
            fields through single-constructor datatypes, sequence lengths
            included; [Qual.three_term_equations]): a counter kept equal to the
            distance between two positions, which no clause states and which a
            counting loop's invariant needs.  Without it the affine template
            must build the equation from coefficients, and a run whose
            counterexamples first lead it to constant bounds grows disjuncts
            instead until its synthesis queries no longer return.  It adds
            vocabulary only, so it cannot bear on the soundness of a verdict.
            [0]: none *)
    sat_point_instances : bool; [@default false]
        (** ground a parametric example at a point its own CONDITION admits,
            rather than at the dummy point, before the numeric domains read it.
            Those domains build their half-spaces out of the instantiated
            argument tuples, and the dummy point does not look at the condition
            at all -- an integer parameter becomes 0 -- so every parametric
            example whose condition that point misses contributes the same
            tuple, and a vocabulary learned from a set of identical points
            separates none of them.  Any point is a consequence of the example,
            so the choice is sound either way; what it decides is whether the
            points differ.  Off by default: it costs one satisfiability query
            per parametric atom, and where the conditions are ones the dummy
            point already satisfies it buys nothing. *)
    instantiate_quantified : bool; [@default true]
        (** offer an atom that sits under a quantifier inside a clause as a
            qualifier, instantiated at the unknown's own arguments *)
    bounded_universals : int; [@default 0]
        (** offer each unknown with an integer-indexed array parameter [a] at
            most this many WHOLE quantified qualifiers
            [forall j. lo <= j < hi => f(a[j], j)] ([BoundedUniversals]): [f]
            a cell fact read off a write [store a i v] (an atom about [v] and
            [i] alone, [v] read as [a[j]] and [i] as [j]) or a read
            [select a i] (an atom about [a] and [i] alone) of the problem,
            [lo] zero or an integer parameter of the unknown, [hi] an integer
            parameter or a constant an index is compared with.  Why: the
            invariant of a loop that writes [a[i]] with [p(a[i], i)] and counts
            [i] up is [forall j. lo <= j < i => p(a[j], j)], and every other
            source of qualifiers here yields atoms -- extraction splits a
            quantified formula into atoms and drops those under the binder --
            so on such a program no quantified candidate is ever proposed and
            every validation question stays quantifier-free.  These are added
            after quantifier elimination and are never split, so
            [filter_out_quantified] does not remove them.  They widen the
            hypothesis space only and every candidate is checked, so they
            cannot bear on the soundness of a verdict; a candidate that uses
            one asks quantified validation questions, which want a budget
            ([quantified_timeout_ms] of the validator).  [0]: none *)
    bounded_universal_offsets : bool; [@default false]
        (** read the cell facts of [bounded_universals] and
            [wf_split_universals] also at an index [c + i], [c] an integer
            constant and [i] an integer variable, as facts about [a[c + j]],
            so that the qualifiers are [forall j. lo <= j < hi => f(a[c + j], j)];
            read a read of a write at the same index as the stored value
            before reading atoms; and keep a read's guard whole when it holds
            an if-then-else.  Why: a C array in a flat memory reaches the
            reduced problem with every access at the block's base plus the
            counter (the base a constant once the allocator's result is
            propagated), so no index is a variable and the family reads no
            fact at all; the guard a reading loop steps on is then the signed
            reading of a cell, whose decomposition the type-range filter
            drops.  Vocabulary only, like [bounded_universals]: every
            candidate is checked, so it cannot bear on the soundness of a
            verdict.  Off by default with the family it serves. *)
    wf_split_universals : bool; [@default false]
        (** offer each WELL-FOUNDED unknown, a relation over two states whose
            first half of parameters is the first state, the bounded
            universals [forall j. lo <= j < hi => f(a[j], j)] over the first
            state's parameters alone whose range is split at a position [p]
            or one past it ([BoundedUniversals.split_qualifiers]: [0 <= j < p],
            [0 <= j < p + 1], [p <= j < hi], [p + 1 <= j < hi]; [f] a cell
            fact as for [bounded_universals]).  These reach the piece guards
            of the well-founded template, each with its negation.  Why: a
            ranking whose cases are where the cells with a fact lie relative
            to a moving position (a token that has passed the cells above [p]
            and will visit [0 .. p]) is affine in each case, and its case
            guards are these universals' negations; [bounded_universals]
            never ends a range one past a parameter and, over a pair of
            states, mixes the two states' parameters in a range, which the
            template drops.  Vocabulary only: every candidate is checked, so
            it cannot bear on the soundness of a verdict; a candidate that
            uses one asks quantified validation questions. *)
    ground_open_terms : bool; [@default true]
        (** offer a GROUND atom as a qualifier to every unknown applied in the
            clause, when the background theory does not fix its value. The
            ordinary rule keeps an atom only when one of its variables is an
            argument of an unknown, which a ground atom fails vacuously; that
            is right for an atom the theory decides, whose value is the same at
            every example and so separates nothing, and wrong for one whose
            value the theory leaves open -- a selector on the wrong
            constructor, a division by zero, an uninterpreted symbol. A
            solution may have to name such a fact as a guard, as in
            [P(x) := (tl nil = nil) /\ 0 <= x], and no atom over the unknown's
            own parameters can express it. *)
    nested_selector_subst : bool; [@default true]
        (** when a clause binds an argument of an unknown by an equation
            [u = c(..)] with [c] the only constructor of its datatype, also
            recover the variables that sit inside NESTED constructors of
            single-constructor datatypes -- [u = mut (tuple (tuple x3 x2)) x0]
            gives [x2 = tuple_1 (tuple_0 (mut_current u))] -- rather than only
            the variables that are direct arguments of [c].  Every selector
            introduced is total, since each constructor on the path is the
            only one of its datatype; a constructor of a datatype with several
            constructors stops the descent, because its selectors are partial.
            Off, only one level is looked at, which is what drops every atom
            over the integer leaves of a value that a Rust-derived problem
            wraps in a reference and a tuple.  On by default *)
    linear_arg_subst : bool; [@default false]
        (** when a clause binds an integer argument [u] of an unknown by an
            equation [u = t] with [t] affine and exactly one variable [y] of
            [t] no argument of any unknown here, occurring with coefficient 1
            or -1, also recover [y] as the root of that equation, as the
            parts of a single-constructor argument are recovered
            ([selector_subst_of_clause]).  An atom about [y] -- the sign of
            the result of a functional unknown that preprocessing replaced by
            its definition, which an argument of another unknown now carries
            inside a sum -- then becomes an atom about the arguments
            ([0 <= y] with [u = a - y - b] gives [0 <= a - b - u]); without it
            such an atom is dropped as unrelated to every unknown.  The root
            is exact (a unit coefficient over the integers), and a qualifier
            only widens the hypothesis space, so this cannot bear on a
            verdict *)
    lift : lift; [@default Common.Util.config_default lift_of_yojson "{}"]
        (** the qualifiers about cell columns (see [lift]) *)
    seq_store_equalities : bool; [@default false]
        (** offer [x = seq.store s i v] to an unknown for each sequence write
            [seq.store s i v] in a clause whose variables are all arguments of
            that unknown, [x] ranging over the unknown's other arguments of the
            write's sort.  The relation a write step needs between an old and a
            new sequence is otherwise offered only when the clause states it as
            an atom over one unknown's arguments.  The writes come from the
            problem, so the vocabulary is bounded by the writes it contains
            times the unknown's sequence arguments. *)
    step_preimages : bool; [@default false]
        (** also offer, for every clause that applies one unknown [P] both in
            its conclusion and in its premise ([P(h) <= P(b) /\ ... /\ c],
            a step of a loop), the atoms over at least two of [P]'s
            parameters of the one-step PRE-IMAGE of each integer or real
            EQUALITY qualifier [q] of [P] that mentions at least two of them:
            the quantifier-free form of
            [exists (clause variables). x = b /\ c /\ q(h)] over [P]'s
            parameters [x], the other unknowns of the premise read as true.
            Why: an invariant of a product of two loops that a scheduler
            interleaves holds an aligned relation [q] at the points where the
            copies are in step and, in between, the relation one step away
            from it, which is [q] moved through that step -- [2 y1 - y2 = 0]
            aligned, [2 y1 - y2 - x = 0] after one copy has added [x] once
            more -- and no extraction offers that atom, because the clause
            states it only across a premise and a conclusion variable, while
            the qualifier-only template of the default configuration cannot
            build it from coefficients either.  All atoms of the eliminated
            formula are kept, the one-sided and strict halves of an equality
            and the step's guards included; keeping only the equalities it
            states lost every answer on the inputs this was built for.  One
            step only, never closed under further steps, so the vocabulary
            grows at most by the atoms of (relational equality qualifiers) x
            (recursive clauses) eliminations.  Only clauses over integers, reals and Booleans are
            read, and each elimination has a one-second budget and is skipped
            when it fails.  It adds vocabulary only, so it cannot bear on the
            soundness of a verdict. *)
    membership_instances : bool; [@default false]
        (** also offer, for every finite-membership fact a quantified
            subformula of the problem or of the input states --
            [forall q. G(q) => t(q) = k1 \/ ... \/ t(q) = kn], its guard also
            written [q <> x], or [t(q)] in a finite set literal -- the
            disjunction [t(x) = k1 \/ ... \/ t(x) = kn] as ONE qualifier, for
            every parameter [x] of each unknown whose sort is the bound's
            ([MembershipFacts]).  The extraction offers the [n] equations
            only as separate atoms, so a goal that needs the membership of an
            unknown's parameter waits for the template to grow its disjunct
            count.  At most one qualifier per (fact, parameter); a fact is
            read off the formulas, so the vocabulary is bounded by the
            problem.  It adds vocabulary only and every candidate is still
            validated, so it cannot bear on the soundness of a verdict.  Off
            by default: on the Rust-derived loop it was built for, whose
            invariant on about ten unknowns is [ps(dl) = 2 \/ ps(dl) = 4 \/
            ps(dl) = 8] with the membership stated as a precondition, it
            offered exactly that disjunction on the thirteen unknowns with a
            parameter of [dl]'s sort and the run still gave no answer in
            300 s (two runs of two, eight CEGIS iterations each against six
            or seven without it), so the missing atom was not what kept the
            template from the invariant there. *)
  }
  [@@deriving yojson]

  type t = {
    verbose : bool; [@default false]
    domains : domain list; [@default [ Null ]]
    svm_rational_approximation : Common.ContFrac.rational_approximation;
        [@default Common.ContFrac.Ratio_recursion]
        (** how an [SVM] domain turns its floating-point hyperplane into small
            integers: [Ratio_recursion] (a multidimensional continued-fraction
            recursion over the depth) or [Per_coordinate] (each coefficient's
            last convergent with denominator at most [d], over a common
            denominator, searched over [d]) *)
    extract_pcsp : bool; [@default true]  (** extract qualifiers from pfwCSP *)
    normalize_pcsp : bool; [@default true]  (** normalize pfwCSP to enhance extraction *)
    normalize_per_atom : normalize_per_atom;
        [@default Common.Util.config_default normalize_per_atom_of_yojson "{}"]
        (** how the normalisation of a clause with several atoms copies the
            pure part for each atom (see [normalize_per_atom]); read only with
            [normalize_pcsp] *)
    memos : memos; [@default Common.Util.config_default memos_of_yojson "{}"]
        (** shortcuts of the normalisation and the extraction that leave the
            qualifiers the same (see [memos]) *)
    dedup_alpha_equivalent_disjuncts : bool; [@default true]
        (** after that normalization, drop disjuncts of a clause that differ
            only in the names of their bound variables; the normalization
            distributes, so one premise can leave it as several alpha-variants
            of itself *)
    propagate_quals : bool; [@default true]  (** propagate qualifiers *)
    declared_atoms : declared_atoms; [@default Own_unknown]
        (** where the candidate atoms an input declares for an unknown
            ([(set-info :candidates ...)]) enter the qualifiers (see
            [declared_atoms]) *)
    add_bool : bool; [@default true]  (** add qualifiers for boolean variables *)
    families : families;
        [@default Common.Util.config_default families_of_yojson "{}"]
        (** the qualifier families offered beside extraction (see
            [families]) *)
    add_homogeneous : bool; [@default false]  (** add homogeneous qualifiers *)
    add_neg : bool; [@default false]  (** add negation of qualifiers *)
    add_func_qual_disj : bool; [@default true]
        (** add disjoined qualifiers involving function variables *)
    filter_out_neg : bool; [@default true]
    filter_out_non_div_mod : bool; [@default false]
    filter_out_quantified : bool; [@default false]
    reduce : bool; [@default false]  (** reduce redundant qualifiers *)
  }
  [@@deriving yojson]

  include MakeExtFile (struct
    type nonrec t = t

    let of_yojson = of_yojson
    let to_yojson = to_yojson
    let name = "Generator"

    (* a leaf: no nested config to load *)
    let instantiate = Or_error.return
  end)

  module type ConfigType = sig
    val config : t
  end
end

(* The substitution that rewrites a clause's pure part for one atom, whose
   free variables are [bounds_atm], and the disequalities that go with it.
   [eqcs] are the clause's classes of variables known equal, each with its
   sort.  In a class, a variable the atom does not bind is replaced by one the
   atom binds when there is one, and by the class's first variable otherwise;
   two variables of a class that the atom both binds stay, and the
   disequality of the extra ones with the first is returned as a disjunct.
   The substitution maps variables to variables. *)
let atom_sub_and_neqs eqcs bounds_atm =
  let sub, phis =
    Set.Poly.map eqcs ~f:(fun (eqc, ty) ->
        let bvs, fvs = Set.partition_tf ~f:(Set.mem bounds_atm) eqc in
        match (Set.to_list bvs, Set.to_list fvs) with
        | [], fv :: fvs' ->
            let tt = Logic.Term.mk_var fv in
            (List.map fvs' ~f:(fun x -> (x, tt)), [])
        | bv :: bvs', fvs ->
            let tt = Logic.Term.mk_var bv in
            ( List.map fvs ~f:(fun x -> (x, tt)),
              List.map bvs' ~f:(fun x ->
                  Logic.BoolTerm.neq_of ty tt (Logic.Term.mk_var x)) )
        | [], [] -> assert false)
    |> Set.to_list |> List.unzip
    |> Tuple2.map_both ~f1:List.concat ~f2:List.concat
  in
  (Map.Poly.of_alist_exn sub, phis)

(* The disjuncts, in the old representation, of the pure part [phi]
   rewritten for each atom of [atms] whose free variables meet [fvs_phi]
   (the free variables of [phi]): [phi] under the atom's substitution, with
   the atom's disequalities beside it, converted and its let binders renamed
   apart.  Every atom costs a substitution into the whole of [phi], which
   renames every binder of it, so a disjunct with a binder that no
   substitution touches enters the result once per atom, each copy under
   other bound names. *)
let per_atom_disjuncts_whole exi_senv uni_senv atms fvs_phi phi eqcs =
  Set.concat_map (Set.Poly.map atms ~f:Logic.Term.fvs_of) ~f:(fun bounds_atm ->
      if Set.are_disjoint fvs_phi bounds_atm then Set.Poly.empty
      else
        let sub, phis = atom_sub_and_neqs eqcs bounds_atm in
        let ph = Common.PhaseTime.with_phase in
        let t =
          ph "img-subst" @@ fun () ->
          Logic.BoolTerm.or_of (Logic.Term.subst sub phi :: phis)
        in
        let f =
          ph "img-conv" @@ fun () ->
          Logic.ExtTerm.to_old_fml exi_senv uni_senv t
        in
        let f =
          ph "img-alpha" @@ fun () -> LogicOld.Formula.alpha_rename_let f
        in
        ph "img-disj" @@ fun () -> LogicOld.Formula.disjuncts_of f)

(* [per_atom_disjuncts_whole] up to the names of bound variables, in time
   proportional to what the atoms change.

   Contract: for a [phi] whose free variables are [fvs_phi], the result and
   [per_atom_disjuncts_whole]'s have the same elements up to the names of
   bound variables: each element of one is alpha-equivalent to an element of
   the other.  The result is smaller where the other holds alpha-variants of
   one formula.

   Why it holds: [Logic.Term.subst] and the conversion to the old
   representation send an application of [Or] to two arguments to the
   disjunction of their images, the let renaming and [disjuncts_of]
   distribute over a disjunction, and the substitution leaves no constant
   at the top where [phi] is not one, so the whole disjunction's disjuncts
   are the union of those of its disjuncts' images (the constant case is
   handed to [per_atom_disjuncts_whole]).  A disjunct's image under a
   substitution of variables for variables depends, up to the names of the
   binders the substitution renames, only on the substitution restricted to
   the disjunct's free variables, so it is built once for each restriction
   met and reused for every atom that restricts to it.  [restrict:false]
   keys a disjunct's image on the disjunct alone, ignoring the substitution;
   it is wrong, and exists so that a test can show it is told apart.

   [relevant_only:true] builds, for an atom, only the images of the
   disjuncts the atom's substitution changes and whose image mentions a
   variable the atom binds; the result is then a subset of the one above.
   The clause it is put in stays equivalent: that clause also holds [phi]
   and the disequalities of every class of equal variables, and an image
   of a disjunct differs from the disjunct only by identifying variables of
   one class, so the two agree wherever no disequality holds, and any
   subset of the images can be dropped.  What changes is the qualifiers
   extraction reads off the clause: an image that mentions none of the
   atom's variables offers it none, but may offer another atom some. *)
let per_atom_disjuncts_by_disjunct ?(restrict = true) ?(relevant_only = false)
    exi_senv uni_senv atms fvs_phi phi eqcs =
  match phi with
  | Logic.Con _ ->
      per_atom_disjuncts_whole exi_senv uni_senv atms fvs_phi phi eqcs
  | _ ->
      let leaves =
        Array.of_list
        @@ List.map (Logic.BoolTerm.disjuncts_of phi) ~f:(fun d ->
            (d, Logic.Term.fvs_of d))
      in
      let conv t =
        LogicOld.Formula.disjuncts_of @@ LogicOld.Formula.alpha_rename_let
        @@ Logic.ExtTerm.to_old_fml exi_senv uni_senv t
      in
      let census = Option.is_some (Sys.getenv "COAR_NPA_CENSUS") in
      let census_built_size = ref 0 in
      let census_dropped = ref 0 in
      let built = Hashtbl.PolyDeep.create () in
      let images = ref [] in
      Set.iter (Set.Poly.map atms ~f:Logic.Term.fvs_of) ~f:(fun bounds_atm ->
          if not (Set.are_disjoint fvs_phi bounds_atm) then (
            let sub, phis = atom_sub_and_neqs eqcs bounds_atm in
            Array.iteri leaves ~f:(fun i (d, fvs_d) ->
                let sub_d = Map.Poly.filter_keys sub ~f:(Set.mem fvs_d) in
                (* the image's free variables, read off the substitution of
                   variables for variables without building the image *)
                let relevant () =
                  (not (Map.Poly.is_empty sub_d))
                  && Set.exists fvs_d ~f:(fun v ->
                      Set.mem bounds_atm
                        (match Map.Poly.find sub_d v with
                        | Some (Logic.Var (w, _)) -> w
                        | Some _ | None -> v))
                in
                if relevant_only && not (relevant ()) then incr census_dropped
                else
                let key =
                  (i, if restrict then Map.Poly.to_alist sub_d else [])
                in
                if not (Hashtbl.mem built key) then (
                  Hashtbl.set built ~key ~data:();
                  let img = Logic.Term.subst sub_d d in
                  if census then
                    census_built_size :=
                      !census_built_size
                      + Logic.Term.ast_size_up_to 100_000_000 img;
                  images := conv img :: !images));
            List.iter phis ~f:(fun neq -> images := conv neq :: !images)));
      if census then
        eprintf
          "[npa-census] atoms=%d leaves=%d leaf_size=%d images=%d \
           image_size=%d dropped=%d\n\
           %!"
          (Set.length atms) (Array.length leaves)
          (Array.sum (module Int) leaves ~f:(fun (d, _) ->
               Logic.Term.ast_size_up_to 100_000_000 d))
          (Hashtbl.length built) !census_built_size !census_dropped;
      Set.Poly.union_list !images

(* Whether the qualifier extraction can read anything from [phi], one disjunct
   of a clause's normalised pure part, in a clause whose applications of
   unknowns have the variable sets [apps_vars] (pairwise disjoint: the
   normalisation gives every argument of every application a fresh variable)
   and whose unknowns [is_unknown] names.

   Contract: [false] only when every atom the extraction reads off [phi] gives
   no qualifier and adds nothing to what the clause's other atoms give.  The
   extraction reads an atom [a] of a clause as [Evaluator.simplify] of [a]
   back as an atom, and with the variables [vs] of [a] that some application
   binds:
   - by the ordinary rule it offers [a] to an application [p] only when [vs]
     is within [p]'s variables, and to quantified instances only when the
     variables free in the clause are within them too;
   - an atom whose [vs] is empty may be recovered through selectors or offered
     as a ground fact, so it is kept;
   - an atom that mentions an unknown is read differently, so it is kept;
   - a read of an array or a sequence anywhere in the clause decides which
     variables are cell indices, and a write which sequence equalities are
     offered, so a disjunct with a read or a write is kept;
   - an equation or disequation between a variable and a constructor
     application feeds the clause's selector substitution, so it is kept;
   - a disjunct with a [let] is kept, since the extraction reads its atoms
     with the definitions substituted.
   An atom whose [vs] meets two applications is offered to none by the rules
   above: a lifted cell qualifier made from it still names a variable of an
   application other than the one it is offered to, and is dropped where the
   qualifier is mapped onto the parameters.  So the remaining atoms give
   nothing. *)
(* [families.step_preimages]' eliminations: the questions handed to Z3, and
   those answered from [memos.share_step_preimages]' memo instead.  Counters
   for the tests only, like the next: no decision reads them. *)
let step_preimage_questions = Atomic.make 0
let step_preimage_shared = Atomic.make 0

(* the eliminations that raised (a timeout of the one-second budget, mostly):
   not stored, so a later equal question is asked again *)
let step_preimage_failed = Atomic.make 0

let image_may_give_a_qualifier ~is_unknown apps_vars phi =
  let open LogicOld in
  (not (Formula.is_let_free phi))
  || (not
        (Set.is_empty
           (Formula.filtered_terms_of phi ~f:(fun t ->
                T_array.is_select t || T_seq.is_nth t || T_seq.is_store t))))
  ||
  let pos, neg = Formula.atoms_of phi in
  Set.exists (Set.union pos neg) ~f:(fun atm ->
      match Formula.to_atom (Evaluator.simplify (Formula.mk_atom atm)) with
      | exception exn_ when not (Common.Timer.is_async exn_) -> false
      | atm -> (
          match atm with
          | Atom.App (Predicate.Psym (T_bool.Eq | T_bool.Neq), [ t1; t2 ], _)
            when (Term.is_var t1 && T_dt.is_cons t2)
                 || (T_dt.is_cons t1 && Term.is_var t2) ->
              true
          | _ ->
              let tvs = Atom.tvs_of atm in
              Set.exists tvs ~f:is_unknown
              ||
              let vs =
                List.filter apps_vars ~f:(fun app ->
                    not (Set.are_disjoint app tvs))
              in
              List.length vs <= 1))

module Make (Cfg : Config.ConfigType) (APCSP : Problem.ProblemType) :
  GeneratorType = struct
  let config = Cfg.config
  let id = PCSP.Problem.id_of APCSP.problem

  module Debug =
    Debug.Make ((val Debug.Config.(if config.verbose then enable else disable)))

  let _ = Debug.set_id id
  let print_log = false

  (* a census stamp, read by nothing: with [COAR_EXTRACT_CENSUS] set, the
     time at which the generator's construction passes [label] *)
  let stamp label =
    if Option.is_some (Sys.getenv "COAR_EXTRACT_CENSUS") then
      eprintf "[extract-census] %s at=%.3f\n%!" label (Common.Clock.now_s ())

  let pcsp =
    if config.normalize_pcsp then (
      stamp "normalize-start";
      Debug.print @@ lazy "normalizing pfwCSP for qualifiers extraction";
      let exi_senv = Problem.senv_of APCSP.problem in
      let cls =
        Set.Poly.map
          (Problem.clauses_of APCSP.problem)
          ~f:(Clause.refresh_pvar_args exi_senv)
      in
      stamp "normalize-refreshed";
      (* normalization is essential for qualifiers extraction *)
      let count = ref 0 in
      (* a census line per clause, read by nothing: with [COAR_NPA_CENSUS]
         set, the clause's normalisation time and the major heap after it *)
      let census_clause n f =
        let t0 = Common.Clock.now_s () in
        Exn.protect ~f ~finally:(fun () ->
            if Option.is_some (Sys.getenv "COAR_NPA_CENSUS") then (
              eprintf "[npa-census] clause %d of %d done in %.3f s heap=%d MB\n%!"
                n (Set.length cls)
                (Common.Clock.now_s () -. t0)
                ((Gc.quick_stat ()).heap_words * 8 / 1_000_000);
              (* the live heap, which walks the heap: every 25 clauses *)
              if n mod 25 = 0 then
                eprintf "[npa-census] clause %d live=%d MB\n%!" n
                  ((Gc.stat ()).live_words * 8 / 1_000_000)))
      in
      (* a census of the clauses whose normalisation takes more than
         [COAR_NPA_HEAVY_S] seconds (default 0.5), read by nothing: their
         unknowns, the shape of their pure part and the size of the
         normalised clause; with [COAR_NPA_DUMP] a directory, the clause before
         and after is written there *)
      let census_heavy n secs (ps, ns, phi) (uni_senv', _, _, phi') =
        if Option.is_some (Sys.getenv "COAR_NPA_CENSUS") then
          let bound =
            Option.value_map (Sys.getenv "COAR_NPA_HEAVY_S") ~default:0.5
              ~f:Float.of_string
          in
          if Float.(secs > bound) then (
            let name t =
              match Logic.Term.let_apps t with
              | Logic.Var (Ident.Tvar x, _), args ->
                  sprintf "%s/%d" x (List.length args)
              | _ -> "?"
            in
            let names s =
              String.concat ~sep:" "
              @@ List.map ~f:(fun (x, k) -> sprintf "%s*%d" x k)
              @@ List.map ~f:(fun l -> (List.hd_exn l, List.length l))
              @@ List.group ~break:String.( <> )
              @@ List.sort ~compare:String.compare
              @@ List.map ~f:name @@ Set.to_list s
            in
            let size t = Logic.Term.ast_size_up_to 1_000_000_000 t in
            let phi = Lazy.force phi in
            (* each output atom against the unknowns' variables: an atom whose
               variables bound by the applications lie within ONE
               application's arguments can give that application a qualifier
               by the ordinary rule; one whose variables span two or more
               applications gives none by it *)
            let apps_vars =
              List.map ~f:Logic.Term.fvs_of @@ Set.to_list (Set.union ps ns)
            in
            let bvs = Set.Poly.union_list apps_vars in
            let phi_old =
              Logic.ExtTerm.to_old_fml
                (Problem.senv_of APCSP.problem)
                uni_senv' phi'
            in
            let pos, neg = LogicOld.Formula.atoms_of phi_old in
            let atoms = Set.union pos neg in
            let one = ref 0 and none = ref 0 and many = ref 0 in
            let one_size = ref 0 and many_size = ref 0 in
            Set.iter atoms ~f:(fun atm ->
                let tvs = Set.inter bvs (LogicOld.Atom.tvs_of atm) in
                let sz = LogicOld.Atom.ast_size atm in
                if Set.is_empty tvs then incr none
                else if
                  List.exists apps_vars ~f:(fun vs -> Set.is_subset tvs ~of_:vs)
                then (
                  incr one;
                  one_size := !one_size + sz)
                else (
                  incr many;
                  many_size := !many_size + sz))
            ;
            eprintf
              "[npa-heavy] clause %d out_atoms=%d no_app_var=%d one_app=%d \
               (size %d) several_apps=%d (size %d)\n%!"
              n (Set.length atoms) !none !one !one_size !many !many_size;
            eprintf
              "[npa-heavy] clause %d secs=%.3f ps=%d ns=%d pure_disjuncts=%d \
               pure_size=%d out_disjuncts=%d out_size=%d live=%d MB\n\
               [npa-heavy] clause %d heads: %s\n\
               [npa-heavy] clause %d body: %s\n\
               %!"
              n secs (Set.length ps) (Set.length ns)
              (List.length (Logic.BoolTerm.disjuncts_of phi))
              (size phi)
              (List.length (Logic.BoolTerm.disjuncts_of phi'))
              (size phi')
              ((Gc.stat ()).live_words * 8 / 1_000_000)
              n (names ps) n (names ns);
            match Sys.getenv "COAR_NPA_DUMP" with
            | Some dir ->
                let atoms =
                  String.concat ~sep:"\n"
                  @@ List.map ~f:Logic.ExtTerm.str_of
                  @@ Set.to_list (Set.union ps ns)
                in
                Out_channel.write_all (sprintf "%s/heavy_%d_in.txt" dir n)
                  ~data:(atoms ^ "\n----\n" ^ Logic.ExtTerm.str_of phi);
                Out_channel.write_all (sprintf "%s/heavy_%d_out.txt" dir n)
                  ~data:(Logic.ExtTerm.str_of phi')
            | None -> ())
      in
      (* a size census of each normalised clause, read by nothing: with
         [COAR_NPA_SIZE] set, the clause's disjuncts, how many of them are
         alpha-variants of an earlier one (what the alpha deduplication after
         the loop drops), its words in the heap as built (shared as it is),
         its node count as a tree, and its count of structurally distinct
         nodes (what a hash-consed copy would hold) *)
      let census_size n (_, _, _, phi') old_disjuncts =
        if Option.is_some (Sys.getenv "COAR_NPA_SIZE") then
          let words = Obj.reachable_words (Obj.repr phi') in
          let tree = Logic.Term.ast_size_up_to 1_000_000_000 phi' in
          let distinct =
            try
              let ids = Common.Ext.Hashtbl.PolyDeep.create () in
              let next = ref 0 in
              let id key =
                Hashtbl.find_or_add ids key ~default:(fun () ->
                    incr next;
                    !next)
              in
              let rec go = function
                | Logic.Var (x, _) -> id (`V x)
                | Logic.Con (s, _) -> id (`C s)
                | Logic.App (t1, t2, _) ->
                    let i1 = go t1 in
                    let i2 = go t2 in
                    id (`A (i1, i2))
                | Logic.Bin (b, x, s, t, _) ->
                    let i = go t in
                    id (`B (b, x, s, i))
                | Logic.Let (x, s, t1, t2, _) ->
                    let i1 = go t1 in
                    let i2 = go t2 in
                    id (`L (x, s, i1, i2))
                | Logic.TyApp (t, s, _) ->
                    let i = go t in
                    id (`TA (i, s))
                | Logic.TyLam (x, t, _) ->
                    let i = go t in
                    id (`TL (x, i))
              in
              ignore (go phi' : int);
              !next
            with Invalid_argument _ -> -1
          in
          let keys =
            List.map old_disjuncts ~f:Problem.alpha_canonical_key
          in
          let distinct_keys =
            Set.length (Set.Poly.of_list keys)
          in
          eprintf
            "[npa-size] clause %d disjuncts=%d alpha_distinct=%d words=%d \
             tree_nodes=%d distinct_nodes=%d heap=%d MB\n%!"
            n (List.length old_disjuncts) distinct_keys words tree distinct
            ((Gc.quick_stat ()).heap_words * 8 / 1_000_000)
      in
      let size_old_disjuncts = ref [] in
      (* the normalisation distributes, so a premise that reached it as one
         disjunct can leave it as several alpha-variants of one another; they
         would each be walked for every qualifier of every atom
         ([dedup_alpha_equivalent_disjuncts]).  Each clause is deduplicated
         as soon as it is built, outside its memo scopes: the deduplication is
         a function of the clause alone, so the problem is the one a pass over
         the whole built problem gives, and the clauses as built, with their
         alpha-variants, are dropped one at a time instead of living beside
         the rebuilt problem.  Why: on a Rust-derived input of 409 clauses the
         built problem held 3.6 GB and a pass after the loop rebuilt 359 of
         its 362 clauses beside it, which met a 6 GB cap.  [dedup_draws]
         counts the fresh names the deduplication draws, which is what could
         make the per-clause order differ from the pass after the loop.
         Before that, the clause's structurally equal subterms are made one
         value ([Logic.Term.share_equal_subterms]; the same value, so the
         same clause): each atom's copy of the pure part is a new tree
         however much of it equals the base or another copy, and on that
         input the built clauses held 35.7 million tree nodes of which 7.9
         million were distinct.  Sharing them also makes the deduplication's
         conversions, which remember nodes by address, convert each distinct
         node once *)
      let dedup_draws = ref 0 in
      let dedup_clause (uni_senv, ps, ns, phi) =
        let phi =
          Common.PhaseTime.with_phase "share-subterms" @@ fun () ->
          Logic.Term.share_equal_subterms phi
        in
        if not config.dedup_alpha_equivalent_disjuncts then
          (uni_senv, ps, ns, phi)
        else
          Common.PhaseTime.with_phase "normalize-dedup" @@ fun () ->
          let stamp = Ident.fresh_stamp () in
          let uni_senv, phi =
            Problem.dedup_alpha_equivalent_disjuncts_of_formula
              ~print:(Debug.print ~id) exi_senv (uni_senv, phi)
          in
          dedup_draws := !dedup_draws + (Ident.fresh_stamp () - stamp);
          (uni_senv, ps, ns, phi)
      in
      let scopes f =
        Logic.ExtTerm.with_shared_term_conversion @@ fun () ->
        Evaluator.with_shared_simplify @@ fun () ->
        Normalizer.with_shared_normalize @@ fun () ->
        LogicOld.with_shared_let_passes f
      in
      (* [memos.share_across_clauses]: the scopes over all clauses, or one
         per clause *)
      let shared f =
        if
          config.memos.share_normalize_of_clauses
          && config.memos.share_across_clauses
        then scopes f
        else f ()
      in
      let shared_clause f =
        if
          config.memos.share_normalize_of_clauses
          && not config.memos.share_across_clauses
        then scopes f
        else f ()
      in
      (* the per-atom rewriting outside the memo scopes [shared] opens
         ([memos.share_per_atom_copies]): the same values and draws, since
         each memo changes only sharing *)
      let unshared_per_atom f =
        if config.memos.share_per_atom_copies then f ()
        else
          Logic.ExtTerm.without_shared_term_conversion @@ fun () ->
          Evaluator.without_shared_simplify @@ fun () ->
          Normalizer.without_shared_normalize @@ fun () ->
          LogicOld.without_shared_let_passes f
      in
      let pcsp =
        Common.PhaseTime.with_phase "normalize-of-clauses" @@ fun () ->
        shared @@ fun () ->
        Problem.of_clauses ~params:(Problem.params_of APCSP.problem)
        @@ Set.Poly.map cls ~f:(dedup_clause <<< fun (uni_senv, ps, ns, phi) ->
            count := !count + 1;
            Debug.print
            @@ lazy
                 (sprintf "normalizing %s clause (out of %d)"
                    (Ordinal.string_of @@ Ordinal.make !count)
                    (Set.length cls)
                    (*(Clause.str_of exi_senv (uni_senv, ps, ns, phi))*));
            (* assume that [phi] is alpha-renamed *)
            if print_log then (
              print_endline "begin";
              Out_channel.flush stdout);
            (* one clause at a time: a safe point to end a probe whose strict
               deadline has passed *)
            PCSatCommon.SolveDeadline.check_at_stage ();
            Common.PhaseTime.with_phase "normalize-clause" @@ fun () ->
            census_clause !count @@ fun () ->
            shared_clause @@ fun () ->
            let phi =
              Common.PhaseTime.with_phase "let" @@ fun () ->
              Normalizer.normalize_let
              @@ Logic.ExtTerm.to_old_fml exi_senv uni_senv phi
            in
            let uni_senv =
              (* Map.force_merge (Logic.Term.let_sort_env_of @@ Logic.ExtTerm.of_old_formula phi) *)
              uni_senv
            in
            if print_log then print_endline "let-normalized";
            let census_t0 = Common.Clock.now_s () in
            let res =
              let senv = Map.force_merge exi_senv uni_senv in
              let atms = Set.union ps ns in
              let phi0, uni_senv, phi, eqcs =
                let bounds =
                  let fvs = Set.concat_map ~f:Logic.Term.fvs_of atms in
                  Map.Poly.filter_keys senv ~f:(Set.mem fvs)
                in
                let uni_senv_phi, _, phi =
                  if
                    false
                    (*Map.Poly.exists ~f:Logic.Sort.is_arrow
                    @@ Logic.Term.let_sort_env_of
                    @@ Logic.ExtTerm.of_old_formula phi*)
                  then (uni_senv, [], Logic.ExtTerm.of_old_formula phi)
                  else
                    Common.PhaseTime.with_phase "free-univ" @@ fun () ->
                    Qelim.elim_free_univ_vars ~simplify:false bounds exi_senv
                      (uni_senv, [], Logic.ExtTerm.of_old_formula phi)
                in
                let eqcs, phis =
                  Common.PhaseTime.with_phase "eqcs" @@ fun () ->
                  Qelim.eqcs_of
                    phi (*~only_bvs:(Some (Map.Poly.key_set bounds))*)
                in
                if print_log then print_endline "formula QEed";
                ( phi,
                  Map.force_merge bounds uni_senv_phi,
                  Logic.ExtTerm.or_of phis,
                  eqcs )
              in
              let phi =
                if Set.length ps + Set.length ns = 1 then
                  Evaluator.simplify
                  @@ Logic.ExtTerm.to_old_fml exi_senv uni_senv phi0
                else
                  Common.PhaseTime.with_phase "per-atom" @@ fun () ->
                  unshared_per_atom @@ fun () ->
                  let fvs_phi = Logic.Term.fvs_of phi in
                  (* the copies are built before the pure part and the
                     disequalities are converted; keep this order, since the
                     conversions can draw fresh names and a run's later names
                     depend on the order of the draws *)
                  let images =
                    match config.normalize_per_atom.copies with
                    | By_disjunct { relevant_only } ->
                        Common.PhaseTime.with_phase "by-disjunct" @@ fun () ->
                        per_atom_disjuncts_by_disjunct ~relevant_only exi_senv
                          uni_senv atms fvs_phi phi eqcs
                    | Whole ->
                        Common.PhaseTime.with_phase "images" @@ fun () ->
                        per_atom_disjuncts_whole exi_senv uni_senv atms fvs_phi
                          phi eqcs
                  in
                  let phi_old =
                    Common.PhaseTime.with_phase "base" @@ fun () ->
                    Logic.ExtTerm.to_old_fml exi_senv uni_senv phi
                  in
                  let neqs =
                    Set.concat_map eqcs ~f:(fun (eqc, ty) ->
                        match Set.to_list eqc with
                        | [] -> assert false
                        | v :: vs ->
                            let s = Logic.ExtTerm.to_old_sort ty in
                            Set.Poly.of_list
                            @@ List.map vs ~f:(fun v' ->
                                LogicOld.(
                                  Formula.neq (Term.mk_var v s)
                                    (Term.mk_var v' s))))
                  in
                  let base = Set.add neqs phi_old in
                  if print_log then print_endline "qelimed";
                  let disjs =
                    Common.PhaseTime.with_phase "simplify" @@ fun () ->
                    if not config.normalize_per_atom.extractable_only then
                      Set.Poly.map (Set.union base images) ~f:Evaluator.simplify
                      (*Z3Smt.Z3interface.simplify (Problem.fenv_of APCSP.problem)*)
                    else
                      (* the same set as above with the copies the extraction
                         reads nothing from left out: the simplified base is
                         kept whole, and a copy is tested as simplified *)
                      let apps_vars =
                        List.map ~f:Logic.Term.fvs_of @@ Set.to_list atms
                      in
                      let is_unknown = Map.Poly.mem exi_senv in
                      let dropped = ref 0 in
                      let kept =
                        Set.Poly.filter_map
                          (Common.PhaseTime.with_phase "diff" @@ fun () ->
                           Set.diff images base)
                          ~f:(fun d ->
                            let d = Evaluator.simplify d in
                            if
                              image_may_give_a_qualifier ~is_unknown apps_vars d
                            then Some d
                            else (
                              incr dropped;
                              None))
                      in
                      if Option.is_some (Sys.getenv "COAR_NPA_CENSUS") then
                        eprintf "[npa-census] extractable-only kept=%d dropped=%d\n%!"
                          (Set.length kept) !dropped;
                      Set.union (Set.Poly.map base ~f:Evaluator.simplify) kept
                  in
                  (* Formula.elim_ite @@ Formula.elim_let_equivalid @@ Formula.elim_let @@ *)
                  Common.PhaseTime.with_phase "or-let" @@ fun () ->
                  Normalizer.normalize_let @@ LogicOld.Formula.or_of
                  @@ Set.to_list disjs
              in
              if print_log then
                print_endline
                  (if true then "simplified"
                   else sprintf "simplified: %s" (Formula.str_of phi));
              if print_log then print_endline "end";
              if Option.is_some (Sys.getenv "COAR_NPA_SIZE") then
                size_old_disjuncts :=
                  Set.to_list (LogicOld.Formula.disjuncts_of phi);
              Clause.reduce_sort_map
                (uni_senv, ps, ns, Logic.ExtTerm.of_old_formula phi)
            in
            census_heavy !count (Common.Clock.now_s () -. census_t0)
              (ps, ns, lazy (Logic.ExtTerm.of_old_formula phi)) res;
            census_size !count res !size_old_disjuncts;
            size_old_disjuncts := [];
            res)
      in
      (*Debug.print @@ lazy (Problem.str_of pcsp);*)
      (* the clauses are already deduplicated, one at a time ([dedup_clause]) *)
      stamp "normalize-built";
      if Option.is_some (Sys.getenv "COAR_NPA_CENSUS") then
        eprintf "[npa-census] built live=%d MB\n%!"
          ((Gc.stat ()).live_words * 8 / 1_000_000);
      if Option.is_some (Sys.getenv "COAR_NPA_SIZE") then
        eprintf "[npa-size] dedup fresh-name draws=%d\n%!" !dedup_draws;
      if Option.is_some (Sys.getenv "COAR_NPA_CENSUS") then
        eprintf "[npa-census] deduped live=%d MB\n%!"
          ((Gc.stat ()).live_words * 8 / 1_000_000);
      pcsp)
    else APCSP.problem

  let normalized_problem = pcsp

  let rec module_of_domain = function
    | Config.Null -> (module Null : QualifierType)
    | Interval -> (module Interval : QualifierType)
    | Octagon -> (module Octagon : QualifierType)
    | Octahedron -> (module Octahedron : QualifierType)
    | Polyhedron ub ->
        (module Polyhedron.Make (struct
          let upper_bound = ub
        end) : QualifierType)
    | Polynomial -> (module Polynomial : QualifierType)
    | SVM (approx_level, csvm) ->
        (module SVM.Make (struct
          let approx_level = approx_level
          let csvm = csvm
          let rational_approximation = config.svm_rational_approximation
        end) : QualifierType)
    | NN dummy_param ->
        (module NN.Make (struct
          let dummy_param = dummy_param
        end) : QualifierType)
    | Union ds ->
        (module Union.Make (struct
          let domains = List.map ds ~f:module_of_domain
        end) : QualifierType)

  let domains = List.map config.domains ~f:module_of_domain

  let elim_neg =
    if config.filter_out_neg then
      Set.fold ~init:Set.Poly.empty ~f:(fun quals q ->
          if Set.mem quals (Qual.neg q) then quals else Set.add quals q)
    else Fn.id

  (* whether [phi] is a clause's disjunction about a cell
     ([families.lift.clause_cell_disjunctions]): no other extracted qualifier is a
     quantifier-free cell schema that is not an atom, since the per-atom
     liftings return atoms *)
  let is_clause_cell_disjunction phi =
    config.families.lift.clause_cell_disjunctions
    && (not (Formula.is_atom phi))
    && Formula.is_quantifier_free phi
    && CellQual.mentions_placeholder phi

  let qelim_quals =
    List.map ~f:(fun (pa, quals) ->
        Debug.print
        @@ lazy
             (sprintf "eliminating quantifiers in qualifiers for %s"
                (Ident.name_of_pvar pa));
        ( pa,
          Set.fold quals ~init:Set.Poly.empty ~f:(fun acc (ids, phi) ->
              (* a quantifier-free cell schema that is not an atom can only be a
                 clause's disjunction about a cell
                 ([families.lift.clause_cell_disjunctions]); the qualifier is the whole
                 disjunction, so it is not split into its atoms below, and it
                 has no quantifier to eliminate *)
              if is_clause_cell_disjunction phi then Set.add acc (ids, phi)
              else (
              if print_log then
                Debug.print
                @@ lazy ("qualifier before qelim: " ^ Formula.str_of phi);
              let fenv = Problem.fenv_of pcsp in
              let phi' =
                if
                  (* What the eliminator would be asked to remove is what the
                     formula QUANTIFIES, and [sort_env_of] cannot say: it is
                     built on the free environment, whose binder case subtracts
                     exactly these.  So this test used to look at the free
                     variables and let a quantified one of the same sort
                     through.  A sequence-sorted one is what matters: the
                     tactic neither eliminates it nor gives up, and the call
                     does not return at all -- a ten-line satisfiable problem
                     whose only quantifier is over a sequence is not answered
                     at 180 s, and the whole of it is spent here. *)
                  (* whether a query can come back at all is one question
                     and is answered beside the solver entry points, so that
                     the ten callers that ask it cannot drift apart again.
                     It has two arms and only one of them is about binders:
                     over regular expressions the hazard is an OCCURRENCE,
                     free or bound, because no budget and no cancellation
                     call holds there and only killing the process ends such
                     a query *)
                  Z3Smt.Z3interface.may_not_return phi
                  (* and one this caller alone has: an arrow-sorted variable
                     left FREE is not something a quantifier binds, so the
                     shared test does not look for it, while [qelim] over one
                     is still useless here *)
                  || Set.exists ~f:(snd >> Sort.is_arrow)
                       (Formula.sort_env_of phi)
                then phi
                else
                  (*Normalizer.normalize @@ Evaluator.simplify @@*)
                  try
                    Common.PhaseTime.with_phase "qelim" (fun () ->
                        Z3Smt.Z3interface.qelim ~timeout:(Some 1000)
                          ~id:(Problem.id_of pcsp) ~fenv phi)
                  with
                  | exn_ when not (Common.Timer.is_async exn_) ->
                      (* The tactic accepts theories it cannot eliminate over
                         and does not report that: for a sequence it returns a
                         goal that still mentions one, which the reader of the
                         result cannot convert and raises on, ending the whole
                         run with an exception instead of a verdict.  Keeping
                         the qualifier unchanged is what the arrow-sort test
                         above already does, and the quantified-qualifier check
                         below is what decides whether it is usable, so this
                         adds no case downstream.  Caught here rather than
                         inside the elimination because that function's other
                         callers read its result as quantifier-free, and a
                         fourth silent identity return would widen that.  An
                         entry test cannot replace it: the sort that cannot be
                         read may occur only under a binder or inside a
                         datatype's instantiation -- a qualifier
                         [forall (q1 q2 : seq(int)). x <> mut<Seq<Int>> q1 q2]
                         has no free variable of sequence sort and no sequence
                         function symbol at all. *)
                      Debug.print
                      @@ lazy
                           (sprintf
                              "qelim could not be read back (%s); keeping the \
                               qualifier unchanged"
                              (Exn.to_string exn_));
                      phi
              in
              if print_log then
                Debug.print
                @@ lazy ("qualifier after qelim: " ^ Formula.str_of phi');
              if config.filter_out_quantified && Formula.is_bind (*ToDo*) phi'
              then acc
              else
                (* [atoms_of] also returns atoms that sit under a binder --
                   inside a [T_array.ALambda] body, or under a quantifier that
                   [qelim] could not remove.  Taking such an atom as a
                   standalone qualifier frees the variable it bound, and the
                   qualifier then escapes the parameters of whatever hole it is
                   attached to.  Keep only the atoms whose variables are free in
                   the formula they came from. *)
                let fvs = Formula.tvs_of phi' in
                Set.union acc
                @@ Set.Poly.filter_map ~f:(fun atm ->
                    if Set.is_subset (Atom.tvs_of atm) ~of_:fvs then
                      Some (ids (*ToDo*), Formula.mk_atom atm)
                    else None)
                @@ Tuple2.uncurry Set.union @@ Formula.atoms_of phi')) ))

  (* Putting a clause in Horn form replaces an argument of an unknown that is
     not a variable by a fresh variable and adds an equation binding it, so a
     clause about [p (mut c f)] reads [u != mut c f \/ ... \/ p u ...].  Every
     candidate qualifier built from that clause then mentions [c] and [f], which
     are not arguments of the unknown, and the extraction below drops it -- so a
     loop invariant that has to speak about the parts of such an argument has no
     qualifier to build from at all.  On a Rust-derived problem, where a mutable
     reference is encoded as a two-field value carrying its current and its final
     contents, that is every interesting qualifier: one such clause set dropped
     296 candidates, among them the equation between the two field lengths that
     the invariant needs.

     The clause's own equation says what the parts are.  When the constructor
     belongs to a datatype with exactly one constructor, its selectors are total
     and fixed by the theory, so the equation [u = mut c f] gives [c = mut_current u]
     and [f = mut_final u], and rewriting a candidate that way turns it into an
     atom about the argument.  This must not be done for a datatype with several
     constructors: there a selector is partial, [sel u] for a [u] built by
     another constructor denotes a value the theory leaves open, and an atom
     about it says less than it appears to.  By default only the direct
     variable arguments of the constructor are recovered; [families.nested_selector_subst]
     also follows arguments built by further single-constructor constructors. *)
  (* [linear_arg_root sub bvars t1 t2]: [families.linear_arg_subst].  For a
     premise equation [t1 = t2] with one side an integer argument variable
     [u] and the other an affine term [t] in which exactly one variable [y]
     outside [bvars] occurs, with coefficient 1 or -1, [sub] is extended by
     [y := root], the solution of [u - t = 0] for [y] (so [root] mentions only
     [u] and the other variables of [t]); a [y] already in [sub] is kept as
     it was.  Every other equation leaves [sub] unchanged. *)
  let linear_arg_root sub bvars t1 t2 =
    if not config.families.linear_arg_subst then sub
    else
      let pick = function
        | (Term.Var (u, T_int.SInt, _) as tu), t
          when Set.mem bvars u && AffineTerm.is_affine t ->
            Some (tu, t)
        | _ -> None
      in
      match Option.first_some (pick (t1, t2)) (pick (t2, t1)) with
      | None -> sub
      | Some (tu, t) -> (
          let outside =
            Set.filter (Term.tvs_of t) ~f:(fun y -> not (Set.mem bvars y))
          in
          match Set.to_list outside with
          | [ y ] when not (Map.Poly.mem sub y) -> (
              match AffineTerm.exact_coeff_of y T_int.SInt t with
              | Some (Value.Int c) when Z.(Compare.(abs c = one)) -> (
                  match
                    Set.to_list
                    @@ AffineTerm.extract_term ~exact_coeff:true
                         (y, T_int.SInt) Evaluator.simplify_term
                         (T_int.mk_sub tu t)
                  with
                  | [ root ] ->
                      (* counted on the phase report: the census of where this acts *)
                      Common.PhaseTime.event "linear-arg-root";
                      Map.Poly.set sub ~key:y ~data:root
                  | _ -> sub)
              | _ -> sub)
          | _ -> sub)

  let selector_subst_of_clause atomics bvars =
    List.fold atomics ~init:Map.Poly.empty ~f:(fun sub atomic ->
        match atomic with
        | Atom.App (Predicate.Psym T_bool.Neq, [ t1; t2 ], _) -> (
            (* the clause is a disjunction, so a premise equality appears
               negated; an equality among the disjuncts is a conclusion and says
               nothing about the arguments *)
            let arg_and_cons =
              match (t1, t2) with
              | Term.Var (u, _, _), (Term.FunApp (T_dt.DTCons _, _, _) as c)
              | (Term.FunApp (T_dt.DTCons _, _, _) as c), Term.Var (u, _, _) ->
                  Some (u, c)
              | _ -> None
            in
            match arg_and_cons with
            | Some (u, Term.FunApp (T_dt.DTCons (cname, _, dt), args, _))
              when Set.mem bvars u
                   && List.length (Datatype.conses_of dt) = 1
                   && List.length args
                      = List.length (T_dt.sels_of_cons (T_dt.DTCons (cname, [], dt)))
              ->
                let usort = T_dt.SDT dt in
                if not config.families.nested_selector_subst then (
                  (* act census (instrument only): an argument built by the
                     only constructor of its datatype is what the nested
                     substitution would descend into *)
                  if
                    Common.ActCensus.on ()
                    && List.exists args ~f:(function
                         | Term.FunApp (T_dt.DTCons (_, _, dt'), _, _) ->
                             List.length (Datatype.conses_of dt') = 1
                         | _ -> false)
                  then Common.ActCensus.note "families.nested_selector_subst";
                  List.foldi args ~init:sub ~f:(fun i sub arg ->
                      match arg with
                      | Term.Var (y, _, _) when not (Set.mem bvars y) ->
                          Map.Poly.set sub ~key:y
                            ~data:
                              (T_dt.mk_sel_by_cons dt cname i
                              @@ Term.mk_var u usort)
                      | _ -> sub))
                else
                  (* [base] is a term denoting the value built by
                     [cons(args)]; each argument is then the corresponding
                     total selector applied to [base].  A variable argument is
                     recorded, and an argument that is itself built by the only
                     constructor of its datatype is descended into.  Anything
                     else -- a constructor of a datatype with several
                     constructors, whose selectors are partial, or a term that
                     is not a constructor -- contributes nothing. *)
                  let rec descend sub base dt cname args =
                    List.foldi args ~init:sub ~f:(fun i sub arg ->
                        let sel = T_dt.mk_sel_by_cons dt cname i base in
                        match arg with
                        | Term.Var (y, _, _) when not (Set.mem bvars y) ->
                            Map.Poly.set sub ~key:y ~data:sel
                        | Term.FunApp (T_dt.DTCons (cname', _, dt'), args', _)
                          when List.length (Datatype.conses_of dt') = 1
                               && List.length args'
                                  = List.length
                                      (T_dt.sels_of_cons
                                         (T_dt.DTCons (cname', [], dt'))) ->
                            descend sub sel dt' cname' args'
                        | _ -> sub)
                  in
                  descend sub (Term.mk_var u usort) dt cname args
            | _ -> linear_arg_root sub bvars t1 t2)
        | _ -> sub)

  (* A census of the extraction, read by nothing: with [COAR_EXTRACT_CENSUS]
     set, one line on stderr per clause (its size, the atoms
     [psym_pvar_apps_of] splits it into, the candidate pairs it added and the
     time it took), one line with the pairs collected before they are grouped
     by unknown, and per unknown the qualifier count before and after the
     quantifier elimination.  Without the variable each hook is the identity
     apart from the clause's phase, which the phase report counts. *)
  module ExtractCensus = struct
    (* evaluated now: a [lazy] forced by two domains at once raises [Lazy.Undefined] *)
    let on = Lazy.from_val (Option.is_some (Sys.getenv "COAR_EXTRACT_CENSUS"))
    let n = ref 0

    let clause phi acc k =
      (* one clause's extraction at a time: a safe point to end a probe whose
         strict deadline has passed *)
      PCSatCommon.SolveDeadline.check_at_stage ();
      Common.PhaseTime.with_phase "clause" @@ fun () ->
      if not (Lazy.force on) then k acc
      else (
        incr n;
        if !n = 1 then
          eprintf "[extract-census] first-clause at=%.3f\n%!"
            (Common.Clock.now_s ());
        let t0 = Common.Clock.now_s () in
        let before = Set.length acc in
        let acc' = k acc in
        let atomics, pos, neg =
          Formula.psym_pvar_apps_of ~simplifier:Fn.id phi
        in
        eprintf
          "[extract-census] clause=%d size=%d atomics=%d pos=%d neg=%d \
           added=%d secs=%.3f\n%!"
          !n (Formula.ast_size phi) (List.length atomics) (List.length pos)
          (List.length neg)
          (Set.length acc' - before)
          (Common.Clock.now_s () -. t0);
        acc')

    (* [first_instance tbl key]: whether [key] is new to [tbl] (and records
       it); with the census on, the hits and misses are counted *)
    let hits = ref 0
    let misses = ref 0

    let first_instance tbl key =
      match Hashtbl.add tbl ~key ~data:() with
      | `Ok ->
          incr misses;
          true
      | `Duplicate ->
          incr hits;
          false

    (* quantified qualifiers built, over the run *)
    let nbuilt = ref 0
    let built () = if Lazy.force on then incr nbuilt

    let pairs acc =
      if Lazy.force on then
        eprintf
          "[extract-census] pairs=%d built=%d inst_hits=%d inst_misses=%d at=%.3f\n%!"
          (Set.length acc) !nbuilt !hits !misses (Common.Clock.now_s ());
      acc

    let quals label groups =
      if Lazy.force on then
        eprintf "[extract-census] %s at=%.3f\n%!" label (Common.Clock.now_s ());
      if Lazy.force on then
        List.iter groups ~f:(fun (pv, qs) ->
            eprintf "[extract-census] %s pvar=%s quals=%d\n%!" label
              (Ident.name_of_pvar pv) (Set.length qs));
      groups
  end

  let add_ineqs_for_eqs = false

  let extract pcsp =
    stamp "extract-start";
    (* whether any qualifier here can mention a cell column *)
    let lifts =
      (match config.families.lift.index with
       | Off -> false
       | Lift _ -> true)
      || config.families.lift.read
      || config.families.lift.clause_cell_disjunctions
    in
    let cls =
      Common.PhaseTime.with_phase "formulas" @@ fun () ->
      Set.Poly.map (Problem.formulas_of pcsp)
        ~f:(Tuple2.uncurry @@ Logic.ExtTerm.to_old_fml (Problem.senv_of pcsp))
    in
    stamp "extract-formulas";
    (* the (unknown, argument position) pairs [families.offset_parity] asks for *)
    let parity_positions =
      if not config.families.offset_parity then Set.Poly.empty
      else
        let const_offset t1 t2 =
          if not (Term.is_int_sort (Term.sort_of t1)) then None
          else
            (* the difference as a linear sum: an offset when only the
               constant monomial is left, kept in [Z] since it is a term's
               constant of any size *)
            match
              Normalizer.linear_int_monomials_of (Value.Int Z.one)
                (T_int.mk_sub t1 t2)
            with
            | monos
              when Map.Poly.for_alli monos ~f:(fun ~key ~data:_ ->
                       Option.is_none key) -> (
                match Map.Poly.find monos None with
                | Some (Value.Int c) when not (Z.equal c Z.zero) -> Some c
                | _ -> None)
            | _ -> None
            | exception exn_ when not (Common.Timer.is_async exn_) -> None
        in
        let apps_of atoms =
          List.filter_map atoms ~f:(function
            | Atom.App (Predicate.Var (pv, _), args, _) -> Some (pv, args)
            | _ -> None)
        in
        (* read from the problem as given, not from its normalised copy
           [cls]: the normalisation replaces every argument of an unknown by a
           fresh variable and an equation, which hides the offsets *)
        let cls0 =
          Set.Poly.map (Problem.formulas_of APCSP.problem)
            ~f:
              (Tuple2.uncurry
              @@ Logic.ExtTerm.to_old_fml (Problem.senv_of APCSP.problem))
        in
        Set.fold cls0 ~init:Set.Poly.empty ~f:(fun acc phi ->
            let pos_papps, neg_papps =
              if config.memos.parity_pvar_apps_only then
                Formula.pvar_apps_of ~simplifier:Evaluator.simplify phi
              else
                let _, pos, neg =
                  Formula.psym_pvar_apps_of ~simplifier:Evaluator.simplify phi
                in
                (pos, neg)
            in
            let heads = apps_of pos_papps and bodies = apps_of neg_papps in
            let pairs ?(strip = Fn.id) ~ok xs ys =
              List.concat_map xs ~f:(fun (p1, a1) ->
                  List.concat_map ys ~f:(fun (p2, a2) ->
                      if
                        (not (Ident.pvar_equal p1 p2))
                        || List.length a1 <> List.length a2
                      then []
                      else
                        List.filter_mapi (List.zip_exn a1 a2)
                          ~f:(fun i (t1, t2) ->
                            match const_offset (strip t1) t2 with
                            | Some c when ok c -> Some (p1, i)
                            | _ -> None)))
            in
            let within_premise =
              let rec go = function
                | [] -> []
                | x :: rest -> pairs ~ok:(fun _ -> true) [ x ] rest @ go rest
              in
              go bodies
            in
            (* a step's conclusion argument is read through a machine-word
               wrap ([Qual.strip_word_wrap]): [I x => I ((x - 16) erem 2^32)]
               and its one-period form [I x => I (ite(x - 16 < 0, x - 16 +
               2^32, x - 16))] step [x] by 16 as [I x => I (x - 16)] does, and
               a word modulus is even, so the wrap keeps the parity the step
               keeps *)
            let step =
              pairs ~strip:Qual.strip_word_wrap ~ok:Z.is_even heads bodies
            in
            (* the last count is of the steps that only the word-wrap reading
               finds; it is computed only when the trace is on, and a positive
               count is the evidence that the reading acted on this clause *)
            Debug.print
            @@ lazy
                 (let plain = pairs ~ok:Z.is_even heads bodies in
                  sprintf
                    "[parity] clause %s: %d premise pair(s), %d step(s), %d \
                     through a word wrap only"
                    (Formula.str_of phi) (List.length within_premise)
                    (List.length step)
                    (List.count step ~f:(fun s ->
                         not (List.mem plain s ~equal:Stdlib.( = )))));
            Set.union acc (Set.Poly.of_list (within_premise @ step)))
    in
    (* the (unknown, argument position, stride) triples
       [families.offset_modulus] asks for *)
    let modulus_positions =
      let max_modulus = config.families.offset_modulus in
      if max_modulus < 2 then Set.Poly.empty
      else
        let stride t1 t2 =
          if not (Term.is_int_sort (Term.sort_of t1)) then None
          else
            match
              Normalizer.linear_int_monomials_of (Value.Int Z.one)
                (T_int.mk_sub (Qual.strip_word_wrap t1)
                   (Qual.strip_word_wrap t2))
            with
            | monos -> (
                (* the difference is [k + c1 * m1 + ... + cn * mn] over
                   monomials [mi]: both arguments have the same residue modulo
                   the gcd of [k] and the [ci], whatever the [mi] are *)
                let g =
                  Map.Poly.fold monos ~init:(Some Z.zero)
                    ~f:(fun ~key:_ ~data acc ->
                      match (acc, data) with
                      | Some g, Value.Int c -> Some (Z.gcd g c)
                      | _ -> None)
                in
                match g with
                | Some g
                  when Z.geq g (Z.of_int 2) && Z.leq g (Z.of_int max_modulus)
                  ->
                    Some (Z.to_int g)
                | Some g
                  when config.families.stride_zero_residue
                       && Z.gt g (Z.of_int max_modulus)
                       && Z.fits_int g
                       && Z.equal (Z.logand g (Z.pred g)) Z.zero ->
                    Some (Z.to_int g)
                | _ -> None)
            | exception exn_ when not (Common.Timer.is_async exn_) -> None
        in
        let apps_of atoms =
          List.filter_map atoms ~f:(function
            | Atom.App (Predicate.Var (pv, _), args, _) -> Some (pv, args)
            | _ -> None)
        in
        (* read from the problem as given: the normalised copy replaces every
           argument of an unknown by a fresh variable, which hides the stride *)
        let clauses =
          Set.to_list (Problem.formulas_of APCSP.problem)
          |> List.map ~f:(fun (senv, phi) ->
              let phi =
                Logic.ExtTerm.to_old_fml
                  (Problem.senv_of APCSP.problem)
                  senv phi
              in
              let atomics, pos_papps, neg_papps =
                Formula.psym_pvar_apps_of ~simplifier:Evaluator.simplify phi
              in
              (atomics, apps_of pos_papps, apps_of neg_papps))
        in
        let stepping =
          List.fold clauses ~init:Set.Poly.empty
            ~f:(fun acc (_, heads, bodies) ->
              List.fold heads ~init:acc ~f:(fun acc (p1, a1) ->
                  List.fold bodies ~init:acc ~f:(fun acc (p2, a2) ->
                      if
                        (not (Ident.pvar_equal p1 p2))
                        || List.length a1 <> List.length a2
                      then acc
                      else
                        List.foldi (List.zip_exn a1 a2) ~init:acc
                          ~f:(fun i acc (t1, t2) ->
                            match stride t1 t2 with
                            | Some c -> Set.add acc (p1, i, c)
                            | None -> acc))))
        in
        if not config.families.stride_related then stepping
        else
          (* the least set of positions that holds the stepping ones and is
             closed under: in one clause, a variable held at a position of
             the set, the variables an atom of the pure part mentions
             together with it, and the integer positions those variables are
             held at.  Positions and strides are finitely many, so it ends. *)
          let int_arg t = Term.is_int_sort (Term.sort_of t) in
          let round acc =
            List.fold clauses ~init:acc ~f:(fun acc (atomics, heads, bodies) ->
                let apps = heads @ bodies in
                let seeds =
                  List.concat_map apps ~f:(fun (p, args) ->
                      List.concat_mapi args ~f:(fun i t ->
                          if not (int_arg t) then []
                          else
                            Set.to_list acc
                            |> List.filter_map ~f:(fun (q, j, c) ->
                                if Ident.pvar_equal p q && i = j then Some c
                                else None)
                            |> List.concat_map ~f:(fun c ->
                                List.map
                                  (Set.to_list (Term.tvs_of t))
                                  ~f:(fun x -> (x, c)))))
                  |> Set.Poly.of_list
                in
                if Set.is_empty seeds then acc
                else
                  let groups = List.map atomics ~f:(fun a -> Atom.tvs_of a) in
                  let rec close vs =
                    let vs' =
                      List.fold groups ~init:vs ~f:(fun vs g ->
                          Set.fold vs ~init:vs ~f:(fun vs (x, c) ->
                              if Set.mem g x then
                                Set.union vs
                                  (Set.Poly.map g ~f:(fun y -> (y, c)))
                              else vs))
                    in
                    if Set.length vs' = Set.length vs then vs else close vs'
                  in
                  let vs = close seeds in
                  List.fold apps ~init:acc ~f:(fun acc (p, args) ->
                      List.foldi args ~init:acc ~f:(fun i acc t ->
                          if not (int_arg t) then acc
                          else
                            let xs = Term.tvs_of t in
                            Set.fold vs ~init:acc ~f:(fun acc (x, c) ->
                                if Set.mem xs x then Set.add acc (p, i, c)
                                else acc))))
          in
          let rec fix acc =
            let acc' = round acc in
            if Set.length acc' = Set.length acc then acc else fix acc'
          in
          fix stepping
    in
    (* a census line per offered word bound, read by nothing: with
       [COAR_WORD_SUM_CENSUS] set, [families.conserved_sums_word_bound] prints
       the unknown, the two positions and the modulus of each atom it adds,
       and [word-sum-scan] each time it has read the pairs (the run reached
       the family) *)
    let word_sum_census = Option.is_some (Sys.getenv "COAR_WORD_SUM_CENSUS") in
    (* the pairs [families.conserved_sums] asks for: (unknown, position,
       position, a, b, zero, word moduli), the term [a * x_i - b * x_j], whether
       it is kept at zero, and the moduli [conserved_sums_word_bound] bounds a
       plain sum by (empty on every other pair) *)
    let sum_positions =
      if not config.families.conserved_sums then Set.Poly.empty
      else
        let offset t1 t2 =
          if not (Term.is_int_sort (Term.sort_of t1)) then None
          else
            match
              Normalizer.linear_int_monomials_of (Value.Int Z.one)
                (T_int.mk_sub (Qual.strip_word_wrap t1)
                   (Qual.strip_word_wrap t2))
            with
            | monos
              when Map.Poly.for_alli monos ~f:(fun ~key ~data:_ ->
                       Option.is_none key) -> (
                match Map.Poly.find monos None with
                | Some (Value.Int c) when not (Z.equal c Z.zero) -> Some c
                | _ -> None)
            | _ -> None
            | exception exn_ when not (Common.Timer.is_async exn_) -> None
        in
        (* [t1] and [t2] differ by an amount that is not a constant (zero
           included) *)
        let moves t1 t2 =
          Term.is_int_sort (Term.sort_of t1)
          &&
          match
            Normalizer.linear_int_monomials_of (Value.Int Z.one)
              (T_int.mk_sub (Qual.strip_word_wrap t1) (Qual.strip_word_wrap t2))
          with
          | monos ->
              Map.Poly.existsi monos ~f:(fun ~key ~data:_ -> Option.is_some key)
          | exception exn_ when not (Common.Timer.is_async exn_) -> false
        in
        let apps_of atoms =
          List.filter_map atoms ~f:(function
            | Atom.App (Predicate.Var (pv, _), args, _) -> Some (pv, args)
            | _ -> None)
        in
        Set.to_list (Problem.formulas_of APCSP.problem)
        |> List.concat_map ~f:(fun (senv, phi) ->
            let phi =
              Logic.ExtTerm.to_old_fml (Problem.senv_of APCSP.problem) senv phi
            in
            let pos_papps, neg_papps =
              Formula.pvar_apps_of ~simplifier:Evaluator.simplify phi
            in
            List.concat_map (apps_of pos_papps) ~f:(fun (p1, a1) ->
                List.concat_map (apps_of neg_papps) ~f:(fun (p2, a2) ->
                    if
                      (not (Ident.pvar_equal p1 p2))
                      || List.length a1 <> List.length a2
                    then []
                    else
                      (* the constant strides of each position, one for each
                         branch of a conditional value the conclusion
                         argument is *)
                      let rec leaves depth t =
                        match Qual.strip_word_wrap t with
                        | Term.FunApp (T_bool.IfThenElse, [ _; a; b ], _)
                          when depth < 4 ->
                            leaves (depth + 1) a @ leaves (depth + 1) b
                        | t -> [ t ]
                      in
                      (* the word moduli of the wraps [leaves] removes on its
                         way down [t], with [families.conserved_sums_word_bound]
                         only *)
                      let rec wrap_moduli depth t =
                        if not config.families.conserved_sums_word_bound then []
                        else
                          let u, m = Qual.strip_word_wrap_modulus t in
                          Option.to_list m
                          @
                          match u with
                          | Term.FunApp (T_bool.IfThenElse, [ _; a; b ], _)
                            when depth < 4 ->
                              wrap_moduli (depth + 1) a
                              @ wrap_moduli (depth + 1) b
                          | _ -> []
                      in
                      let steps =
                        List.concat_mapi (List.zip_exn a1 a2)
                          ~f:(fun i (t1, t2) ->
                            let moduli = wrap_moduli 0 t1 @ wrap_moduli 0 t2 in
                            List.filter_map (leaves 0 t1) ~f:(fun t1 ->
                                Option.map (offset t1 t2) ~f:(fun c ->
                                    (i, c, moduli))))
                      in
                      (* the integer positions this clause changes by an
                         amount that is not a constant *)
                      let moved =
                        List.filter_mapi (List.zip_exn a1 a2)
                          ~f:(fun j (t1, t2) ->
                            if
                              Term.is_int_sort (Term.sort_of t2)
                              && List.exists (leaves 0 t1) ~f:(fun t1 ->
                                  moves t1 t2)
                            then Some j
                            else None)
                      in
                      (* [families.proportional_steps]: each integer
                         position's change as a linear sum, an association
                         list from the monomial (none for the constant) to its
                         non-zero integer coefficient, sorted *)
                      let bound = config.families.proportional_steps in
                      let deltas =
                        if bound < 1 then []
                        else
                          List.concat_mapi (List.zip_exn a1 a2)
                            ~f:(fun i (t1, t2) ->
                              if not (Term.is_int_sort (Term.sort_of t2)) then
                                []
                              else
                                List.filter_map (leaves 0 t1) ~f:(fun t1 ->
                                    match
                                      Normalizer.linear_int_monomials_of
                                        (Value.Int Z.one)
                                        (T_int.mk_sub (Qual.strip_word_wrap t1)
                                           (Qual.strip_word_wrap t2))
                                    with
                                    | monos -> (
                                        let cs =
                                          List.map (Map.Poly.to_alist monos)
                                            ~f:(function
                                            | k, Value.Int c -> Some (k, c)
                                            | _ -> None)
                                        in
                                        match Option.all cs with
                                        | Some cs -> (
                                            match
                                              List.filter cs ~f:(fun (_, c) ->
                                                  not (Z.equal c Z.zero))
                                            with
                                            | [] -> None
                                            | cs -> Some (i, cs))
                                        | None -> None)
                                    | exception exn_
                                      when not (Common.Timer.is_async exn_) ->
                                        None))
                      in
                      let proportional =
                        List.concat_map deltas ~f:(fun (i, di) ->
                            List.filter_map deltas ~f:(fun (j, dj) ->
                                if i >= j || List.length di <> List.length dj
                                then None
                                else
                                  let ci = snd (List.hd_exn di)
                                  and cj = snd (List.hd_exn dj) in
                                  let g = Z.gcd ci cj in
                                  (* a * d_i = b * d_j, a > 0 *)
                                  let a = Z.div cj g and b = Z.div ci g in
                                  let a, b =
                                    if Z.sign a < 0 then (Z.neg a, Z.neg b)
                                    else (a, b)
                                  in
                                  let constant =
                                    List.for_all di ~f:(fun (k, _) ->
                                        Option.is_none k)
                                  in
                                  if
                                    Z.gt a (Z.of_int bound)
                                    || Z.gt (Z.abs b) (Z.of_int bound)
                                    || constant && Z.equal a Z.one
                                       && Z.equal (Z.abs b) Z.one
                                    || not
                                         (List.for_all2_exn di dj
                                            ~f:(fun (k1, c1) (k2, c2) ->
                                              Stdlib.( = ) k1 k2
                                              && Z.equal (Z.mul a c1)
                                                   (Z.mul b c2)))
                                  then None
                                  else Some (p1, i, j, Z.to_int a, Z.to_int b, true, [])))
                      in
                      proportional
                      @ List.concat_map steps ~f:(fun (i, ci, mi) ->
                          List.filter_map steps ~f:(fun (j, cj, mj) ->
                              if i < j && Z.equal (Z.add ci cj) Z.zero then
                                Some
                                  ( p1,
                                    i,
                                    j,
                                    1,
                                    -1,
                                    false,
                                    List.dedup_and_sort ~compare:Z.compare
                                      (mi @ mj) )
                              else if
                                config.families.conserved_differences && i < j
                                && Z.equal ci cj
                              then Some (p1, i, j, 1, 1, false, [])
                              else None)
                          @
                          if config.families.counter_sums then
                            List.filter_map moved ~f:(fun j ->
                                if i = j then None
                                else Some (p1, min i j, max i j, 1, -1, false, []))
                          else []))))
        |> Set.Poly.of_list
        |> fun pairs ->
        if word_sum_census && config.families.conserved_sums_word_bound then
          eprintf "[word-sum-scan] pairs=%d\n%!" (Set.length pairs);
        pairs
    in
    (* [families.store_readbacks]: for each unknown and array position, the
       cells its conclusion arguments write, each as (index, value, the
       application's variable arguments with their positions) *)
    let store_cells =
      if not config.families.store_readbacks then []
      else
        Set.to_list (Problem.formulas_of APCSP.problem)
        |> List.concat_map ~f:(fun (senv, phi) ->
            let phi =
              Logic.ExtTerm.to_old_fml (Problem.senv_of APCSP.problem) senv phi
            in
            let pos_papps, _ =
              Formula.pvar_apps_of ~simplifier:Evaluator.simplify phi
            in
            List.concat_map pos_papps ~f:(function
              | Atom.App (Predicate.Var (p, _), args, _) ->
                  let held =
                    List.filter_mapi args ~f:(fun j -> function
                      | Term.Var (y, _, _) -> Some (y, j)
                      | _ -> None)
                  in
                  let scope = Set.Poly.of_list (List.map held ~f:fst) in
                  let rec writes = function
                    | Term.FunApp (T_array.AStore _, [ a; i; v ], _) ->
                        (i, v) :: writes a
                    | _ -> []
                  in
                  List.concat_mapi args ~f:(fun k t ->
                      List.filter_map (writes t) ~f:(fun (i, v) ->
                          if
                            Set.is_subset
                              (Set.union (Term.tvs_of i) (Term.tvs_of v))
                              ~of_:scope
                          then Some (p, k, i, v, held)
                          else None))
              | _ -> []))
    in
    let count = ref 0 in
    Set.fold cls ~init:Set.Poly.empty ~f:(fun acc phi ->
        ExtractCensus.clause phi acc @@ fun acc ->
        count := !count + 1;
        Debug.print
        @@ lazy
             (sprintf "extracting from %s clause (out of %d): %s"
                (Ordinal.string_of @@ Ordinal.make !count)
                (Set.length cls) (Formula.str_of phi));
        if print_log then
          print_endline @@ sprintf "extract phi: %s" @@ Formula.str_of phi;
        let atomics, pos_papps, neg_papps =
          Common.PhaseTime.with_phase "apps" @@ fun () ->
          Formula.psym_pvar_apps_of ~simplifier:Evaluator.simplify phi
        in
        (* a variable of an atom that is not free in the clause is bound by a
           quantifier inside it *)
        let clause_fvs = Formula.tvs_of phi in
        let pos_papp_tvs =
          List.map pos_papps ~f:(fun a -> (a, Atom.term_sort_env_of (*ToDo*) a))
        in
        let neg_papp_tvs =
          List.map neg_papps ~f:(fun a -> (a, Atom.term_sort_env_of (*ToDo*) a))
        in
        let bvs =
          Set.Poly.union_list @@ List.map ~f:snd @@ pos_papp_tvs @ neg_papp_tvs
        in
        if print_log then
          print_endline @@ sprintf "bvs: %s"
          @@ String.concat_map_set ~sep:", " bvs ~f:(fst >> Ident.name_of_tvar);
        let sel_sub =
          selector_subst_of_clause atomics (Set.Poly.map bvs ~f:fst)
        in
        (* the (application, canonical atom) pairs instantiated so far in
           this clause ([memos.instantiate_quals]) *)
        let inst_seen = Hashtbl.PolyDeep.create () in
        (* Which clause variables index a read of an array that an unknown of
           this clause is applied to, and where those reads are.  This is a
           property of the CLAUSE and not of the atom being lifted: [0 <= j]
           says nothing about an array by itself, and what makes it a statement
           about a cell is that [j] indexes [a] somewhere in the same clause.
           Only integer indices and integer elements are collected, because
           that is the shape of the cell columns a template generates today. *)
        let bvars = Set.Poly.map bvs ~f:fst in
        (* The array a read is of need not be a variable: a clause derived
           from a program with structured values writes [select (proj x) i],
           where the array is a field of an argument.  The read is kept when
           that access path starts at a variable the unknowns are applied to,
           and the columns are then named for the path -- the same name the
           template gives them, which is the only thing making the two halves
           of this mechanism talk about the same array. *)
        let rec access_path t =
          match t with
          | Term.Var (a, _, _) -> if Set.mem bvars a then Some (a, []) else None
          | Term.FunApp (T_dt.DTSel (name, _, _), [ arg ], _) ->
              Option.map (access_path arg) ~f:(fun (a, sels) -> (a, sels @ [ name ]))
          | _ -> None
        in
        let cell_reads =
          if not lifts then Set.Poly.empty
          else
            Set.Poly.filter_map
              (Formula.filtered_terms_of ~f:T_array.is_select phi)
              ~f:(function
                | Term.FunApp (T_array.ASelect (si, se), [ arr; idx ], _) as t
                  when Term.is_int_sort si && Term.is_int_sort se -> (
                    match access_path arr with
                    | Some (a, sels) ->
                        Some (Ident.Tvar (CellQual.path_name a sels), idx, t)
                    | None -> None)
                | _ -> None)
        in
        (* the sequence reads of this clause, collected the same way; see
           [CellQual.seq_nth_read] for what makes a read eligible *)
        let seq_reads =
          if not (lifts && config.families.lift.seq_nth) then Set.Poly.empty
          else
            Set.Poly.filter_map
              (Formula.filtered_terms_of ~f:T_seq.is_nth phi)
              ~f:(CellQual.seq_nth_read ~access_path)
        in
        let cell_reads = Set.union cell_reads seq_reads in
        (* a lifted qualifier may not keep a sequence read, which would be one
           without the range premise; only checked with the switch on, so that
           the array liftings are unchanged without it *)
        let keeps_seq_read_atom atm =
          config.families.lift.seq_nth && CellQual.mentions_seq_read_atom atm
        in
        let keeps_seq_read_atom_formula q =
          config.families.lift.seq_nth && CellQual.mentions_seq_read q
        in
        (* The equalities relating an unknown's sequence arguments by a write
           this clause performs; see [CellQual.seq_store_equalities]. *)
        let acc =
          if not config.families.seq_store_equalities then acc
          else
            let stores =
              Set.to_list @@ Formula.filtered_terms_of ~f:T_seq.is_store phi
            in
            if List.is_empty stores then acc
            else
              List.fold (pos_papp_tvs @ neg_papp_tvs) ~init:acc
                ~f:(fun acc (pa, pftv) ->
                  List.fold
                    (CellQual.seq_store_equalities ~args:(Set.to_list pftv)
                       stores)
                    ~init:acc
                    ~f:(fun acc q ->
                      Debug.print
                      @@ lazy
                           (sprintf "sequence write qualifier of %s: %s"
                              (Atom.str_of pa) (Formula.str_of q));
                      Set.add acc (pa, q)))
        in
        (* the out-of-scope variables that a cell's index column can stand for,
           each with the arrays it indexes *)
        let cell_index_vars =
          Set.fold cell_reads ~init:Map.Poly.empty ~f:(fun acc (a, idx, _) ->
              match idx with
              | Term.Var (j, _, _) when not (Set.mem bvars j) ->
                  Map.Poly.update acc j ~f:(function
                    | None -> Set.Poly.singleton a
                    | Some s -> Set.add s a)
              | _ -> acc)
        in
        (* the clause's disjunction about one cell, offered whole to the
           unknowns applied to the array (see [CellQual.clause_cell_disjunctions]) *)
        let acc =
          if not config.families.lift.clause_cell_disjunctions then acc
          else
            List.fold
              (CellQual.clause_cell_disjunctions ~bvars
                 ~reads:(Set.to_list cell_reads) phi)
              ~init:acc
              ~f:(fun acc (a, q) ->
                if keeps_seq_read_atom_formula q then acc
                else
                  let base =
                    Ident.Tvar
                      (List.hd_exn @@ String.split ~on:'.' (Ident.name_of_tvar a))
                  in
                  List.fold (pos_papp_tvs @ neg_papp_tvs) ~init:acc
                    ~f:(fun acc (pa, pftv) ->
                      if not (Set.mem (Set.Poly.map pftv ~f:fst) base) then acc
                      else (
                        Debug.print
                        @@ lazy
                             (sprintf
                                "clause cell disjunction of %s: %s"
                                (Atom.str_of pa) (Formula.str_of q));
                        Set.add acc (pa, q))))
        in
        (* (* assume that [phi] is alpha-renamed *)
           let lenv = Formula.let_env_of phi in *)
        Common.PhaseTime.with_phase "atoms" @@ fun () ->
        List.fold atomics ~init:acc ~f:(fun acc atomic ->
            let tvs = Atom.sort_env_of atomic in
            if print_log then (
              print_endline @@ sprintf "extract atom: %s" @@ Atom.str_of atomic;
              print_endline @@ sprintf "tvs: %s"
              @@ String.concat_map_set ~sep:", " tvs
                   ~f:(fst >> Ident.name_of_tvar));
            let fvs = Set.diff tvs bvs in
            (* An atom under a quantifier *inside* the clause -- the premise
               [forall c. p(c) \/ p(c + 1)] of a specification, say -- mentions
               the bound variable and nothing the unknown is applied to, so the
               test below drops it and the hypothesis space never contains a
               qualifier about that predicate.  The obligation it supports is at
               the clause's own index, so the atom instantiated at the unknown's
               arguments is exactly the qualifier that is missing: from
               [p(c)] and [p(c + 1)] with [c := x1] come [x2[x1]] and
               [x2[x1 + 1]].  Instantiating is always safe -- a qualifier is a
               candidate building block, and every candidate is validated -- so
               the only cost is a larger hypothesis space, which is why the
               atom's other variables must already be the unknown's arguments
               and why the number of bound variables is capped. *)
            let acc =
              Common.PhaseTime.with_phase "instantiate" @@ fun () ->
              if (not config.families.instantiate_quantified) || Set.is_empty tvs
              then acc
              else
                let qvs =
                  Set.filter tvs ~f:(fst >> Set.mem clause_fvs >> not)
                in
                if Set.is_empty qvs then acc
                else if Set.length qvs > 2 then (
                  Debug.print
                  @@ lazy
                       (sprintf
                          "dropping %s: %d variables bound inside the clause, \
                           more than the two this instantiates"
                          (Atom.str_of atomic) (Set.length qvs));
                  acc)
                else
                  (* [memos.instantiate_quals]: the instances of [atomic] at
                     [pa] depend on [atomic] only up to a renaming of [qvs],
                     since each bound variable ranges independently over the
                     arguments of its sort; so an atom equal to one already
                     instantiated at [pa] once its bound variables are named
                     canonically (in the order of [qvs]) adds nothing *)
                  let canon =
                    lazy
                      (Atom.subst
                         (Map.Poly.of_alist_exn
                         @@ List.mapi (Set.to_list qvs) ~f:(fun i (v, sort) ->
                                ( v,
                                  Term.mk_var
                                    (Ident.Tvar (sprintf "#iq%d" i))
                                    sort )))
                         atomic)
                  in
                  List.fold (pos_papp_tvs @ neg_papp_tvs) ~init:acc
                    ~f:(fun acc (pa, pftv) ->
                      let args = Set.Poly.map pftv ~f:fst in
                      if
                        config.memos.instantiate_quals
                        && not
                             (ExtractCensus.first_instance inst_seen
                                (pa, Lazy.force canon))
                      then acc
                      else if
                        (* everything but the bound variables must already be an
                           argument of this unknown *)
                        Fn.non
                          (Set.is_subset
                             ~of_:(Set.union args @@ Set.Poly.map qvs ~f:fst))
                          (Set.Poly.map tvs ~f:fst)
                      then acc
                      else
                        let subs =
                          Set.fold qvs ~init:[ Map.Poly.empty ]
                            ~f:(fun subs (v, sort) ->
                              List.concat_map subs ~f:(fun sub ->
                                  List.filter_map (Set.to_list pftv)
                                    ~f:(fun (a, asort) ->
                                      if Stdlib.(sort = asort) then
                                        Some
                                          (Map.Poly.set sub ~key:v
                                             ~data:(Term.mk_var a sort))
                                      else None)))
                        in
                        List.fold subs ~init:acc ~f:(fun acc sub ->
                            if Map.Poly.is_empty sub then acc
                            else
                              let atm = Atom.subst sub atomic in
                              if
                                Set.is_subset (Atom.tvs_of atm) ~of_:args
                                && Set.is_empty
                                   @@ Set.inter args
                                        (Set.concat_map (Atom.div_rem_of atm)
                                           ~f:(fun (t1, t2) ->
                                             Set.union (Term.fvs_of t1)
                                               (Term.fvs_of t2)))
                              then Set.add acc (pa, Evaluator.simplify_atom atm)
                              else acc))
            in
            (* Lift an atom about an array's CONTENTS to one about that
               array's cell columns.  The ordinary rule below keeps an atom
               only when every variable it mentions is an argument of an
               unknown here, so the atoms that say what an array holds are
               exactly the ones it drops: in
               [0 <= j /\ j <= i /\ I(a, i, bound) /\ a[j] > bound => bot]
               the invariant takes [a], [i] and [bound] and the three atoms
               that state the obligation all mention [j].  A predicate whose
               parameters carry (index, value) cells can state them about a
               cell, and the rewriting is a renaming: [j] IS the cell's index,
               so [0 <= #cidx], [#cidx <= i] and [#cval > bound] come out
               without any equation relating the two. *)
            let acc =
              Common.PhaseTime.with_phase "lift" @@ fun () ->
              if not lifts then acc
              else
                (* [a] names an access path, so the unknown to offer the
                   qualifier to is the one applied to the variable that path
                   starts at *)
                let unknowns_with a =
                  let base =
                    Ident.Tvar
                      (List.hd_exn
                      @@ String.split ~on:'.' (Ident.name_of_tvar a))
                  in
                  List.filter (pos_papp_tvs @ neg_papp_tvs) ~f:(fun (_, pftv) ->
                      Set.mem (Set.Poly.map pftv ~f:fst) base)
                in
                let emit acc a lifted =
                  List.fold (unknowns_with a) ~init:acc ~f:(fun acc (pa, _) ->
                      Debug.print
                      @@ lazy
                           (sprintf "lifted %s to a cell qualifier of %s: %s"
                              (Atom.str_of atomic) (Atom.str_of pa)
                              (Formula.str_of lifted));
                      Set.add acc (pa, lifted))
                in
                let acc =
                  let max_vars =
                    match config.families.lift.index with
                    | Off -> None
                    | Lift { max_vars } -> Some max_vars
                  in
                  if
                    Option.is_none max_vars || Set.is_empty fvs
                    || Set.length fvs > Option.value_exn max_vars
                  then acc
                  else
                    (* every out-of-scope variable of the atom must be a read
                       index, and of one array in common *)
                    match
                      Set.fold fvs ~init:None ~f:(fun acc (v, _) ->
                          let here =
                            Option.value ~default:Set.Poly.empty
                            @@ Map.Poly.find cell_index_vars v
                          in
                          match acc with
                          | None -> Some here
                          | Some s -> Some (Set.inter s here))
                    with
                    | None -> acc
                    | Some arrays ->
                        Set.fold arrays ~init:acc ~f:(fun acc a ->
                            let atm =
                              Atom.map_term_no_binders atomic ~f:(function
                                | Term.FunApp
                                    ( T_array.ASelect _,
                                      [ Term.Var (a', _, _); Term.Var (j, _, _) ],
                                      _ )
                                  when Ident.tvar_equal a a'
                                       && Set.exists fvs
                                            ~f:(fst >> Ident.tvar_equal j) ->
                                    CellQual.val_term a T_int.SInt
                                | t -> t)
                            in
                            (* the sequence reads of [a] at an out-of-scope
                               index become the value column too, and the
                               out-of-scope variables become the index column;
                               with no sequence read collected this is the
                               renaming alone *)
                            let atm =
                              CellQual.lift_seq_index_atom
                                ~reads:(Set.to_list seq_reads)
                                ~out_of_scope:
                                  (List.map (Set.to_list fvs) ~f:fst)
                                a atm
                            in
                            (* a read at a term this predicate cannot name, or
                               a second out-of-scope variable that is not an
                               index, leaves a variable behind; such an atom
                               says nothing the template could evaluate.  A
                               sequence read left behind would be one without
                               its range premise. *)
                            if
                              Set.exists (Atom.tvs_of atm) ~f:(fun v ->
                                  (not (Set.mem bvars v))
                                  && not (CellQual.is_placeholder v))
                              || keeps_seq_read_atom atm
                            then acc
                            else emit acc a @@ Evaluator.simplify_atom atm)
                in
                (* The guarded form: an atom that reads an in-scope array at a
                   term the predicate already takes is a qualifier as it
                   stands, but a celled example carries no array to read, so
                   the same fact has to be available about a cell. *)
                if (not config.families.lift.read) || not (Set.is_empty fvs) then
                  acc
                else
                  let here =
                    Atom.filtered_terms_of
                      ~f:(fun t ->
                        T_array.is_select t
                        || (config.families.lift.seq_nth && T_seq.is_nth t))
                      atomic
                  in
                  (* Every read in the atom is replaced at once, one per
                     array, and the guards are conjoined.  Replacing them one
                     at a time leaves the other arrays' reads standing in the
                     result, which a celled row cannot evaluate -- and it loses
                     the only shape that relates two arrays.  An invariant that
                     says "this slice is that one from index i on" is exactly
                     [s[0] = slice[i]] generalised, and as a cell qualifier
                     that is
                     [#cidx@s = 0 /\ #cidx@slice = i => #cval@s = #cval@slice]:
                     a statement about two arrays' columns together, which no
                     family generated from the parameters alone produces. *)
                  let mine =
                    Set.filter cell_reads ~f:(fun (_, _, t) -> Set.mem here t)
                  in
                  if Set.is_empty mine then acc
                  else
                    let atm =
                      Atom.map_term_no_binders atomic ~f:(fun t' ->
                          match
                            Set.find mine ~f:(fun (_, _, t) -> Stdlib.(t' = t))
                          with
                          | Some (a, _, _) -> CellQual.val_term a T_int.SInt
                          | None -> t')
                    in
                    let guard =
                      Formula.and_of @@ List.map (Set.to_list mine)
                        ~f:(fun (a, idx, _) ->
                          Formula.eq (CellQual.idx_term a) idx)
                    in
                    let lifted =
                      Formula.mk_imply guard (Formula.mk_atom atm)
                    in
                    (* a sequence read that was not collected -- one of a
                       sequence no unknown here reaches, or of non-integer
                       elements -- would stay in the result without its range
                       premise *)
                    if keeps_seq_read_atom atm then acc
                    else
                      (* offered to every array it mentions, since it is about
                         all of them together *)
                      Set.fold mine ~init:acc ~f:(fun acc (a, _, _) ->
                          emit acc a lifted)
            in
            (* let tvs, fvs, cond =
                 mk_let_to_cond Set.Poly.empty bvs fvs tvs lenv
               in
               print_endline @@ "fvs: "
               ^ String.concat_map_set ~sep:", " fvs ~f:(fst >> Ident.name_of_tvar);
               print_endline @@ "cond: " ^ Formula.str_of cond; *)
            let mentions_an_unknown =
              Fn.non Set.is_empty
              @@ Set.inter (Set.Poly.map ~f:fst tvs)
                   (Map.key_set @@ Problem.senv_of pcsp)
            in
            (* [fvs] is what this atom does not share with any unknown
               application, so [tvs = fvs] means the atom and the unknowns have
               no variable in common and no qualifier can be built from it.
               Silently dropping such an atom is how a premise stated only under
               a quantifier came to contribute nothing at all, so say it. *)
            let unrelated_to_every_unknown = Set.is_subset tvs ~of_:fvs in
            if mentions_an_unknown || unrelated_to_every_unknown then (
              (* the atom may still be about an argument, written in terms of
                 that argument's parts; see [selector_subst_of_clause] *)
              let recovered =
                if mentions_an_unknown || Map.Poly.is_empty sel_sub then []
                else
                  let atm = Atom.subst sel_sub atomic in
                  let atvs = Atom.tvs_of atm in
                  if Set.is_empty atvs then []
                  else
                    List.filter_map (pos_papp_tvs @ neg_papp_tvs)
                      ~f:(fun (pa, pftv) ->
                        if
                          Set.is_subset atvs ~of_:(Set.Poly.map pftv ~f:fst)
                        then Some (pa, Evaluator.simplify_atom atm)
                        else None)
              in
              (* A ground atom belongs to no particular argument, so when the
                 theory leaves its value open it is offered to every unknown
                 applied in this clause rather than to one of them. *)
              let recovered_ground =
                if
                  (not config.families.ground_open_terms)
                  || mentions_an_unknown
                  || (not @@ Set.is_empty tvs)
                  || (not
                      @@ ClauseOld.interpretation_dependent
                           (Formula.mk_atom atomic))
                then []
                else
                  List.map (pos_papp_tvs @ neg_papp_tvs) ~f:(fun (pa, _) ->
                      (pa, Evaluator.simplify_atom atomic))
              in
              if unrelated_to_every_unknown && not mentions_an_unknown then
                Debug.print
                @@ lazy
                     (match (recovered, recovered_ground) with
                     | (_, phi) :: _, _ ->
                         sprintf
                           "qualifier from %s through the parts of an \
                            argument: %s"
                           (Atom.str_of atomic) (Formula.str_of phi)
                     | [], (_, phi) :: _ ->
                         sprintf
                           "qualifier from %s as a ground fact the theory \
                            leaves open, offered to every unknown here: %s"
                           (Atom.str_of atomic) (Formula.str_of phi)
                     | [], [] ->
                         sprintf
                           "no qualifier from %s: %s"
                           (Atom.str_of atomic)
                           (if Set.is_empty tvs then
                              "it is ground, and the theory fixes its value, \
                               so it separates no two examples"
                            else
                              sprintf
                                "none of its variables (%s) is an argument \
                                 of an unknown here"
                                (String.concat_map_set ~sep:", " tvs
                                   ~f:(fst >> Ident.name_of_tvar))));
              Set.union acc @@ Set.Poly.of_list (recovered @ recovered_ground))
            else
              (* what follows depends on the atom alone and not on the
                 application [pa] it is offered to: whether no variable it
                 does not share with the unknowns occurs in a division, and
                 the quantified qualifier built from it.  With
                 [extract_atom_quals_once] each is computed once per atom
                 rather than once per application; the values are the same,
                 since both are functions of [atomic] and [fvs] *)
              let once f =
                if config.memos.extract_atom_quals_once then
                  let v = lazy (f ()) in
                  fun () -> Lazy.force v
                else f
              in
              let div_free =
                once (fun () ->
                    Set.is_empty
                    @@ Set.inter (Set.Poly.map ~f:fst fvs)
                         (Set.concat_map (Atom.div_rem_of atomic)
                            ~f:(fun (t1, t2) ->
                              Set.union (Term.fvs_of t1) (Term.fvs_of t2))))
              in
              let exi_atm =
                once (fun () ->
                    ExtractCensus.built ();
                    let cnt = ref 0 in
                    Formula.aconv_tvar_norm (fun () ->
                        cnt := !cnt + 1;
                        Ident.Tvar ("#q" ^ string_of_int !cnt))
                    @@ Formula.exists (Set.to_list fvs)
                    @@ Evaluator.simplify (*Formula.mk_and cond @@*)
                    @@
                    (* an atom with no negated symbol (an IEEE comparison or
                       classification, false at NaN) is negated by [not] *)
                    match Atom.negate atomic with
                    | None -> Formula.mk_neg (Formula.mk_atom atomic)
                    | Some neg_atom -> Formula.mk_atom neg_atom)
              in
              let uni_atm =
                once (fun () ->
                    ExtractCensus.built ();
                    let cnt = ref 0 in
                    Formula.aconv_tvar_norm (fun () ->
                        cnt := !cnt + 1;
                        Ident.Tvar ("#q" ^ string_of_int !cnt))
                    @@ Formula.forall (Set.to_list fvs)
                    @@ Evaluator.simplify
                    @@
                    (*Formula.mk_imply cond @@*)
                    Formula.mk_atom atomic)
              in
              let acc =
                List.fold pos_papp_tvs ~init:acc ~f:(fun acc (pa, pftv) ->
                    if
                      Set.is_subset tvs ~of_:(Set.union pftv fvs)
                      && div_free ()
                    then (
                      if print_log then
                        print_endline
                        @@ sprintf "pos atom (%d): %s" (Atom.ast_size atomic)
                        @@ Atom.str_of atomic;
                      let atm = exi_atm () in
                      if print_log then
                        Debug.print
                        @@ lazy (sprintf "exi atomic: %s" @@ Formula.str_of atm);
                      Set.add acc (pa, atm))
                    else acc)
              in
              List.fold neg_papp_tvs ~init:acc ~f:(fun acc (pa, pftv) ->
                  if
                    Set.is_subset tvs ~of_:(Set.union pftv fvs)
                    && div_free ()
                  then (
                    if print_log then
                      print_endline
                      @@ sprintf "neg atom (%d): %s" (Atom.ast_size atomic)
                      @@ Atom.str_of atomic;
                    let atm = uni_atm () in
                    if print_log then
                      Debug.print
                      @@ lazy (sprintf "uni atomic: %s" @@ Formula.str_of atm);
                    Set.add acc (pa, atm))
                  else acc)))
    |> ExtractCensus.pairs
    |> (fun pairs ->
    Common.PhaseTime.with_phase "group" (fun () ->
        Set.group_by pairs ~equiv:(fun (pa1, _) (pa2, _) ->
            Ident.pvar_equal (Atom.pvar_of pa1) (Atom.pvar_of pa2))))
    |> List.map ~f:(fun lst ->
        let pvar, sorts =
          match Set.choose lst with
          | None -> failwith "each group must contains at least one term"
          | Some (Atom.App (Predicate.Var (pv, ss), _, _), _) -> (pv, ss)
          | Some (_, _) -> assert false
        in
        let params = sort_env_list_of_sorts sorts in
        let extracted_quals =
          Set.Poly.filter_map lst ~f:(function
            | Atom.App (_, args, _), atomic -> (
                (* args are assumed to be distinct variables
                      ohterwise no qualifier is extracted *)
                try
                  let tvars =
                    List.map args ~f:(function
                      | Term.Var (x, _, _) -> x
                      | term ->
                          failwith
                          @@ sprintf "[Generator.extract] invalid term: %s"
                               (Term.str_of term))
                  in
                  let base_index =
                    Map.Poly.of_alist_exn @@ List.mapi tvars ~f:(fun i x -> (x, i))
                  in
                  (* a cell column belongs to the argument its access path
                     starts at, whatever selectors follow *)
                  let index_of_var v =
                    match Map.Poly.find base_index v with
                    | Some i -> Some i
                    | None ->
                        Option.bind (CellQual.split_placeholder v)
                          ~f:(fun (_, base, _) -> Map.Poly.find base_index base)
                  in
                  let ids =
                    Set.Poly.map (Formula.tvs_of atomic) ~f:(fun v ->
                        match index_of_var v with
                        | Some i -> i
                        | None ->
                            failwith
                            @@ sprintf
                                 "[Generator.extract] %s is neither an \
                                  argument nor a column of one"
                                 (Ident.name_of_tvar v))
                  in
                  if print_log then
                    Debug.print
                    @@ lazy
                         (sprintf "qualifier before sub: %s"
                         @@ Formula.str_of atomic);
                  let phi =
                    let tsub =
                      (* the arguments, plus every column this qualifier
                         mentions rebased from the argument its path starts at
                         onto the predicate's parameter *)
                      let arg_to_param =
                        Map.Poly.of_alist_exn
                        @@ List.map2_exn tvars params ~f:(fun x (p, _) -> (x, p))
                      in
                      Map.Poly.of_alist_exn
                      @@ List.zip_exn tvars (Term.of_sort_env params)
                      @ List.filter_map (Set.to_list (Formula.tvs_of atomic))
                          ~f:(fun v ->
                            Option.map
                              (CellQual.rebase_placeholder v ~f:(fun b ->
                                   Map.Poly.find arg_to_param b))
                              ~f:(fun v' ->
                                (v, Term.mk_var v' T_int.SInt)))
                    in
                    Normalizer.normalize @@ Evaluator.simplify
                    @@ Formula.subst tsub atomic
                  in
                  if print_log then
                    Debug.print
                    @@ lazy
                         (sprintf "qualifier after sub: %s"
                         @@ Formula.str_of phi);
                  (* A ground qualifier has the same truth value at every
                     example and so separates none of them -- unless the
                     background theory does not fix that value, in which case
                     it is the one ground fact a solution can need to name as a
                     guard.  This is the same distinction the extraction above
                     makes, and it has to be made twice because a ground atom
                     that survives extraction is discarded again here. *)
                  if
                    Formula.is_ground phi
                    && not
                         (config.families.ground_open_terms
                         && ClauseOld.interpretation_dependent phi)
                  then None
                  else Some (ids, phi)
                with exn_ when not (Common.Timer.is_async exn_) -> None)
            | atom, _ ->
                failwith
                @@ sprintf "[Generator.extract] fail with %s"
                     (Atom.str_of ~priority:20 atom))
        in
        ( pvar,
          Set.Poly.union_list
            [
              extracted_quals;
              (if add_ineqs_for_eqs then
                 Set.concat_map extracted_quals ~f:(fun (ids, phi) ->
                     if Formula.is_eq phi then
                       let t1, t2, _ = Formula.let_eq phi in
                       if T_int.is_sint t1 || T_real.is_sreal t1 then
                         Set.Poly.of_list
                           [
                             (ids, Normalizer.normalize @@ Formula.leq t1 t2);
                             (ids, Normalizer.normalize @@ Formula.geq t1 t2);
                           ]
                       else Set.Poly.empty
                     else Set.Poly.empty)
               else Set.Poly.empty);
              (if config.add_bool then
                 Set.Poly.filter_map (Set.Poly.of_list params) ~f:(fun (x, s) ->
                     if Term.is_bool_sort s then
                       Some (Set.Poly.empty, Formula.of_bool_var x)
                     else None)
               else Set.Poly.empty);
              Set.Poly.of_list
              @@ List.filter_mapi params ~f:(fun i (x, s) ->
                  if
                    Term.is_int_sort s
                    && Set.mem parity_positions (pvar, i)
                  then
                    Some
                      ( Set.Poly.empty,
                        Formula.eq
                          (T_int.mk_rem Value.Euclidean (Term.mk_var x s)
                             (T_int.from_int 2))
                          (T_int.zero ()) )
                  else None);
              Set.Poly.of_list
              @@ List.concat_mapi params ~f:(fun i (x, s) ->
                  if not (Term.is_int_sort s) then []
                  else
                    Set.to_list modulus_positions
                    |> List.filter_map ~f:(fun (p, j, c) ->
                        if Ident.pvar_equal p pvar && i = j then Some c
                        else None)
                    |> List.dedup_and_sort ~compare:Int.compare
                    |> List.concat_map ~f:(fun c ->
                        List.init
                          (* a stride above the bound is offered by
                             [stride_zero_residue], with residue zero alone *)
                          (if c = 2 || c > config.families.offset_modulus then 1
                           else c)
                          ~f:(fun r ->
                            ( Set.Poly.empty,
                              Formula.eq
                                (T_int.mk_rem Value.Euclidean (Term.mk_var x s)
                                   (T_int.from_int c))
                                (T_int.from_int r) ))));
              Set.Poly.of_list
              @@ List.concat_map (Set.to_list sum_positions)
                   ~f:(fun (p, i, j, a, b, zero, words) ->
                     if not (Ident.pvar_equal p pvar) then []
                     else
                       match (List.nth params i, List.nth params j) with
                       | Some (x, sx), Some (y, sy) ->
                           let scale c t =
                             if c = 1 then t
                             else T_int.mk_mul (T_int.from_int c) t
                           in
                           (* a * x - b * y *)
                           let t =
                             let x = scale a (Term.mk_var x sx)
                             and y = scale (abs b) (Term.mk_var y sy) in
                             if b < 0 then T_int.mk_add x y
                             else T_int.mk_sub x y
                           in
                           let plain_sum = a = 1 && b = -1 && not zero in
                           List.concat_map [ 31; 63 ] ~f:(fun k ->
                               let w = Z.shift_left Z.one k in
                               ( Set.Poly.empty,
                                 Formula.leq t (T_int.mk_int (Z.pred w)) )
                               ::
                               (if plain_sum then []
                                else
                                  [
                                    ( Set.Poly.empty,
                                      Formula.geq t (T_int.mk_int (Z.neg w)) );
                                  ]))
                           @
                           if zero then
                             [
                               (Set.Poly.empty, Formula.leq t (T_int.zero ()));
                               (Set.Poly.empty, Formula.geq t (T_int.zero ()));
                             ]
                           else []
                           @ (* [families.conserved_sums_word_bound]: the
                                pair's word moduli, on a plain sum only *)
                           List.map words ~f:(fun w ->
                               if word_sum_census then
                                 eprintf "[word-sum] %s %d %d %s\n%!"
                                   (Ident.name_of_pvar p) i j (Z.to_string w);
                               (Set.Poly.empty, Formula.leq t (T_int.mk_int (Z.pred w))))
                       | _ -> []);
              Set.Poly.of_list
              @@ List.filter_map store_cells ~f:(fun (p, k, i, v, held) ->
                  if not (Ident.pvar_equal p pvar) then None
                  else
                    match List.nth params k with
                    | Some (x, (T_array.SArray _ as s)) -> (
                        let sub =
                          List.filter_map held ~f:(fun (y, j) ->
                              Option.map (List.nth params j) ~f:(fun (z, sz) ->
                                  (y, Term.mk_var z sz)))
                        in
                        match Map.Poly.of_alist sub with
                        | `Ok sub ->
                            let i = Term.subst sub i and v = Term.subst sub v in
                            Some
                              ( Set.Poly.empty,
                                Formula.eq
                                  (T_array.mk_select (Term.sort_of i)
                                     (Term.sort_of v) (Term.mk_var x s) i)
                                  v )
                        | `Duplicate_key _ -> None)
                    | _ -> None);
            ] ))
    |> ExtractCensus.quals "before-qelim"
    |> (fun groups ->
    Common.PhaseTime.with_phase "qelim-quals" (fun () -> qelim_quals groups))
    |> ExtractCensus.quals "after-qelim"

  let qualifier_propagation ~ignore_wf kind_map
      (quals_map :
        (Ident.pvar, (int Set.Poly.t * Formula.t) Set.Poly.t) Map.Poly.t) =
    let open Ast.Logic in
    (* find ids in args1 and args2 of same args between args1 and args2 *)
    let rec same_args_id_of args1 args2 id1 =
      match args1 with
      | [] -> ([], [])
      | arg1 :: args1' -> (
          let ids1, ids2 = same_args_id_of args1' args2 (id1 + 1) in
          match
            List.find_mapi args2 ~f:(fun i arg2 ->
                if Stdlib.(arg1 = arg2) then Some i else None)
          with
          | Some id2 -> (id1 :: ids1, id2 :: ids2)
          | None -> (ids1, ids2))
    in
    let x_i = QualPropagation.x_i in
    let pairs =
      let cls = Problem.clauses_of APCSP.problem in
      let count = ref 0 in
      Set.fold cls ~init:Set.Poly.empty ~f:(fun acc (uni_senv, ps, ns, _) ->
          count := !count + 1;
          let atms = Set.union ps ns in
          Debug.print
          @@ lazy
               (sprintf
                  "propagating qualifiers across %s clause (out of %d) with %d \
                   atoms"
                  (Ordinal.string_of @@ Ordinal.make !count)
                  (Set.length cls) (Set.length atms));
          Set.fold_distinct_pairs atms ~init:acc ~f:(fun acc atm1 atm2 ->
              if print_log then
                Debug.print
                @@ lazy
                     (sprintf "comparing %s and %s"
                        (Atom.str_of
                        @@ ExtTerm.to_old_atm
                             (Problem.senv_of APCSP.problem)
                             uni_senv atm1)
                        (Atom.str_of
                        @@ ExtTerm.to_old_atm
                             (Problem.senv_of APCSP.problem)
                             uni_senv atm2));
              let pvar1, args1 = ExtTerm.let_var_app atm1 in
              let pvar2, args2 = ExtTerm.let_var_app atm2 in
              if
                Stdlib.(pvar1 = pvar2)
                || ignore_wf
                   &&
                   match
                     (Map.Poly.find kind_map pvar1, Map.Poly.find kind_map pvar2)
                   with
                   | Some Kind.WF, _
                   | _, Some Kind.WF
                   | Some Kind.DWF, _
                   | _, Some Kind.DWF
                   | Some (Kind.NWF _), _
                   | _, Some (Kind.NWF _)
                   | Some (Kind.Parity _), _
                   | _, Some (Kind.Parity _) ->
                       true
                   | _ -> false
              then acc
              else
                let ids1, ids2 = same_args_id_of args1 args2 0 in
                let sub =
                  List.fold2_exn ids1 ids2 ~init:Map.Poly.empty
                    ~f:(fun acc id1 id2 ->
                      let x1, x2 = (x_i id1, x_i id2) in
                      Map.Poly.update acc x2
                        ~f:
                          Set.(
                            function
                            | None -> Poly.singleton x1
                            | Some xs -> add xs x1))
                in
                Set.add acc
                  ( Ident.tvar_to_pvar pvar1,
                    Ident.tvar_to_pvar pvar2,
                    sub,
                    Set.Poly.of_list ids1,
                    Set.Poly.of_list ids2 )))
    in
    if Lazy.force QualPropagation.census then (
      (* per unknown: its occurrences, and how many of its argument positions
         hold the same argument as an earlier position at every occurrence
         (always) or at some but not all (sometimes); a qualifier of another
         unknown is copied onto every such position *)
      let occ = Hashtbl.Poly.create () in
      Set.iter (Problem.clauses_of APCSP.problem) ~f:(fun (_, ps, ns, _) ->
          Set.iter (Set.union ps ns) ~f:(fun atm ->
              let pvar, args = ExtTerm.let_var_app atm in
              Hashtbl.add_multi occ ~key:pvar ~data:(Array.of_list args)));
      Hashtbl.iteri occ ~f:(fun ~key ~data ->
          let n = Array.length (List.hd_exn data) in
          let same i j =
            List.for_all data ~f:(fun a -> Stdlib.(a.(i) = a.(j)))
          in
          let some i j =
            List.exists data ~f:(fun a -> Stdlib.(a.(i) = a.(j)))
          in
          let always = ref 0 and sometimes = ref 0 in
          for i = 0 to n - 1 do
            if List.exists (List.init i ~f:Fn.id) ~f:(fun j -> same i j) then
              incr always
            else if List.exists (List.init i ~f:Fn.id) ~f:(fun j -> some i j)
            then incr sometimes
          done;
          eprintf
            "[propagate-census] unknown=%s arity=%d occurrences=%d \
             positions_equal_to_an_earlier_always=%d sometimes=%d\n%!"
            (Ident.name_of_tvar key) n (List.length data) !always !sometimes);
      eprintf "[propagate-census] clauses=%d at=%.3f\n%!"
        (Set.length (Problem.clauses_of APCSP.problem))
        (Common.Clock.now_s ()));
    QualPropagation.fixpoint ~fast:true
      ~print:(fun s -> Debug.print s)
      pairs quals_map

  (* The candidate atoms the input declared, as qualifiers of the unknown each
     was declared for: over [x1 ... xn], the names every qualifier of an
     unknown is written over here, with the argument positions each mentions.
     Read through [PCSP.Params.candidate_atoms_at], so an argument the
     preprocessor dropped takes the atoms mentioning it with it, and an unknown
     it eliminated has none.  They are offered whether or not qualifiers are
     extracted from the clauses: the input asked for them. *)
  let declared_qualifiers =
    let params = PCSP.Problem.params_of APCSP.problem in
    Map.Poly.fold (PCSP.Problem.senv_of APCSP.problem) ~init:Map.Poly.empty
      ~f:(fun ~key ~data acc ->
        let sorts =
          List.map (Logic.Sort.args_of data) ~f:Logic.ExtTerm.to_old_sort
        in
        match PCSP.Params.candidate_atoms_at params key sorts with
        | None -> acc
        | Some (xs, atoms) ->
            let ys = sort_env_list_of_sorts sorts in
            let index =
              Map.Poly.of_alist_exn @@ List.mapi xs ~f:(fun i (x, _) -> (x, i))
            in
            let sub =
              Map.Poly.of_alist_exn
              @@ List.map2_exn xs ys ~f:(fun (x, _) (y, s) ->
                  (x, Term.mk_var y s))
            in
            let quals =
              Set.Poly.of_list
              @@ List.filter_map atoms ~f:(fun phi ->
                  let ids =
                    Set.Poly.filter_map (Formula.tvs_of phi)
                      ~f:(Map.Poly.find index)
                  in
                  let phi =
                    Normalizer.normalize @@ Evaluator.simplify
                    @@ Formula.subst sub phi
                  in
                  if Formula.is_true phi || Formula.is_false phi then None
                  else Some (ids, phi))
            in
            Debug.print
            @@ lazy
                 (sprintf "declared candidate atoms of %s (%d of %d kept): %s"
                    (Ident.name_of_tvar key) (Set.length quals)
                    (List.length atoms)
                    (String.concat_map_set ~sep:"; " quals ~f:(fun (_, phi) ->
                         Formula.str_of phi)));
            if Set.is_empty quals then acc
            else Map.Poly.set acc ~key:(Ident.tvar_to_pvar key) ~data:quals)

  let union_quals m1 m2 =
    Map.Poly.merge m1 m2 ~f:(fun ~key:_ -> function
      | `Left d | `Right d -> Some d
      | `Both (d1, d2) -> Some (Set.union d1 d2))

  (* the declared atoms as the hypothesis space sees them: none when they are
     for the Houdini pre-pass only *)
  let declared_qualifiers =
    match config.declared_atoms with
    | Houdini_only -> Map.Poly.empty
    | Own_unknown | Propagated -> declared_qualifiers

  (* [Transpositions { keep_words }]: the parameter positions of each unknown the
     problem reads as words *)
  let int_to_bv_vars = Qual.int_to_bv_vars

  let word_positions =
    lazy
      (let exi_senv = Problem.senv_of APCSP.problem in
       Set.fold (Problem.clauses_of APCSP.problem) ~init:Map.Poly.empty
         ~f:(fun acc c ->
           let _, ps, ns, phi = Clause.to_old_clause exi_senv c in
           let atoms = Set.to_list (Set.union ps ns) in
           let words =
             Set.Poly.union_list
               (int_to_bv_vars phi
               :: List.map atoms ~f:(fun a -> int_to_bv_vars (Formula.mk_atom a)))
           in
           List.fold atoms ~init:acc ~f:(fun acc -> function
             | Atom.App (Predicate.Var (p, _), ts, _) ->
                 List.foldi ts ~init:acc ~f:(fun i acc -> function
                   | Term.Var (x, _, _) when Set.mem words x ->
                       Map.Poly.update acc p ~f:(function
                         | None -> Set.Poly.singleton i
                         | Some is -> Set.add is i)
                   | _ -> acc)
             | _ -> acc)))

  (* [Paired_transpositions]: for each unknown, the pairs of parameter
     positions some clause ties together *)
  let paired_positions =
    lazy
      (let exi_senv = Problem.senv_of APCSP.problem in
       let rec root = function
         | Term.Var (x, _, _) -> Some x
         | Term.FunApp (T_array.AStore _, [ a; _; _ ], _) -> root a
         | _ -> None
       in
       Set.fold (Problem.clauses_of APCSP.problem) ~init:Map.Poly.empty
         ~f:(fun acc c ->
           let _, ps, ns, phi = Clause.to_old_clause exi_senv c in
           let atomics, _, _ = Formula.psym_pvar_apps_of phi in
           let linked =
             List.filter_map atomics ~f:(function
               | Atom.App
                   (Predicate.Psym (T_bool.Eq | T_bool.Neq), [ t1; t2 ], _)
                 when T_array.is_sarray (Term.sort_of t1) -> (
                   match (root t1, root t2) with
                   | Some x, Some y when not (Ident.tvar_equal x y) ->
                       Some (x, y)
                   | _ -> None)
               | _ -> None)
           in
           let tied x y =
             Ident.tvar_equal x y
             || List.exists linked ~f:(fun (a, b) ->
                 (Ident.tvar_equal a x && Ident.tvar_equal b y)
                 || (Ident.tvar_equal a y && Ident.tvar_equal b x))
           in
           List.fold
             (Set.to_list (Set.union ps ns))
             ~init:acc
             ~f:(fun acc -> function
               | Atom.App (Predicate.Var (p, _), ts, _) ->
                   let rs =
                     List.mapi ts ~f:(fun i t ->
                         ( i,
                           (if T_array.is_sarray (Term.sort_of t) then root t
                            else None),
                           Datatype.structural_sort_key (Term.sort_of t) ))
                   in
                   List.fold rs ~init:acc ~f:(fun acc (i, ri, ki) ->
                       List.fold rs ~init:acc ~f:(fun acc (j, rj, kj) ->
                           match (ri, rj) with
                           | Some x, Some y
                             when i < j && Sexp.equal ki kj && tied x y ->
                               Map.Poly.update acc p ~f:(function
                                 | None -> Set.Poly.singleton (i, j)
                                 | Some s -> Set.add s (i, j))
                           | _ -> acc))
               | _ -> acc)))

  let keep_word_forms pvar params extracted permuted =
    match Map.Poly.find (Lazy.force word_positions) pvar with
    | None -> permuted
    | Some is ->
        let words =
          Set.Poly.of_list
          @@ List.filter_mapi params ~f:(fun i (x, _) ->
                 if Set.mem is i then Some x else None)
        in
        Qual.drop_non_word_forms ~words
          ~params:(Set.Poly.of_list (List.map params ~f:fst))
          ~extracted permuted

  let extracted_qualifiers =
    let declared_first =
      match config.declared_atoms with
      | Propagated -> true
      | Own_unknown | Houdini_only -> false
    in
    (if (not declared_first) || not config.extract_pcsp then
       union_quals declared_qualifiers
     else Fn.id)
    @@
    if config.extract_pcsp then (
      Debug.print @@ lazy "*** extracting qualifiers";
      let extracted =
        List.fold
          (Common.PhaseTime.with_phase "extract" (fun () -> extract pcsp))
          ~init:Map.Poly.empty ~f:(fun map (key, d) ->
            Map.Poly.update map key ~f:(function
              | None -> d
              | Some d' -> Set.union d d'))
      in
      let extracted =
        if declared_first then union_quals declared_qualifiers extracted
        else extracted
      in
      if config.propagate_quals then (
        Debug.print @@ lazy "*** propagating qualifiers";
        let propagated =
          Common.PhaseTime.with_phase "propagate" @@ fun () ->
          Map.Poly.map ~f:elim_neg
          @@ qualifier_propagation ~ignore_wf:false (*ToDo*)
               (PCSP.Problem.kind_map_of APCSP.problem)
               extracted
        in
        Debug.print @@ lazy "done";
        propagated)
      else extracted)
    else Map.Poly.empty

  (* [families.step_preimages]: [quals_map] with the atoms of the one-step
     pre-images of each unknown's relational equality qualifiers added (see
     the field).
     Contract: returns a map above [quals_map] (nothing is removed); every
     added qualifier is a quantifier-free atom over the unknown's parameter
     names [x1 .. xn] alone, with the positions it mentions as its [ids].
     Assumes the qualifiers of an unknown are written over those names, as
     extraction and propagation write them.
     Each question names the unknown's parameters canonically (by position
     and sort) and its bound variables by a counter in traversal order, unless
     a clause variable is already spelled like a canonical parameter, when it
     keeps fresh names and is never shared; under [memos.share_step_preimages]
     a question equal to one asked before (as a formula: the same question up
     to the names of the clause's variables) is not asked again. *)
  let step_preimages quals_map =
    if not config.families.step_preimages then quals_map
    else
      let exi_senv = Problem.senv_of APCSP.problem in
      let fenv = Problem.fenv_of APCSP.problem in
      let x_i = QualPropagation.x_i in
      let arith s = Term.is_int_sort s || Term.is_real_sort s || Term.is_bool_sort s in
      let is_equality = function
        | Formula.Atom (Atom.App (Predicate.Psym T_bool.Eq, [ t; _ ], _), _) ->
            Term.is_int_sort (Term.sort_of t) || Term.is_real_sort (Term.sort_of t)
        | _ -> false
      in
      (* the atoms (over the canonical parameters) each canonical question
         gave, for this problem only; keyed on the whole formula, since the
         default hash sees only its first nodes *)
      let memo = Hashtbl.PolyDeep.create () in
      (* the canonical name of the unknown's [i]-th parameter; the sort is in
         the name, so a name never meets the solver's context with two sorts *)
      let canonical_param i s =
        Ident.Tvar
          (sprintf "#spy%d%s" i
             (if Term.is_int_sort s then "i"
              else if Term.is_real_sort s then "r"
              else "b"))
      in
      let images =
        Set.fold (Problem.clauses_of APCSP.problem) ~init:Map.Poly.empty
          ~f:(fun acc c ->
            let uni_senv, ps, ns, phi = Clause.to_old_clause exi_senv c in
            let senv = Map.Poly.to_alist (Logic.to_old_sort_env_map uni_senv) in
            let apps atms =
              List.filter_map (Set.to_list atms) ~f:(function
                | Atom.App (Predicate.Var (p, sorts), args, _) -> Some (p, sorts, args)
                | _ -> None)
            in
            let heads = apps ps and bodies = apps ns in
            if
              List.is_empty heads
              || (not (List.for_all senv ~f:(snd >> arith)))
              || not (Formula.is_quantifier_free phi)
            then acc
            else
              (* every name the clause spells: a canonical parameter name
                 among them would be captured by the renaming *)
              let clause_names =
                lazy
                  (Set.union
                     (Set.Poly.of_list (List.map senv ~f:fst))
                     (Set.Poly.union_list
                        (Formula.names_spelled_in phi
                        :: List.map (heads @ bodies) ~f:(fun (_, _, args) ->
                               Set.Poly.union_list
                                 (List.map args ~f:Term.tvs_of)))))
              in
              List.fold heads ~init:acc ~f:(fun acc (p, sorts, hargs) ->
                  List.fold bodies ~init:acc ~f:(fun acc (p', _, bargs) ->
                      match Map.Poly.find quals_map p with
                      | Some quals
                        when Ident.pvar_equal p p'
                             && List.for_all sorts ~f:arith ->
                          let canonical =
                            not
                              (List.existsi sorts ~f:(fun i s ->
                                   Set.mem (Lazy.force clause_names)
                                     (canonical_param i s)))
                          in
                          let ys =
                            List.mapi sorts ~f:(fun i s ->
                                ( (if canonical then canonical_param i s
                                   else Ident.mk_fresh_tvar ()),
                                  s ))
                          in
                          let to_x =
                            Map.Poly.of_alist_exn
                            @@ List.mapi ys ~f:(fun i (y, s) ->
                                (y, Term.mk_var (x_i i) s))
                          in
                          let index =
                            Map.Poly.of_alist_exn
                            @@ List.mapi ys ~f:(fun i (y, _) -> (y, i))
                          in
                          let defs =
                            List.map2_exn ys bargs ~f:(fun (y, s) t ->
                                Formula.eq (Term.mk_var y s) t)
                          in
                          let to_h =
                            Map.Poly.of_alist_exn
                            @@ List.mapi hargs ~f:(fun i t -> (x_i i, t))
                          in
                          let found =
                            Set.fold quals ~init:Set.Poly.empty
                              ~f:(fun found (_, q) ->
                                if
                                  Set.length (Formula.tvs_of q) < 2
                                  || not (is_equality q)
                                then found
                                else
                                  let body =
                                    Formula.mk_exists_if_bounded senv
                                    @@ Formula.and_of
                                         (Formula.mk_neg phi
                                         :: Formula.subst to_h q :: defs)
                                  in
                                  (* the clause's variables, bound here,
                                     renamed by a counter in traversal order;
                                     a counter name the question already
                                     spells is skipped, so nothing is
                                     captured *)
                                  let question =
                                    if not canonical then body
                                    else
                                      let taken = Formula.names_spelled_in body in
                                      let n = ref 0 in
                                      let rec next () =
                                        incr n;
                                        let x = Ident.Tvar (sprintf "#spb%d" !n) in
                                        if Set.mem taken x then next () else x
                                      in
                                      Formula.aconv_tvar_norm next body
                                  in
                                  (* the qualifiers the question's elimination
                                     gives; [None] when the elimination raised *)
                                  let eliminate () =
                                    Atomic.incr step_preimage_questions;
                                    match
                                      Common.PhaseTime.with_phase "step-preimage"
                                        (fun () ->
                                          Z3Smt.Z3interface.qelim
                                            ~timeout:(Some 1000) ~id ~fenv question)
                                    with
                                    | exception exn_
                                      when not (Common.Timer.is_async exn_) ->
                                        Atomic.incr step_preimage_failed;
                                        None
                                    | phi' when not (Formula.is_quantifier_free phi') ->
                                        Some Set.Poly.empty
                                    | phi' ->
                                        (* every atom of the pre-image over at
                                           least two parameters, the one-sided
                                           and strict halves included: keeping
                                           only the equalities it states lost
                                           the inputs this family is for *)
                                        let pos, neg = Formula.atoms_of phi' in
                                        Some
                                          (Set.fold (Set.union pos neg)
                                             ~init:Set.Poly.empty
                                             ~f:(fun found atm ->
                                               let tvs = Atom.tvs_of atm in
                                               if
                                                 Set.length tvs < 2
                                                 || not
                                                      (Set.for_all tvs
                                                         ~f:(Map.Poly.mem index))
                                               then found
                                               else
                                                 let q' =
                                                   Normalizer.normalize
                                                   @@ Evaluator.simplify
                                                   @@ Formula.subst to_x
                                                        (Formula.mk_atom atm)
                                                 in
                                                 if
                                                   Formula.is_true q'
                                                   || Formula.is_false q'
                                                 then found
                                                 else
                                                   Set.add found
                                                     ( Set.Poly.map tvs
                                                         ~f:(Map.Poly.find_exn index),
                                                       q' )))
                                  in
                                  (* a canonical question's atoms depend on the
                                     question alone ([index] and [to_x] are
                                     the same for every canonical question of
                                     the unknown's sorts), so a stored answer
                                     is the one asking would give *)
                                  let atoms =
                                    if canonical && config.memos.share_step_preimages
                                    then (
                                      match Hashtbl.find memo question with
                                      | Some atoms ->
                                          Atomic.incr step_preimage_shared;
                                          Common.PhaseTime.event "step-preimage-shared";
                                          atoms
                                      | None -> (
                                          match eliminate () with
                                          | Some atoms ->
                                              Hashtbl.set memo ~key:question ~data:atoms;
                                              atoms
                                          | None -> Set.Poly.empty))
                                    else
                                      Option.value (eliminate ())
                                        ~default:Set.Poly.empty
                                  in
                                  Set.union found atoms)
                          in
                          Debug.print
                          @@ lazy
                               (sprintf "[step-preimages] %s: %s"
                                  (Ident.name_of_pvar p)
                                  (String.concat_map_set ~sep:"; " found
                                     ~f:(snd >> Formula.str_of)));
                          Map.Poly.update acc p ~f:(function
                            | None -> found
                            | Some d -> Set.union d found)
                      | _ -> acc)))
      in
      union_quals quals_map images

  let extracted_qualifiers = step_preimages extracted_qualifiers

  (* [families.membership_instances]: [quals_map] with, for every unknown and
     every finite-membership fact of the problem's formulas or of the input's
     assertions, the fact's disjunction at each parameter of the bound's sort,
     as one qualifier (see the field and [MembershipFacts]).
     Contract: returns a map above [quals_map] (nothing is removed); every
     added qualifier is a quantifier-free disjunction of equations over one
     parameter name [xi] of the unknown (named as every qualifier here is,
     [sort_env_list_of_sorts]), with that position as its [ids]; at most one
     per (fact, parameter).  Each one offered is printed and counted as the
     phase-report event [membership-instance]. *)
  let membership_instances quals_map =
    if not config.families.membership_instances then quals_map
    else
      Common.PhaseTime.with_phase "membership-instances" @@ fun () ->
      let input =
        match LogicOld.get_input_record () with
        | LogicOld.InputAsRead phis -> phis
        | LogicOld.InputDigest { quantified; _ } -> quantified
      in
      let facts =
        MembershipFacts.facts
          (input @ Set.to_list (PCSP.Problem.old_formulas_of APCSP.problem))
      in
      if List.is_empty facts then quals_map
      else
        Map.Poly.fold (PCSP.Problem.senv_of APCSP.problem) ~init:quals_map
          ~f:(fun ~key ~data acc ->
            let params =
              sort_env_list_of_sorts
              @@ List.map (Logic.Sort.args_of data) ~f:Logic.ExtTerm.to_old_sort
            in
            match MembershipFacts.instances facts params with
            | [] -> acc
            | insts ->
                let quals =
                  Set.Poly.of_list
                  @@ List.map insts ~f:(fun (i, phi) ->
                      Common.PhaseTime.event "membership-instance";
                      Debug.print
                      @@ lazy
                           (sprintf "[membership-instances] %s: %s"
                              (Ident.name_of_tvar key) (Formula.str_of phi));
                      (Set.Poly.singleton i, phi))
                in
                union_quals acc
                  (Map.Poly.singleton (Ident.tvar_to_pvar key) quals))

  let extracted_qualifiers = membership_instances extracted_qualifiers

  (* [families.bounded_universals]: the cell facts and bound constants of the
     problem's clauses, read once ([BoundedUniversals.facts_of]) *)
  let bounded_universal_facts =
    lazy
      (Common.PhaseTime.with_phase "bounded-universals" @@ fun () ->
       let facts, bounds =
         BoundedUniversals.facts_of
           ~offsets:config.families.bounded_universal_offsets
           (Set.to_list (PCSP.Problem.old_formulas_of APCSP.problem))
       in
       Debug.print
       @@ lazy
            (sprintf "[bounded-universals] %d cell fact(s): %s; bounds: %s"
               (List.length facts)
               (String.concat_map_list ~sep:"; " facts ~f:(snd >> Formula.str_of))
               (String.concat_map_list ~sep:", " bounds ~f:Z.to_string));
       (facts, bounds))

  (* the qualifiers of [families.bounded_universals] for one unknown, each
     counted as the phase-report event [qualifier/bounded-universal] *)
  let bounded_universal_quals pvar params =
    if config.families.bounded_universals <= 0 then Set.Poly.empty
    else
      let quals =
        BoundedUniversals.qualifiers ~limit:config.families.bounded_universals
          (Lazy.force bounded_universal_facts)
          params
      in
      List.iter quals ~f:(fun q ->
          Common.PhaseTime.event "qualifier/bounded-universal";
          Debug.print
          @@ lazy
               (sprintf "[bounded-universals] %s: %s"
                  (Ident.name_of_pvar pvar) (Formula.str_of q)));
      Set.Poly.of_list @@ List.map quals ~f:(fun q -> (params, q))

  (* the qualifiers of [families.wf_split_universals] for one unknown: none
     unless it is well-founded, then those over the first half of [params]
     (the first state), each counted as the phase-report event
     [qualifier/wf-split-universal] *)
  let wf_split_universal_quals pvar params =
    if
      (not config.families.wf_split_universals)
      ||
      match
        Map.Poly.find
          (PCSP.Problem.kind_map_of APCSP.problem)
          (Ident.pvar_to_tvar pvar)
      with
      | Some k -> not (Kind.is_wf k || Kind.is_dwf k)
      | None -> true
    then Set.Poly.empty
    else
      let params_x, _ = List.split_n params (List.length params / 2) in
      let quals =
        BoundedUniversals.split_qualifiers
          (Lazy.force bounded_universal_facts)
          params_x
      in
      List.iter quals ~f:(fun q ->
          Common.PhaseTime.event "qualifier/wf-split-universal";
          Debug.print
          @@ lazy
               (sprintf "[wf-split-universals] %s: %s" (Ident.name_of_pvar pvar)
                  (Formula.str_of q)));
      Set.Poly.of_list @@ List.map quals ~f:(fun q -> (params, q))

  let generate pvar params labeled_atoms examples n =
    match List.nth domains n with
    | None -> failwith "generate"
    | Some (module Q) ->
        (* done here rather than in each domain because every one of them
           begins by instantiating, and an atom already ground passes through
           that step unchanged -- so one site covers all of them and the
           domains keep their signatures *)
        let labeled_atoms =
          if not config.families.sat_point_instances then labeled_atoms
          else
            let sat_point =
              ExampleInstance.chooser
                ~id:(PCSP.Problem.id_of APCSP.problem)
                (PCSP.Problem.fenv_of APCSP.problem)
            in
            let atoms =
              Set.Poly.map labeled_atoms ~f:(fun (atom, label) ->
                  (ExAtom.instantiate_gen ~sat_point atom, label))
            in
            (* also what says the flag was read at all, a defaulted field being
               invisible in every config that does not mention it *)
            Debug.print
            @@ lazy
                 (sprintf "sat-point instances for %s: %s"
                    (Ident.name_of_pvar pvar)
                    (ExampleInstance.str_of_counts ()));
            atoms
        in
        (* printed whether or not the flag is on, because the cheapest question
           about it -- is there an exposure at all -- is answered by an ORDINARY
           run: a count of how many parametric atoms were grounded at a point
           their own condition rejects.  A counter visible only once the feature
           is enabled cannot say whether enabling it could help. *)
        (let grounded, vacuous = ExAtom.instantiation_counts () in
         if grounded > 0 then
           Debug.print
           @@ lazy
                (sprintf
                   "parametric atoms grounded so far: %d, of which %d at a \
                    point their condition rejects"
                   grounded vacuous));
        (* a clause's disjunction about a cell ([families.lift.clause_cell_disjunctions])
           is offered as read off its clause: the families below rewrite an
           atom (swap arguments, drop a constant, reflect a halfspace), and
           applied to every atom of a disjunction at once they make a variant
           per family that no clause states *)
        let clause_disjs, extracted_raw =
          Map.Poly.find extracted_qualifiers pvar
          |> Option.value ~default:Set.Poly.empty
          |> Set.partition_tf ~f:(snd >> is_clause_cell_disjunction)
        in
        let clause_disjs =
          Set.Poly.map clause_disjs ~f:(fun (_, phi) ->
              ( params,
                Normalizer.canon_eq_signs @@ Normalizer.normalize phi ))
        in
        let extracted =
          extracted_raw
          (* |> Set.filter ~f:(fun phi ->
             not @@ Set.exists (Formula.fvs_of phi) ~f:(fun tvar ->
                not @@ List.exists params ~f:(fun (tvar1, _) -> Stdlib.(tvar = tvar1)))) *)
          |> Set.Poly.map ~f:(fun (_, phi) -> (params, phi))
          |> (match config.families.arg_transpositions with
             | Transpositions { keep_words } ->
                 fun extracted ->
                   let permuted =
                     Common.PhaseTime.with_phase "gen-permutations" (fun () ->
                         Qual.add_arg_permutations ?limit:None extracted)
                   in
                   if keep_words then
                     keep_word_forms pvar params extracted permuted
                   else permuted
             | Paired_transpositions ->
                 let pairs =
                   match Map.Poly.find (Lazy.force paired_positions) pvar with
                   | Some s -> Set.to_list s
                   | None -> []
                 in
                 Qual.add_pair_swaps ~pairs
             | Off -> Fn.id)
          (* An extracted qualifier carries whatever constant the clause it came
             from compared against, so a slice whose contract says its first
             element is 10 contributes only "that element is not 10" and the
             hypothesis space can never say what it *is*.  The homogeneous form
             compares the same quantity to zero, which with the negation below
             is the atom a loop invariant over a mutable reference needs -- the
             element written through it is 0, a fact the clauses state about the
             final side and never about the current one.  This was applied to
             the generated qualifiers only, and the domain a template-based run
             selects generates none, so it had no effect on the qualifiers that
             exist. *)
          |> (if config.add_homogeneous then fun qs ->
                Common.PhaseTime.with_phase "gen-homogeneous" (fun () ->
                    Qual.add_homogeneous qs)
              else Fn.id)
          |>
          if config.add_neg then fun qs ->
            Common.PhaseTime.with_phase "gen-neg" (fun () -> Qual.add_neg qs)
          else Fn.id
        in
        let generated =
          Q.qualifiers_of pvar (List.map ~f:snd params) labeled_atoms examples
          |> if config.add_homogeneous then Qual.add_homogeneous else Fn.id
        in
        (* built from the parameters rather than from a qualifier, so it is
           unioned in rather than mapped over either set above *)
        let equalities =
          if not config.families.arg_equalities then Set.Poly.empty
          else
            Qual.arg_equalities params
            |> if config.add_neg then Qual.add_neg else Fn.id
        in
        let three_term =
          let qs =
            Qual.three_term_equations
              ~limit:config.families.three_term_equations params
          in
          if not (Set.is_empty qs) then
            Common.PhaseTime.event "qualifier/three-term-offered";
          qs
        in
        let equalities = Set.union equalities three_term in
        let interm = Set.union equalities @@ Set.union extracted generated in

        let interm =
          Set.union interm
            (if config.add_func_qual_disj then
               let qs = Set.Poly.map ~f:snd @@ Qual.add_neg interm in
               (* The pairs are built only to be filtered by "does a free
                  variable of ARROW sort occur", and a disjunction has one
                  exactly when one of its two disjuncts does.  So the qualifiers
                  that can contribute are known BEFORE the product: pairing an
                  arrow-free qualifier with another arrow-free one can only
                  produce an arrow-free disjunction, and every such pair was
                  built, normalised into a formula and then discarded.

                  On a dependency-quantified benchmark, for instance: 346
                  qualifiers become 692 with their negations, the product is
                  478,864 pairs, 239,778 disjunctions are constructed and
                  **none** survives the filter, because not one of the 692
                  mentions an arrow sort at all.  That is 14.1 s of a 20.5 s
                  qualifier-generation block, against 0.01 s for every other
                  stage of [generate] put together.

                  Splitting the set first keeps the result identical -- a pair
                  with at least one arrow-sorted side is still built, and it is
                  the only kind that could be kept -- while a predicate with no
                  arrow-sorted qualifier at all now costs one pass instead of a
                  square. *)
               let has_arrow q =
                 Set.exists (Formula.term_sort_env_of q)
                   ~f:(snd >> Sort.is_arrow)
               in
               let arrowed = Set.filter qs ~f:has_arrow in
               if Set.is_empty arrowed then Set.Poly.empty
               else
                 let qqs =
                   Set.union
                     (Set.cartesian_map
                        ~f:(fun q1 q2 -> Set.Poly.of_list [ q1; q2 ])
                        arrowed qs)
                     (Set.cartesian_map
                        ~f:(fun q1 q2 -> Set.Poly.of_list [ q1; q2 ])
                        qs arrowed)
                 in
                 Set.Poly.map ~f:(fun q -> (params, q))
                 @@ Set.filter
                      ~f:
                        (Formula.term_sort_env_of
                        >> Set.exists ~f:(snd >> Sort.is_arrow))
                 @@ Set.Poly.map qqs ~f:(Set.to_list >> Formula.or_of)
             else Set.Poly.empty)
        in
        (if config.filter_out_non_div_mod then
           Set.filter interm ~f:Qual.div_mod_filter
         else interm)
        |> Set.Poly.map ~f:(fun (params, phi) ->
            (* [canon_eq_signs] merges the two spellings of one equation -- an equation's
               sign is free, so [x1 - x2 = 0] and [x2 - x1 = 0] are one qualifier and used
               to be two.  It is applied HERE, to a finished qualifier, rather than inside
               [normalize]: see the comment on the function for what doing it globally
               costs. *)
            ( params,
              Normalizer.canon_eq_signs
              @@ Normalizer.normalize (*@@ Evaluator.simplify_neg*) phi ))
        (* reflected AFTER normalization, because before it a halfspace may
           still be written as [0 <= -t] rather than [-t >= 0] and the
           reflection would not see it *)
        |> (match config.families.reflections with
            | Off ->
                (* act census: report a space [Real_only] would have
                   enlarged; nothing computed here is used *)
                fun quals ->
                  if Common.ActCensus.on () then begin
                    (* reached: a space was generated, so a run that reports
                       this and not the next was decided as not acting *)
                    Common.ActCensus.note "reflections(reached)";
                    if
                      Set.length (Qual.add_reflections ~real_only:true quals)
                      > Set.length quals
                    then Common.ActCensus.note "reflections(real_only)"
                  end;
                  quals
            | Real_only ->
                fun quals ->
                  let quals' = Qual.add_reflections ~real_only:true quals in
                  (* act census: report that the switch enlarged a space *)
                  if Common.ActCensus.on () then begin
                    Common.ActCensus.note "reflections(reached)";
                    if Set.length quals' > Set.length quals then
                      Common.ActCensus.note "reflections(real_only)"
                  end;
                  quals'
            | All -> Qual.add_reflections ~real_only:false)
        |> Set.union
             (if config.filter_out_non_div_mod then
                Set.filter clause_disjs ~f:Qual.div_mod_filter
              else clause_disjs)
        (* whole and unnormalised: each is a quantified formula the families
           above would split or rewrite *)
        |> Set.union (bounded_universal_quals pvar params)
        |> Set.union (wf_split_universal_quals pvar params)
        |> elim_neg
  (*|> (fun quals -> if config.reduce then Q.reduce_qualifiers quals neg_ex pos_ex else quals)*)

  let str_of_domain n =
    match List.nth domains n with
    | None -> failwith "str_of_domain"
    | Some (module Q) -> Q.str_of_domain

  let num_of_domains = List.length domains
end
