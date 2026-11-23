(* How an input is read or translated before any solver sees it: choices of a
   frontend that the input itself does not make.  A backend configuration that
   takes such an input holds one of these as its [frontend] member, and a
   configuration file states only the members that differ from the defaults
   below, which are the readings the tool uses when nothing is said.

   Every member is read once, by the command line's driver, before the input
   is read; no solver reads it.  A backend that takes none of these inputs has
   no [frontend] member, and the driver then reads the defaults. *)

(* How a T2 block ([FROM: ...; ... TO: ...;]) reads its assignments:
   [Sequential], each on the state the previous one left, as T2 itself reads
   them; [Simultaneous], each right-hand side on the state the block is
   entered in, all taking effect at once, as LTL-VerP writes its files (a
   block that assigns a variable twice, or assumes a condition on a variable
   it assigned earlier, has no simultaneous meaning and is refused).  It
   applies to every T2 file the user names -- the input, or the program of a
   [.mucal] or [.rel] specification -- and to no translation the tool makes
   itself. *)
type t2_block_reading = Sequential | Simultaneous [@@deriving yojson]

(* The range the C frontend gives a 32- or 64-bit [__VERIFIER_nondet_*]
   result: [Sign_bounded], an unsigned one only [x >= 0] and a signed one
   unbounded; [Width_bounded], the range of its width, as the LTS frontend
   does.  Narrower types are bounded by their width either way. *)
type c_wide_nondets = Sign_bounded | Width_bounded [@@deriving yojson]

(* How [-p pgcl] turns a program and the deterministic parity automaton of an
   [?Omega] query's formula into a QFL system: [Syntactic], one equation per
   loop and automaton index reached; [Product], one per reachable pair of
   control-graph node and automaton state.  Both systems have the same
   value. *)
type omega_translation = Syntactic | Product [@@deriving yojson]

(* Which equations the syntactic [?Omega] translation generates: [Dep], one per
   reached (loop, automaton state, least priority seen); [Plain], one per
   every such triple.  The queried function has the same value either way;
   the extra equations of [Plain] are unreachable from it. *)
type omega_equations = Dep | Plain [@@deriving yojson]

(* [-p ltsrel]: whether the existential copies' choice functions see the
   prophecy variables that predict the universal copies' final values.
   [Without_prophecy] is an incomplete encoding (a property that holds may be
   answered [unsat]), kept for comparison. *)
type rel_choice = With_prophecy | Without_prophecy [@@deriving yojson]

(* [-p ltsrel]: which variables of a copy translated from C or LLVM IR the
   generated unknowns keep: [Observable], those the property can observe
   (removing the others preserves the property); [All_variables], every
   one. *)
type rel_variables = Observable | All_variables [@@deriving yojson]

(* [-p btor2] with a witness asked for on the command line: what a [sat]
   answer whose witness cannot be built becomes -- [Answered], [sat] without
   the witness; [Withheld], no answer. *)
type btor2_unwitnessed = Answered | Withheld [@@deriving yojson]

type t = {
  t2_block_reading : t2_block_reading; [@default Sequential]
  c_wide_nondets : c_wide_nondets; [@default Sign_bounded]
  omega_translation : omega_translation; [@default Syntactic]
  omega_equations : omega_equations; [@default Dep]
  rel_choice : rel_choice; [@default With_prophecy]
  rel_variables : rel_variables; [@default Observable]
  btor2_unwitnessed : btor2_unwitnessed; [@default Answered]
  llvmfront : string option; [@default None]
      (** [-p llvm*]: the LLVM IR frontend's own JSON configuration file
          ([config/llvmfront/]); [None], every field of it at its default *)
}
[@@deriving yojson]

let default =
  {
    t2_block_reading = Sequential;
    c_wide_nondets = Sign_bounded;
    omega_translation = Syntactic;
    omega_equations = Dep;
    rel_choice = With_prophecy;
    rel_variables = Observable;
    btor2_unwitnessed = Answered;
    llvmfront = None;
  }
