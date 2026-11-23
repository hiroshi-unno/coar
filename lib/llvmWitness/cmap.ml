(* Where the predicates of the direct LLVM translation's program points (a
   function's entry, the loop heads and other cut points, the joins) stand in
   the C program the IR was compiled from (clang -g), and which C variable
   each of their parameters holds there.  The translation builds it; the
   solution of the predicates is turned into invariants of that C program
   through it (Cinvariant).

   A parameter is listed only when the debug information says, on every path
   to the loop head, that it is the value of that C variable there; any other
   parameter (a temporary, a memory component C cannot name) is absent, and a
   conjunct that mentions it is dropped, which only weakens the invariant. *)

(* An integer C type: its width in bits and whether it is signed. *)
type ctype = { signed : bool; width : int }

type var = {
  name : string;  (** the C variable's name *)
  ctype : ctype;
  global : bool;  (** a global variable, rather than a local or a parameter of [func] *)
}

type point = {
  pred : string;  (** the predicate's name in the muCLP problem *)
  func : string;  (** the C function holding the loop *)
  loc : (int * int) option;
      (** line and column, from 1, of the first character of the loop
          statement in the C file, from the loop's debug metadata; [None]
          when the IR carries none (a cut point that is not a loop, such as
          the entry of a recursive function) *)
  start : (int * int) option;
      (** the debug location (line, column) of the first located instruction
          of the point's block: the point is the state just before the C
          statement that holds it, unless the statement began before the
          block (see [before]); [None] when the block has none *)
  before : (int * int) list;
      (** the debug location of the last located instruction of each
          predecessor block that has one: a statement holding [start] and
          one of these began before the point, which is then in its
          middle *)
  entry : bool;  (** the point is its function's entry *)
  params : (string * var) list;  (** a parameter's name -> the C variable it holds *)
}

(* How the translation holds a C integer value: [Int] as an integer congruent
   to its bit pattern modulo 2^N and lying in [-2^(N-1), 2^N), so that a bit
   pattern has two holders; [Bv] as a bit-vector of the type's width. *)
type mode = Int | Bv

(* A program that creates threads is translated as the product of its
   threads' control: a predicate per tuple of positions, named
   [<prefix>_<p0>_..._<pn-1>_a<owner+1>] with one position per thread, [n]
   (not created), [d] (finished), [b<block>] (the head of a block, a cut
   point) or [b<block>i<index>] (just before the instruction at that index
   of that block, a step: an access to shared memory or a synchronisation
   call).  Between two consecutive tuples of an execution one thread has run
   from its position to its next one, creating the threads whose position
   went from [n] to the head of their start function on the way.

   A site is a step position of a thread's start function, with where it
   stands in the C program the IR was compiled from (clang -g), so that a
   witness can say which statement a thread had reached. *)
type site = {
  site : string;  (** [b<block>i<index>], as in the predicates' names *)
  step : bool;
      (** the instruction is a step, a position of the product.  A located
          instruction that is not one is listed too, with no position, so
          that a statement whose first evaluation in some copy of an inlined
          function is not a step says so: the inliner folds an instruction
          whose operands are constants in that copy, so two copies of one
          statement can start with different instructions, and an invariant
          taken from the copies that start with a step would leave out the
          states of the others *)
  sloc : (int * int) option;
      (** line and column, from 1, of the instruction's debug location;
          [None] when it has none *)
  before : (int * int) list;
      (** the debug locations of the instructions that can run just before
          it in its thread: the last located instruction before it in its
          block, or, when there is none, the last located instruction of
          each predecessor block that has one.  A site whose statement is
          also one of these is in the middle of that statement. *)
  error : bool;  (** the instruction is a call of reach_error *)
  writes : string list;
      (** the globals of [globals] the instruction may write, by their names
          in the problem: a store, an atomic update or a memory intrinsic into
          one, and any global a modelled call is passed the address of *)
  joined : int list;
      (** the threads this thread has joined on every path to the
          instruction, by index *)
  head : string option;
      (** [b<block>] when the instruction is the first of its block: a
          thread entering the block at a cut point stands at that head,
          just before this instruction, and the product names its position
          by the head rather than by the instruction *)
}

type thread = {
  index : int;  (** 0 for main; the position in the predicates' names *)
  tfunc : string;  (** its start function *)
  sites : site list;
  creator : int option;  (** the thread whose pthread_create call creates it; [None] for main *)
  created_at : (int * int) option;
      (** the debug location of that call; [None] for main, or for a call
          without one *)
}

(* [threads] is empty for a program that creates no thread; for one that
   does, [points] is empty, [globals] gives the C variable each scalar
   integer global held as one component of the problem stands for (a
   component's name in the problem -> the variable), by the debug
   information, and [preds] names every predicate of the problem, so that a
   consumer knows every tuple of the product, not only those a certificate
   has something to say about.  A step has a position of its own only when
   it starts no segment and its thread does not hold the atomic region, so
   a site may stand in no tuple although it is reached (also a step that
   joins the segment before it when the product is reduced).  [globals] and
   [preds] are empty for a program without threads. *)
type t = {
  mode : mode;
  points : point list;
  threads : thread list;
  globals : (string * var) list;
  preds : string list;
}
