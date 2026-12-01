(* Does the explicit-state termination search answer random small transition
   systems as a brute-force search of their concrete states does?

   [LTS.ExplicitSearch.decide] answers [-p ltsterm] by itself: YES (every run
   from the start is finite) or NO (some run is infinite), exactly on systems
   whose data is only compared with numerals or with other variables and
   copied, and [fold_constant_values] first rewrites finite-valued
   arithmetic into that shape.  Both answers are delivered as the system's
   verdict, so a disagreement with the concrete system is a wrong answer.

   Each case is a random system of one to four locations over one to three
   integer variables and up to two bit-vector variables of width 1 or 2, with
   nondeterministic values (unsized, sized of a width of 1, 2 or 8 bits, and
   bit-vector ones), assignments of numerals, copies, nondeterministic values
   and [+], [-], [*] of variables and numerals, and guards of [=], [<>] and
   [<] under [not], [and] and [or].  It is answered six ways:
   - the search on the system as built (the fold off);
   - the fold with at most 16 values, then the search, as [Solver] calls
     them (the fold on);
   - the wide search ([decide_wide], at most 16 values per refined cell) on
     the system as built, which reads arithmetic, bit-vectors and orders
     itself, and again with shifted tags ([~offsets:true], MuVal's
     [lts_explicit_wide_offsets]: a tag plus or minus a constant kept as
     such), counted on a line of its own;
   - for a system T2 can write (integers only, no choice inside an edge, each
     nondeterministic value read once and as an assignment's whole right
     side), the same three on the system read back from its T2 text, so that
     the terms are the ones the reader builds;
   - a brute-force search of the concrete configurations: every first state
     whose integers lie in a window of small integers and whose bit-vectors
     take every value, every nondeterministic integer drawn from the window
     (within its range when sized), and a depth-first search for a reachable
     cycle.  Its NO is always a real infinite run (the window holds integers
     and every draw is within its range); its YES says only that no run over
     the window is infinite, so a YES against a search's NO is re-asked over a
     wider window before it counts.
   A declined search (outside the shape, past its bound) and a brute force
   past its bound or past a value of 10^6 give no verdict, and a case is
   wrong when two verdicts it has differ.

   Also checked: a variable named with the nondeterministic prefix but not in
   one of the two forms the reader makes ([#nondetN], [#nondetN_<bits>_<s|u>])
   is never read by the search: with the fold off, a system that reads one
   in a guard is declined.  And a copy whose source is not of its target's
   sort is never read either: each case is also given with the source of
   every integer copy [x := y] made a 1-bit bit-vector, and that system
   must be declined with the fold off (counted where the case as built is
   decided with the fold off, so that only the copy's sort can make the
   search decline; with the fold on it may be decided, since the fold drops
   the edges that leave an unreachable location).

   Fixed seed; exit status 0 when no case is wrong, 1 otherwise; the wrong
   cases are printed as T2-like text with the verdicts.  The wide search
   is also held to the two refusals above (a malformed name read, a copy
   from another sort), and [lts_explicit_wide] is checked to load from JSON
   (absent: false; given: as given).

   A second family of as many cases, on the seed SEED + 1, is made of
   bit-vector systems of widths 4 and 2 with [extract], [zero_extend],
   [sign_extend], [bvand] with a low mask and [bvurem] by a power of two,
   and the unsigned and signed orders; the wide search, without and with
   shifted tags, is compared there with a brute force over every bit
   pattern, and counted on a line of its own.
     lts_explicit_search_random.exe [CASES] [SEED] *)
open Core
open Ast
open Ast.LogicOld
module P = LTS.Problem
module ES = LTS.ExplicitSearch

type sort = SI | SB of int
type nd_kind = Unsized | Sized of int * bool

type term =
  | Var of int
  | Nd of int
  | Const of int
  | Add of term * term
  | Sub of term * term
  | Mul of term * term

type atom = Eq of term * term | Neq of term * term | Lt of term * term

type guard =
  | GTrue
  | GFalse
  | GA of sort * atom
  | GNot of guard
  | GAnd of guard * guard
  | GOr of guard * guard

type cmd =
  | Assume of guard
  | Asg of int * term
  | Seq of cmd * cmd
  | Choice of cmd * cmd

type edge = { src : int; dst : int; nds : (nd_kind * sort) array; cmd : cmd }

type sys = {
  vars : (string * sort) array;
  edges : edge list;
  bogus : int option; (* the integer variable given a malformed #nondet name *)
}

(* ---------------------------------------------------------------- *)
(* generation *)

let gen_case rs =
  let int st n = Random.State.int st n in
  let n_int = 1 + int rs 3 in
  let n_bv = if int rs 2 = 0 then 0 else 1 + int rs 2 in
  let vars =
    Array.append
      (Array.init n_int ~f:(fun i -> (sprintf "x%d" i, SI)))
      (Array.init n_bv ~f:(fun i -> (sprintf "b%d" i, SB (1 + int rs 2))))
  in
  let bogus_names = [| "#nondetq"; "#nondet7_x"; "#nondetq_8_s"; "#nondet_3"; "#nondet3_8" |] in
  let bogus = if int rs 25 = 0 then Some (int rs n_int) else None in
  let vars =
    match bogus with
    | Some i ->
        let v = Array.copy vars in
        v.(i) <- (bogus_names.(int rs (Array.length bogus_names)), SI);
        v
    | None -> vars
  in
  let nlocs = 1 + int rs 4 in
  let int_vars = List.init n_int ~f:Fn.id in
  let bv_vars = List.init n_bv ~f:(fun i -> n_int + i) in
  let pick l = List.nth_exn l (int rs (List.length l)) in
  let gen_edge () =
    let nds = ref [] in
    let new_nd kind sort =
      (* reuse an earlier one of the same sort now and then *)
      let same =
        List.filter_mapi (List.rev !nds) ~f:(fun i (k, s) ->
            if Stdlib.( = ) s sort && Stdlib.( = ) k kind then Some i else None)
      in
      if (not (List.is_empty same)) && (int rs 4 = 0 || List.length !nds >= 3) then Nd (pick same)
      else (
        nds := (kind, sort) :: !nds;
        Nd (List.length !nds - 1))
    in
    let int_nd () =
      let kind =
        if int rs 10 < 7 then Unsized
        else Sized ([| 1; 2; 8 |].(int rs 3), int rs 2 = 0)
      in
      new_nd kind SI
    in
    let const () = int rs 3 in
    let rec int_term depth =
      match int rs 10 with
      | 0 | 1 | 2 -> Const (const ())
      | 3 | 4 | 5 -> Var (pick int_vars)
      | 6 -> int_nd ()
      | _ when depth > 0 -> (
          let a = int_term (depth - 1) and b = int_term (depth - 1) in
          match int rs 3 with 0 -> Add (a, b) | 1 -> Sub (a, b) | _ -> Mul (a, b))
      | _ -> Var (pick int_vars)
    in
    let bv_term w depth =
      let bvs = List.filter bv_vars ~f:(fun i -> Stdlib.( = ) (snd vars.(i)) (SB w)) in
      let rec go depth =
        match int rs 8 with
        | 0 | 1 -> Const (int rs (1 lsl w))
        | 2 | 3 | 4 when not (List.is_empty bvs) -> Var (pick bvs)
        | 5 -> new_nd Unsized (SB w)
        | _ when depth > 0 -> (
            let a = go (depth - 1) and b = go (depth - 1) in
            match int rs 3 with 0 -> Add (a, b) | 1 -> Sub (a, b) | _ -> Mul (a, b))
        | _ -> Const (int rs (1 lsl w))
      in
      go depth
    in
    let atom_of a b = match int rs 20 with n when n < 9 -> Eq (a, b) | n when n < 16 -> Neq (a, b) | _ -> Lt (a, b) in
    let rec guard depth =
      match int rs 20 with
      | 0 -> GTrue
      | 1 -> GFalse
      | 2 | 3 when depth > 0 -> GNot (guard (depth - 1))
      | 4 | 5 | 6 when depth > 0 -> GAnd (guard (depth - 1), guard (depth - 1))
      | 7 | 8 when depth > 0 -> GOr (guard (depth - 1), guard (depth - 1))
      | _ ->
          if (not (List.is_empty bv_vars)) && int rs 3 = 0 then (
            let w = match snd vars.(pick bv_vars) with SB w -> w | SI -> assert false in
            let d = if int rs 4 = 0 then 1 else 0 in
            GA (SB w, atom_of (bv_term w d) (bv_term w 0)))
          else
            let d = if int rs 5 = 0 then 1 else 0 in
            GA (SI, atom_of (int_term d) (int_term 0))
    in
    let basic () =
      if int rs 10 < 3 then Assume (guard 2)
      else if (not (List.is_empty bv_vars)) && int rs 3 = 0 then (
        let b = pick bv_vars in
        let w = match snd vars.(b) with SB w -> w | SI -> assert false in
        Asg (b, bv_term w (if int rs 3 = 0 then 1 else 0)))
      else
        let x = pick int_vars in
        match int rs 20 with
        | n when n < 7 -> Asg (x, Const (const ()))
        | n when n < 10 -> Asg (x, Var (pick int_vars))
        | n when n < 14 -> Asg (x, int_nd ())
        | _ -> Asg (x, int_term 1)
    in
    let seq () =
      let n = 1 + int rs 3 in
      List.fold (List.init (n - 1) ~f:(fun _ -> basic ())) ~init:(basic ()) ~f:(fun a b -> Seq (a, b))
    in
    let cmd = if int rs 8 = 0 then Choice (seq (), seq ()) else seq () in
    { src = int rs nlocs; dst = int rs nlocs; nds = Array.of_list (List.rev !nds); cmd }
  in
  let n_edges = 1 + int rs 6 in
  (* the first edge leaves the start, so most systems have a run *)
  let edges = List.init n_edges ~f:(fun i -> let e = gen_edge () in if i = 0 then { e with src = 0 } else e) in
  { vars; edges; bogus }

(* ---------------------------------------------------------------- *)
(* brute force over concrete values *)

exception Too_big

let brute ~window ~max_states sys =
  let wrap s v = match s with SI -> if abs v > 1_000_000 then raise Too_big else v | SB w -> v land ((1 lsl w) - 1) in
  let rec ev s env nd = function
    | Var i -> env.(i)
    | Nd i -> nd.(i)
    | Const c -> wrap s c
    | Add (a, b) -> wrap s (ev s env nd a + ev s env nd b)
    | Sub (a, b) -> wrap s (ev s env nd a - ev s env nd b)
    | Mul (a, b) -> wrap s (ev s env nd a * ev s env nd b)
  in
  let rec eg env nd = function
    | GTrue -> true
    | GFalse -> false
    | GA (s, Eq (a, b)) -> ev s env nd a = ev s env nd b
    | GA (s, Neq (a, b)) -> ev s env nd a <> ev s env nd b
    | GA (s, Lt (a, b)) -> ev s env nd a < ev s env nd b
    | GNot g -> not (eg env nd g)
    | GAnd (a, b) -> eg env nd a && eg env nd b
    | GOr (a, b) -> eg env nd a || eg env nd b
  in
  let rec exec env nd = function
    | Assume g -> if eg env nd g then [ env ] else []
    | Asg (x, t) ->
        let e = Array.copy env in
        e.(x) <- ev (snd sys.vars.(x)) env nd t;
        [ e ]
    | Seq (a, b) -> List.concat_map (exec env nd a) ~f:(fun e -> exec e nd b)
    | Choice (a, b) -> exec env nd a @ exec env nd b
  in
  let values_of = function
    | SI -> window
    | SB w -> List.init (1 lsl w) ~f:Fn.id
  in
  let nd_values (kind, s) =
    match (kind, s) with
    | Unsized, s -> values_of s
    | Sized (bits, signed), SI ->
        let lo, hi = if signed then (-(1 lsl (bits - 1)), (1 lsl (bits - 1)) - 1) else (0, (1 lsl bits) - 1) in
        List.filter window ~f:(fun v -> v >= lo && v <= hi)
    | Sized _, SB _ -> assert false
  in
  let rec product = function
    | [] -> [ [] ]
    | l :: ls -> List.concat_map l ~f:(fun v -> List.map (product ls) ~f:(fun r -> v :: r))
  in
  let edge_nds = List.map sys.edges ~f:(fun e -> (e, List.map (product (List.map (Array.to_list e.nds) ~f:nd_values)) ~f:Array.of_list)) in
  (* a bound on the commands executed, beside the bound on configurations:
     the draws multiply the successors of each one *)
  let work = ref 0 in
  let succs (l, env) =
    List.concat_map edge_nds ~f:(fun (e, nds) ->
        if e.src <> l then []
        else
          List.concat_map nds ~f:(fun nd ->
              incr work;
              if !work > 2_000_000 then raise Too_big;
              List.map (exec env nd e.cmd) ~f:(fun e' -> (e.dst, e'))))
  in
  let key (l, env) = String.concat ~sep:"," (List.map (l :: Array.to_list env) ~f:string_of_int) in
  let mark = Hashtbl.create (module String) in
  let exception Found in
  let exception Bound in
  try
    let inits = product (Array.to_list (Array.map sys.vars ~f:(fun (_, s) -> values_of s))) in
    List.iter inits ~f:(fun env ->
        let root = (0, Array.of_list env) in
        let kr = key root in
        if not (Hashtbl.mem mark kr) then (
          Hashtbl.set mark ~key:kr ~data:0;
          let stack = Stack.create () in
          Stack.push stack (kr, ref (succs root));
          while not (Stack.is_empty stack) do
            let k, rest = Stack.top_exn stack in
            match !rest with
            | [] ->
                Hashtbl.set mark ~key:k ~data:1;
                ignore (Stack.pop_exn stack : string * (int * int array) list ref)
            | c :: tl -> (
                rest := tl;
                let kc = key c in
                match Hashtbl.find mark kc with
                | Some 0 -> raise Found
                | Some _ -> ()
                | None ->
                    if Hashtbl.length mark >= max_states then raise Bound;
                    Hashtbl.set mark ~key:kc ~data:0;
                    Stack.push stack (kc, ref (succs c)))
          done));
    Some ES.Terminates
  with
  | Found -> Some ES.Infinite_run
  | Bound | Too_big -> None

(* ---------------------------------------------------------------- *)
(* the system as CoAR's term language *)

let lts_of sys =
  let name i = Ident.Tvar (fst sys.vars.(i)) in
  let sort_of = function SI -> T_int.SInt | SB w -> T_bv.SBV (Some w) in
  let trans =
    List.map sys.edges ~f:(fun e ->
        let ndv =
          Array.map e.nds ~f:(fun (k, s) ->
              let x = P.mk_nondet (match k with Unsized -> None | Sized (b, sg) -> Some (b, sg)) in
              (x, sort_of s))
        in
        let rec tm s = function
          | Var i -> Term.mk_var (name i) (sort_of s)
          | Nd i -> Term.mk_var (fst ndv.(i)) (snd ndv.(i))
          | Const c -> (
              match s with SI -> T_int.mk_int (Z.of_int c) | SB w -> T_bv.mk_bvnum ~size:(Some w) (Z.of_int c))
          | Add (a, b) -> (
              match s with SI -> T_int.mk_add (tm s a) (tm s b) | SB w -> T_bv.mk_bvadd ~size:(Some w) (tm s a) (tm s b))
          | Sub (a, b) -> (
              match s with SI -> T_int.mk_sub (tm s a) (tm s b) | SB w -> T_bv.mk_bvsub ~size:(Some w) (tm s a) (tm s b))
          | Mul (a, b) -> (
              match s with SI -> T_int.mk_mul (tm s a) (tm s b) | SB w -> T_bv.mk_bvmul ~size:(Some w) (tm s a) (tm s b))
        in
        let rec gd = function
          | GTrue -> Formula.mk_true ()
          | GFalse -> Formula.mk_false ()
          | GA (s, Eq (a, b)) -> Formula.mk_atom (T_bool.mk_eq (tm s a) (tm s b))
          | GA (s, Neq (a, b)) -> Formula.mk_atom (T_bool.mk_neq (tm s a) (tm s b))
          | GA ((SI as s), Lt (a, b)) -> Formula.mk_atom (T_int.mk_lt (tm s a) (tm s b))
          | GA ((SB w as s), Lt (a, b)) ->
              Formula.mk_atom (T_bv.mk_bvlt ~size:(Some w) ~signed:(Some false) (tm s a) (tm s b))
          | GNot g -> Formula.mk_neg (gd g)
          | GAnd (a, b) -> Formula.mk_and (gd a) (gd b)
          | GOr (a, b) -> Formula.mk_or (gd a) (gd b)
        in
        let rec cm = function
          | Assume g -> P.Assume (gd g)
          | Asg (x, t) ->
              let s = snd sys.vars.(x) in
              P.Subst ((name x, sort_of s), tm s t)
          | Seq (a, b) -> P.Seq (cm a, cm b)
          | Choice (a, b) -> P.Choice (cm a, cm b)
        in
        (string_of_int e.src, cm e.cmd, string_of_int e.dst))
  in
  let types = Array.to_list (Array.mapi sys.vars ~f:(fun i (_, s) -> (name i, sort_of s))) in
  ((Some "0", types, None, None, trans, None) : P.lts)

(* ---------------------------------------------------------------- *)
(* T2 text, for a system T2 can write; also how a wrong case is printed *)

let t2_text ~strict sys =
  let exception No in
  try
    if strict && (Option.is_some sys.bogus || Array.exists sys.vars ~f:(fun (_, s) -> Stdlib.( <> ) s SI)) then raise No;
    let buf = Buffer.create 256 in
    Buffer.add_string buf "START: 0;\n";
    List.iter sys.edges ~f:(fun e ->
        let used = Array.create ~len:(Array.length e.nds) false in
        let nd_text i =
          if strict && used.(i) then raise No;
          used.(i) <- true;
          match e.nds.(i) with
          | Unsized, _ -> "nondet()"
          | Sized (8, true), _ -> "nondet_char()"
          | Sized (8, false), _ -> "nondet_uchar()"
          | Sized (b, s), _ -> if strict then raise No else sprintf "nondet_%d_%s()" b (if s then "s" else "u")
        in
        let rec tm ~top = function
          | Var i -> fst sys.vars.(i)
          | Nd i -> if strict && not top then raise No else nd_text i
          | Const c -> string_of_int c
          | Add (a, b) -> sprintf "(%s + %s)" (tm ~top:false a) (tm ~top:false b)
          | Sub (a, b) -> sprintf "(%s - %s)" (tm ~top:false a) (tm ~top:false b)
          | Mul (a, b) -> sprintf "(%s * %s)" (tm ~top:false a) (tm ~top:false b)
        in
        let rec gd = function
          | GTrue -> "0 = 0"
          | GFalse -> "0 != 0"
          | GA (_, Eq (a, b)) -> sprintf "%s = %s" (tm ~top:false a) (tm ~top:false b)
          | GA (_, Neq (a, b)) -> sprintf "%s != %s" (tm ~top:false a) (tm ~top:false b)
          | GA (_, Lt (a, b)) -> sprintf "%s < %s" (tm ~top:false a) (tm ~top:false b)
          | GNot g -> sprintf "!(%s)" (gd g)
          | GAnd (a, b) -> sprintf "(%s) && (%s)" (gd a) (gd b)
          | GOr (a, b) -> sprintf "(%s) || (%s)" (gd a) (gd b)
        in
        let rec cm = function
          | Assume g -> [ sprintf "assume(%s);" (gd g) ]
          | Asg (x, t) -> [ sprintf "%s := %s;" (fst sys.vars.(x)) (tm ~top:true t) ]
          | Seq (a, b) -> cm a @ cm b
          | Choice (a, b) ->
              if strict then raise No
              else [ "CHOICE {" ] @ cm a @ [ "} OR {" ] @ cm b @ [ "}" ]
        in
        Buffer.add_string buf (sprintf "FROM: %d;\n" e.src);
        List.iter (cm e.cmd) ~f:(fun l -> Buffer.add_string buf ("  " ^ l ^ "\n"));
        Buffer.add_string buf (sprintf "TO: %d;\n" e.dst));
    Some (Buffer.contents buf)
  with No -> None

let describe sys =
  let header =
    String.concat ~sep:" "
      (Array.to_list (Array.map sys.vars ~f:(fun (n, s) -> match s with SI -> n ^ ":int" | SB w -> sprintf "%s:bv(%d)" n w)))
  in
  let nds =
    String.concat ~sep:"; "
      (List.mapi sys.edges ~f:(fun i e ->
           sprintf "edge %d nondets [%s]" i
             (String.concat ~sep:","
                (Array.to_list
                   (Array.map e.nds ~f:(fun (k, s) ->
                        (match k with Unsized -> "u" | Sized (b, sg) -> sprintf "%d%s" b (if sg then "s" else "u"))
                        ^ match s with SI -> "" | SB w -> sprintf "/bv%d" w))))))
  in
  sprintf "// vars %s\n// %s\n%s" header nds (Option.value ~default:"" (t2_text ~strict:false sys))

(* ---------------------------------------------------------------- *)

let max_states = 100_000

(* as [Solver.lts_explicit_answer] calls them *)
let search ~fold lts =
  let lts =
    if fold <= 0 then lts
    else match ES.fold_constant_values ~max_values:fold lts with Some (lts', _) -> lts' | None -> lts
  in
  Option.map (ES.decide ~max_states lts) ~f:fst

let search_wide ?(offsets = false) lts =
  match ES.decide_wide ~offsets ~max_states ~max_values:16 lts with
  | ES.Wide_decided (v, _) -> Some v
  | Wide_declined _ | Wide_stopped _ | Wide_bound _ -> None

let str = function None -> "-" | Some ES.Terminates -> "YES" | Some ES.Infinite_run -> "NO"

let rec guard_reads_var i = function
  | GTrue | GFalse -> false
  | GA (_, (Eq (a, b) | Neq (a, b) | Lt (a, b))) -> term_reads i a || term_reads i b
  | GNot g -> guard_reads_var i g
  | GAnd (a, b) | GOr (a, b) -> guard_reads_var i a || guard_reads_var i b

and term_reads i = function
  | Var j -> i = j
  | Nd _ | Const _ -> false
  | Add (a, b) | Sub (a, b) | Mul (a, b) -> term_reads i a || term_reads i b

(* [lts] with the source of every integer copy made a 1-bit bit-vector, and
   whether there was one *)
let mis_sort_copies ((s, types, e, c, trans, b) : P.lts) =
  let changed = ref false in
  let rec cm = function
    | P.Subst ((x, T_int.SInt), Term.Var (y, T_int.SInt, info)) ->
        changed := true;
        P.Subst ((x, T_int.SInt), Term.mk_var ~info y (T_bv.SBV (Some 1)))
    | P.Seq (a, b) -> P.Seq (cm a, cm b)
    | P.Choice (a, b) -> P.Choice (cm a, cm b)
    | c -> c
  in
  let trans = List.map trans ~f:(fun (l, c, l') -> (l, cm c, l')) in
  (((s, types, e, c, trans, b) : P.lts), !changed)

let rec cmd_guard_reads i = function
  | Asg _ -> false
  | Assume g -> guard_reads_var i g
  | Seq (a, b) | Choice (a, b) -> cmd_guard_reads i a || cmd_guard_reads i b

(* ---------------------------------------------------------------- *)
(* A second family, on its own seed so the stream above is unchanged:
   bit-vector systems of width 4 (whose default cells are [1, 6] and
   [9, 14]) and width 2, with the forms the wide search with shifted tags
   reads without refining -- a constant added or subtracted, [extract] of
   two bits, [zero_extend] and [sign_extend] from width 2 to 4, [bvand]
   with [2^K - 1] and [bvurem] by [2^K] -- and the unsigned and signed
   orders, so that its low-bit splits, its widening of a tag across the
   signed half and its positions are all compared with a brute force over
   every bit pattern, which is exact here (no integer, so no window). *)

type bterm =
  | BVar of int
  | BNd of int
  | BConst of int
  | BAdd of bterm * bterm
  | BSub of bterm * bterm
  | BExt of int * int * bterm (* extract (h, l) of a width-4 term *)
  | BZx of bterm (* zero_extend of a width-2 term to width 4 *)
  | BSx of bterm (* sign_extend of a width-2 term to width 4 *)
  | BMask of int * bterm (* bvand with 2^K - 1 *)
  | BUrem of int * bterm (* bvurem by 2^K *)

type batom = BEq | BNeq | BUlt | BSlt

type bguard =
  | BTrue
  | BA of int * batom * bterm * bterm (* the width, the relation, its sides *)
  | BNot of bguard
  | BAnd of bguard * bguard
  | BOr of bguard * bguard

type bcmd = BAssume of bguard | BAsg of int * bterm | BSeq of bcmd * bcmd | BChoice of bcmd * bcmd
type bedge = { bsrc : int; bdst : int; bnds : int array (* each draw's width *); bcmd : bcmd }
type bsys = { bvars : int array (* each variable's width *); bedges : bedge list }

let gen_bv_case rs =
  let int n = Random.State.int rs n in
  let n4 = 1 + int 2 and n2 = int 2 in
  let bvars = Array.append (Array.create ~len:n4 4) (Array.create ~len:n2 2) in
  let of_width w = List.filter (List.init (Array.length bvars) ~f:Fn.id) ~f:(fun i -> bvars.(i) = w) in
  let pick l = List.nth_exn l (int (List.length l)) in
  let nlocs = 1 + int 3 in
  let gen_edge () =
    let nds = ref [] in
    (* at most two draws per edge, so that the brute force stays small *)
    let nd w =
      let same = List.filter_mapi (List.rev !nds) ~f:(fun i w' -> if w' = w then Some i else None) in
      if List.length !nds >= 2 || ((not (List.is_empty same)) && int 3 = 0) then
        if List.is_empty same then BConst (int (1 lsl w)) else BNd (pick same)
      else (
        nds := w :: !nds;
        BNd (List.length !nds - 1))
    in
    let rec tm w depth =
      let vs = of_width w in
      match int 12 with
      | 0 | 1 -> BConst (int (1 lsl w))
      | 2 | 3 | 4 when not (List.is_empty vs) -> BVar (pick vs)
      | 5 -> nd w
      | (6 | 7) when depth > 0 ->
          let k = BConst (1 + int ((1 lsl w) - 1)) in
          if int 2 = 0 then BAdd (tm w (depth - 1), k) else BSub (tm w (depth - 1), k)
      | 8 when depth > 0 && w = 2 ->
          let h = 1 + int 3 in
          BExt (h, h - 1, tm 4 (depth - 1))
      | 8 when depth > 0 -> if int 2 = 0 then BZx (tm 2 (depth - 1)) else BSx (tm 2 (depth - 1))
      | 9 when depth > 0 && w = 4 -> BMask (1 + int 3, tm 4 (depth - 1))
      | 10 when depth > 0 && w = 4 -> BUrem (1 + int 3, tm 4 (depth - 1))
      | 11 when depth > 0 -> BAdd (tm w (depth - 1), tm w (depth - 1))
      | _ -> if List.is_empty vs then BConst (int (1 lsl w)) else BVar (pick vs)
    in
    let rec guard depth =
      match int 12 with
      | 0 -> BTrue
      | 1 | 2 when depth > 0 -> BNot (guard (depth - 1))
      | 3 | 4 when depth > 0 -> BAnd (guard (depth - 1), guard (depth - 1))
      | 5 when depth > 0 -> BOr (guard (depth - 1), guard (depth - 1))
      | _ ->
          let w = if n2 > 0 && int 3 = 0 then 2 else 4 in
          let rel = match int 8 with 0 | 1 | 2 -> BEq | 3 | 4 -> BNeq | 5 | 6 -> BUlt | _ -> BSlt in
          BA (w, rel, tm w 2, tm w 1)
    in
    let basic () =
      if int 10 < 4 then BAssume (guard 2)
      else
        let x = int (Array.length bvars) in
        BAsg (x, tm bvars.(x) 2)
    in
    let seq () =
      let n = 1 + int 3 in
      List.fold (List.init (n - 1) ~f:(fun _ -> basic ())) ~init:(basic ()) ~f:(fun a b -> BSeq (a, b))
    in
    let bcmd = if int 8 = 0 then BChoice (seq (), seq ()) else seq () in
    { bsrc = int nlocs; bdst = int nlocs; bnds = Array.of_list (List.rev !nds); bcmd }
  in
  let n_edges = 1 + int 5 in
  let bedges = List.init n_edges ~f:(fun i -> let e = gen_edge () in if i = 0 then { e with bsrc = 0 } else e) in
  { bvars; bedges }

(* every operand's width is the context's except below an extension or an
   extract, which fix their own *)
let rec beval w env nd t =
  let m = (1 lsl w) - 1 in
  match t with
  | BVar i -> env.(i)
  | BNd i -> nd.(i)
  | BConst c -> c land m
  | BAdd (a, b) -> (beval w env nd a + beval w env nd b) land m
  | BSub (a, b) -> (beval w env nd a - beval w env nd b) land m
  | BExt (h, l, a) -> (beval 4 env nd a lsr l) land ((1 lsl (h - l + 1)) - 1)
  | BZx a -> beval 2 env nd a
  | BSx a ->
      let v = beval 2 env nd a in
      if v >= 2 then v + 12 else v
  | BMask (k, a) -> beval 4 env nd a land ((1 lsl k) - 1)
  | BUrem (k, a) -> beval 4 env nd a mod (1 lsl k)

let brute_bv sys =
  let signed w v = if v >= 1 lsl (w - 1) then v - (1 lsl w) else v in
  let rec eg env nd = function
    | BTrue -> true
    | BA (w, rel, a, b) -> (
        let x = beval w env nd a and y = beval w env nd b in
        match rel with BEq -> x = y | BNeq -> x <> y | BUlt -> x < y | BSlt -> signed w x < signed w y)
    | BNot g -> not (eg env nd g)
    | BAnd (a, b) -> eg env nd a && eg env nd b
    | BOr (a, b) -> eg env nd a || eg env nd b
  in
  let rec exec env nd = function
    | BAssume g -> if eg env nd g then [ env ] else []
    | BAsg (x, t) ->
        let e = Array.copy env in
        e.(x) <- beval sys.bvars.(x) env nd t;
        [ e ]
    | BSeq (a, b) -> List.concat_map (exec env nd a) ~f:(fun e -> exec e nd b)
    | BChoice (a, b) -> exec env nd a @ exec env nd b
  in
  let rec product = function
    | [] -> [ [] ]
    | l :: ls -> List.concat_map l ~f:(fun v -> List.map (product ls) ~f:(fun r -> v :: r))
  in
  let all w = List.init (1 lsl w) ~f:Fn.id in
  let edge_nds =
    List.map sys.bedges ~f:(fun e -> (e, List.map (product (List.map (Array.to_list e.bnds) ~f:all)) ~f:Array.of_list))
  in
  let succs (l, env) =
    List.concat_map edge_nds ~f:(fun (e, nds) ->
        if e.bsrc <> l then []
        else List.concat_map nds ~f:(fun nd -> List.map (exec env nd e.bcmd) ~f:(fun e' -> (e.bdst, e'))))
  in
  let key (l, env) = String.concat ~sep:"," (List.map (l :: Array.to_list env) ~f:string_of_int) in
  let mark = Hashtbl.create (module String) in
  let exception Found in
  try
    List.iter (product (List.map (Array.to_list sys.bvars) ~f:all)) ~f:(fun env ->
        let root = (0, Array.of_list env) in
        let kr = key root in
        if not (Hashtbl.mem mark kr) then (
          Hashtbl.set mark ~key:kr ~data:0;
          let stack = Stack.create () in
          Stack.push stack (kr, ref (succs root));
          while not (Stack.is_empty stack) do
            let k, rest = Stack.top_exn stack in
            match !rest with
            | [] ->
                Hashtbl.set mark ~key:k ~data:1;
                ignore (Stack.pop_exn stack : string * (int * int array) list ref)
            | c :: tl -> (
                rest := tl;
                let kc = key c in
                match Hashtbl.find mark kc with
                | Some 0 -> raise Found
                | Some _ -> ()
                | None ->
                    Hashtbl.set mark ~key:kc ~data:0;
                    Stack.push stack (kc, ref (succs c)))
          done));
    ES.Terminates
  with Found -> ES.Infinite_run

let lts_of_bv sys =
  let name i = Ident.Tvar (sprintf "b%d" i) in
  let sort w = T_bv.SBV (Some w) in
  let trans =
    List.map sys.bedges ~f:(fun e ->
        let ndv = Array.map e.bnds ~f:(fun w -> (P.mk_nondet None, w)) in
        let rec tm w = function
          | BVar i -> Term.mk_var (name i) (sort w)
          | BNd i -> Term.mk_var (fst ndv.(i)) (sort (snd ndv.(i)))
          | BConst c -> T_bv.mk_bvnum ~size:(Some w) (Z.of_int (c land ((1 lsl w) - 1)))
          | BAdd (a, b) -> T_bv.mk_bvadd ~size:(Some w) (tm w a) (tm w b)
          | BSub (a, b) -> T_bv.mk_bvsub ~size:(Some w) (tm w a) (tm w b)
          | BExt (h, l, a) -> T_bv.mk_bvextract ~size:(Some 4) h l (tm 4 a)
          | BZx a -> T_bv.mk_bvzext ~size:(Some 2) 2 (tm 2 a)
          | BSx a -> T_bv.mk_bvsext ~size:(Some 2) 2 (tm 2 a)
          | BMask (k, a) -> T_bv.mk_bvand ~size:(Some 4) (tm 4 a) (T_bv.mk_bvnum ~size:(Some 4) (Z.of_int ((1 lsl k) - 1)))
          | BUrem (k, a) ->
              T_bv.mk_bvrem ~size:(Some 4) ~signed:(Some false) (tm 4 a) (T_bv.mk_bvnum ~size:(Some 4) (Z.of_int (1 lsl k)))
        in
        let rec gd = function
          | BTrue -> Formula.mk_true ()
          | BA (w, BEq, a, b) -> Formula.mk_atom (T_bool.mk_eq (tm w a) (tm w b))
          | BA (w, BNeq, a, b) -> Formula.mk_atom (T_bool.mk_neq (tm w a) (tm w b))
          | BA (w, BUlt, a, b) -> Formula.mk_atom (T_bv.mk_bvlt ~size:(Some w) ~signed:(Some false) (tm w a) (tm w b))
          | BA (w, BSlt, a, b) -> Formula.mk_atom (T_bv.mk_bvlt ~size:(Some w) ~signed:(Some true) (tm w a) (tm w b))
          | BNot g -> Formula.mk_neg (gd g)
          | BAnd (a, b) -> Formula.mk_and (gd a) (gd b)
          | BOr (a, b) -> Formula.mk_or (gd a) (gd b)
        in
        let rec cm = function
          | BAssume g -> P.Assume (gd g)
          | BAsg (x, t) -> P.Subst ((name x, sort sys.bvars.(x)), tm sys.bvars.(x) t)
          | BSeq (a, b) -> P.Seq (cm a, cm b)
          | BChoice (a, b) -> P.Choice (cm a, cm b)
        in
        (string_of_int e.bsrc, cm e.bcmd, string_of_int e.bdst))
  in
  let types = Array.to_list (Array.mapi sys.bvars ~f:(fun i w -> (name i, sort w))) in
  ((Some "0", types, None, None, trans, None) : P.lts)

(* the counts of the second family and its wrong cases *)
let bv_family ~cases ~seed =
  let rs = Random.State.make [| seed |] in
  let wrong = ref 0 and dw = ref 0 and dwo = ref 0 and off_only = ref 0 and split = ref 0 and tagged = ref 0 in
  let yes = ref 0 and no = ref 0 in
  for case = 1 to cases do
    let sys = gen_bv_case rs in
    let lts = lts_of_bv sys in
    let line = ref "" in
    let run offsets =
      match ES.decide_wide ~offsets ~stats:(fun s -> line := s) ~max_states ~max_values:16 lts with
      | ES.Wide_decided (v, _) -> Some v
      | Wide_declined _ | Wide_stopped _ | Wide_bound _ -> None
    in
    let vw = run false in
    let vo = run true in
    (* the summary line of the run with shifted tags *)
    let field name =
      List.find_map (String.split !line ~on:' ') ~f:(fun f ->
          match String.lsplit2 f ~on:'=' with Some (n, v) when String.equal n name -> Int.of_string_opt v | _ -> None)
    in
    if Option.value ~default:0 (field "lowbits-splits") > 0 then incr split;
    if Option.value ~default:0 (field "R") > 0 then incr tagged;
    let bf = brute_bv sys in
    (match bf with ES.Terminates -> incr yes | ES.Infinite_run -> incr no);
    if Option.is_some vw then incr dw;
    if Option.is_some vo then incr dwo;
    if Option.is_some vo && Option.is_none vw then incr off_only;
    let bad v = match v with Some v -> Stdlib.( <> ) v bf | None -> false in
    if bad vw || bad vo then (
      incr wrong;
      printf "bit-vector case %d WRONG: brute=%s wide=%s wide-offsets=%s\n%s\n" case (str (Some bf)) (str vw) (str vo)
        (P.str_of_lts lts))
  done;
  printf
    "%d bit-vector cases of widths 4 and 2: brute force YES %d, NO %d; wide search decided %d, with shifted tags %d (%d \
     only with them; %d with a low-bit split, %d with a tag held); %d wrong\n"
    cases !yes !no !dw !dwo !off_only !split !tagged !wrong;
  !wrong

let () =
  let cases = if Array.length (Sys.get_argv ()) > 1 then Int.of_string (Sys.get_argv ()).(1) else 1000 in
  let seed = if Array.length (Sys.get_argv ()) > 2 then Int.of_string (Sys.get_argv ()).(2) else 20261127 in
  let rs = Random.State.make [| seed |] in
  let window1 = List.range (-3) 6 and window2 = List.range (-8) 13 in
  let wrong = ref 0 and decided0 = ref 0 and decided16 = ref 0 and folded_only = ref 0 in
  let brute_none = ref 0 and widened = ref 0 and parsed = ref 0 and with_bv = ref 0 and bogus_checked = ref 0 in
  let mis_checked = ref 0 in
  let decided_wide = ref 0 and decided_pwide = ref 0 and wide_only = ref 0 in
  let decided_off = ref 0 and off_only = ref 0 in
  (* the switch loads from JSON: absent, the default false; given, as given *)
  let json_ok =
    let wide j = Result.map (MuVal.Config.of_yojson j) ~f:(fun (c : MuVal.Config.t) -> c.lts_explicit_wide) in
    match (wide (`Assoc []), wide (`Assoc [ ("lts_explicit_wide", `Bool true) ])) with
    | Ok false, Ok true -> true
    | _ ->
        printf "lts_explicit_wide does not load from JSON as declared\n";
        false
  in
  if not json_ok then incr wrong;
  let yes = ref 0 and no = ref 0 in
  for case = 1 to cases do
    let sys = gen_case rs in
    if Array.exists sys.vars ~f:(fun (_, s) -> Stdlib.( <> ) s SI) then incr with_bv;
    let lts = lts_of sys in
    let v0 = search ~fold:0 lts and v16 = search ~fold:16 lts and vw = search_wide lts in
    let vo = search_wide ~offsets:true lts in
    if Option.is_some vo then incr decided_off;
    if Option.is_some vo && Option.is_none vw then incr off_only;
    let p0, p16, pw =
      match t2_text ~strict:true sys with
      | None -> (None, None, None)
      | Some text -> (
          match LTS.Parser.from_string ~integers:Ast.IntegerReading.Mathematical text with
          | Ok plts ->
              incr parsed;
              (search ~fold:0 plts, search ~fold:16 plts, search_wide plts)
          | Error err ->
              incr wrong;
              printf "case %d: the T2 reader refused the rendered text: %s\n%s\n" case (Error.to_string_hum err) text;
              (None, None, None))
    in
    if Option.is_some vw then incr decided_wide;
    if Option.is_some pw then incr decided_pwide;
    if Option.is_some vw && Option.is_none v0 && Option.is_none v16 then incr wide_only;
    let searches =
      [ ("fold0", v0); ("fold16", v16); ("wide", vw); ("wide-offsets", vo); ("parsed-fold0", p0); ("parsed-fold16", p16); ("parsed-wide", pw) ]
    in
    let any_no = List.exists searches ~f:(fun (_, v) -> Stdlib.( = ) v (Some ES.Infinite_run)) in
    let bf =
      match brute ~window:window1 ~max_states sys with
      | Some ES.Terminates when any_no ->
          incr widened;
          brute ~window:window2 ~max_states sys
      | r -> r
    in
    if Option.is_none bf then incr brute_none;
    if Option.is_some v0 then incr decided0;
    if Option.is_some v16 then incr decided16;
    if Option.is_none v0 && Option.is_some v16 then incr folded_only;
    (match bf with Some ES.Terminates -> incr yes | Some ES.Infinite_run -> incr no | None -> ());
    let all = ("brute", bf) :: searches in
    let verdicts = List.filter_map all ~f:snd in
    let disagree =
      match verdicts with
      | [] -> false
      | v :: vs -> List.exists vs ~f:(fun w -> Stdlib.( <> ) v w)
    in
    (* a malformed #nondet name read by a guard: the search (fold off) must
       decline, since it cannot tell what such a name stands for *)
    let bogus_read =
      match sys.bogus with
      | Some i -> List.exists sys.edges ~f:(fun e -> cmd_guard_reads i e.cmd)
      | None -> false
    in
    if bogus_read then incr bogus_checked;
    let bogus_wrong = bogus_read && (Option.is_some v0 || Option.is_some vw) in
    (* a copy from a source of another sort: the search must decline *)
    let mis_wrong =
      match mis_sort_copies lts with
      | lts_mis, true ->
          if Option.is_some v0 then incr mis_checked;
          Option.is_some (search ~fold:0 lts_mis) || Option.is_some (search_wide lts_mis)
      | _, false -> false
    in
    if disagree || bogus_wrong || mis_wrong then (
      incr wrong;
      printf "case %d WRONG%s%s: %s\n%s\n" case
        (if bogus_wrong then " (a malformed #nondet name was read)" else "")
        (if mis_wrong then " (a copy from a source of another sort was read)" else "")
        (String.concat ~sep:" " (List.map all ~f:(fun (n, v) -> n ^ "=" ^ str v)))
        (describe sys))
  done;
  printf
    "%d cases (%d with bit-vector variables, %d read back from T2 text): searched with the fold off %d, with the fold \
     on %d (%d only after folding); brute force YES %d, NO %d, none %d (window widened %d times); malformed #nondet \
     names read %d; copies from another sort declined in %d decided cases; wide search decided %d (%d decided by \
     neither of the others), on the read-back text %d; %d wrong (%.1f s of CPU)\n"
    cases !with_bv !parsed !decided0 !decided16 !folded_only !yes !no !brute_none !widened !bogus_checked !mis_checked
    !decided_wide !wide_only !decided_pwide
    !wrong (Stdlib.Sys.time ());
  printf "wide search with shifted tags (lts_explicit_wide_offsets) decided %d (%d the wide search did not)\n"
    !decided_off !off_only;
  let bv_wrong = bv_family ~cases ~seed:(seed + 1) in
  exit (if !wrong + bv_wrong = 0 then 0 else 1)
