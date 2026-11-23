(* The sequence-axiom fallback asked in a forked copy of the process
   ([Z3interface.ask_seq_axiom_question] with a runner set, as the PCSat
   configuration field [z3.seq_axiom_fork] sets it), held to its contract:
   - the forked fallback proves exactly what the in-process fallback proves on
     the same questions: the sequence laws, and none of the formulas that are
     false on native sequences;
   - the question is asked in the copy: the copy count grows by one per asked
     question and this process makes no Z3 context while they are asked;
   - a copy that is killed (or dies) gives no proof, a copy that cannot be
     made leaves the question to this process, and no copy is left behind;
   - through [with_seq_axiom_fallback], an undecided answer becomes [`Valid]
     only on a forked proof, and a decided one is returned as it was;
   - a runner set for one domain's scope ([with_seq_axiom_fork_runner]) asks
     the fallback in a copy killed at three times its effective budget, so a
     check that never returns is ended there, and the scope ends on return
     and on raise.

   Build and run with
     dune build --root . test/seq_axiom_fork.exe
     ./_build/default/test/seq_axiom_fork.exe
   Expected output: "N ok, 0 violations"; the exit status is 1 otherwise. *)
open Core
open Ast
open Ast.LogicOld
module Z3i = Z3Smt.Z3interface
module FQ = PCSatCommon.ForkedQuery

let ok = ref 0
let bad = ref 0

let check what cond =
  if cond then incr ok
  else (
    incr bad;
    printf "VIOLATION: %s\n" what)

let fenv = Map.Poly.empty
let budget = 10000
let prove phi = Z3i.prove_valid_by_seq_axioms ~timeout:budget ~id:None fenv phi

let str_of_outcome = function
  | Z3i.SeqAxProved -> "proved"
  | Z3i.SeqAxNotProved r -> "not-proved (" ^ r ^ ")"
  | Z3i.SeqAxDeclined r -> "declined (" ^ r ^ ")"

let is_proved = function Z3i.SeqAxProved -> true | _ -> false
let unforked () = Z3i.set_seq_axiom_fork_runner None
let fork_on () = Z3i.set_seq_axiom_fork_runner (Some (fun ~ms ask -> FQ.run_forked ~ms ask))

(* no child of this process is left: [waitpid] on any child fails *)
let no_child_left () =
  match Core_unix.wait_nohang `Any with
  | exception Core_unix.Unix_error (ECHILD, _, _) -> true
  | None -> false
  | Some _ -> false

let es = T_int.SInt
let sq = T_seq.SSeq es
let v name = Term.mk_var (Ident.Tvar name) es
let sv name = Term.mk_var (Ident.Tvar name) sq
let i n = T_int.mk_int (Z.of_int n)
let cat = T_seq.mk_concat es
let unit_ = T_seq.mk_unit es
let nth = T_seq.mk_nth es
let len = T_seq.mk_len es
let store = T_seq.mk_store es
let extract = T_seq.mk_extract es
let empty = T_seq.mk_empty es
let s = sv "s"
let s1 = sv "s1"
let a = sv "a"
let b = sv "b"
let c = sv "c"
let x = v "x"
let y = v "y"
let k = v "k"
let o = v "o"
let n = v "n"
let range lo t hi = Formula.and_of [ Formula.leq lo t; Formula.lt t hi ]
let fa bounds phi = Formula.mk_forall bounds phi
let kb = [ (Ident.Tvar "k", es) ]

(* the laws and the non-laws of the in-process fallback's own test *)
let laws =
  [
    ( "length of a concatenation",
      Formula.eq (len (cat a b)) (T_int.mk_add (len a) (len b)) );
    ( "left read of a concatenation",
      Formula.mk_imply (range (i 0) k (len a))
        (Formula.eq (nth (cat a b) k) (nth a k)) );
    ( "right read of a concatenation",
      Formula.mk_imply
        (range (len a) k (T_int.mk_add (len a) (len b)))
        (Formula.eq (nth (cat a b) k) (nth b (T_int.mk_sub k (len a)))) );
    ("the element of a unit", Formula.eq (nth (unit_ x) (i 0)) x);
    ( "the length of a unit and of empty",
      Formula.and_of
        [ Formula.eq (len (unit_ x)) (i 1); Formula.eq (len empty) (i 0) ] );
    ( "associativity, by the rewrite",
      Formula.eq (cat (cat a b) c) (cat a (cat b c)) );
    ("empty operands, by the rewrite", Formula.eq (cat empty (cat a empty)) a);
    ( "read of an in-range extract",
      Formula.mk_imply
        (Formula.and_of
           [
             Formula.leq (i 0) o;
             Formula.leq (i 0) n;
             Formula.leq (T_int.mk_add o n) (len s);
             range (i 0) k n;
           ])
        (Formula.eq (nth (extract s o n) k) (nth s (T_int.mk_add o k))) );
    ( "read of a store elsewhere",
      Formula.mk_imply
        (Formula.and_of [ range (i 0) k (len s); Formula.neq k o ])
        (Formula.eq (nth (store s o x) k) (nth s k)) );
    ( "the pointwise shape native sequences do not decide",
      Formula.mk_imply
        (Formula.and_of
           [
             Formula.eq (len s1) (len s);
             fa kb
               (Formula.mk_imply (range (i 0) k (len s))
                  (Formula.leq (nth s1 k) (nth s k)));
             Formula.leq x y;
           ])
        (fa kb
           (Formula.mk_imply
              (range (i 0) k (T_int.mk_add (len s) (i 1)))
              (Formula.leq
                 (nth (cat s1 (unit_ x)) k)
                 (nth (cat s (unit_ y)) k)))) );
  ]

let non_laws =
  [
    ( "a read below the range (no lower guard)",
      Formula.eq (nth (cat a b) (i (-1))) (nth a (i (-1))) );
    ( "a read above the range (no upper guard)",
      Formula.mk_imply
        (Formula.leq (len a) k)
        (Formula.eq (nth (cat a b) k) (nth b (T_int.mk_sub k (len a)))) );
    ("a wrong length", Formula.eq (len (cat a (unit_ x))) (len a));
    ( "a wrong element",
      Formula.eq (nth (cat a (unit_ x)) (len a)) (nth a (i 0)) );
    ("commutativity", Formula.eq (cat a b) (cat b a));
    ( "a pointwise claim one step too far",
      Formula.mk_imply
        (fa kb
           (Formula.mk_imply (range (i 0) k (len s))
              (Formula.leq (nth s1 k) (nth s k))))
        (fa kb
           (Formula.mk_imply
              (range (i 0) k (T_int.mk_add (len s) (i 1)))
              (Formula.leq
                 (nth (cat s1 (unit_ x)) k)
                 (nth (cat s (unit_ y)) k)))) );
  ]

(* the same question in process and forked: the same proof, asked in a copy *)
let agreement () =
  List.iter (laws @ non_laws) ~f:(fun (what, phi) ->
      unforked ();
      let here = prove phi in
      fork_on ();
      let copies = Atomic.get Z3i.seq_axiom_forked in
      let contexts = Atomic.get Z3i.new_contexts in
      let there = prove phi in
      let asked_in_copy = Atomic.get Z3i.seq_axiom_forked = copies + 1 in
      let declined = match here with Z3i.SeqAxDeclined _ -> true | _ -> false in
      check
        (sprintf "%s: in process %s, forked %s" what (str_of_outcome here)
           (str_of_outcome there))
        (Bool.equal (is_proved here) (is_proved there));
      check (sprintf "%s: asked in a copy" what) (declined || asked_in_copy);
      check
        (sprintf "%s: this process made %d context(s) for a forked question"
           what
           (Atomic.get Z3i.new_contexts - contexts))
        (Atomic.get Z3i.new_contexts = contexts));
  List.iter laws ~f:(fun (what, phi) ->
      fork_on ();
      check (sprintf "law %s: proved forked" what) (is_proved (prove phi)));
  List.iter non_laws ~f:(fun (what, phi) ->
      fork_on ();
      check (sprintf "non-law %s: never proved forked" what)
        (not (is_proved (prove phi))));
  check "no child left after the questions" (no_child_left ())

let law = snd (List.hd_exn laws)

(* a killed copy, a dead copy and an unforkable process *)
let failures () =
  (* a copy killed before it answers: no proof *)
  Z3i.set_seq_axiom_fork_runner
    (Some
       (fun ~ms:_ ask ->
         FQ.run_forked ~ms:200 (fun () ->
             Core_unix.sleep 5;
             ask ())));
  let lost = Atomic.get Z3i.seq_axiom_fork_lost in
  let t0 = Time_float.now () in
  let r = prove law in
  let secs = Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) t0) in
  check (sprintf "killed copy: %s" (str_of_outcome r)) (not (is_proved r));
  check "killed copy: counted as lost"
    (Atomic.get Z3i.seq_axiom_fork_lost = lost + 1);
  check (sprintf "killed copy: returned in %.2f s" secs) Float.(secs < 2.);
  check "killed copy: no child left" (no_child_left ());
  (* a copy that dies (raises) before it answers: no proof *)
  Z3i.set_seq_axiom_fork_runner
    (Some (fun ~ms ask -> FQ.run_forked ~ms (fun () -> if true then failwith "dies" else ask ())));
  check "dead copy: no proof" (not (is_proved (prove law)));
  check "dead copy: no child left" (no_child_left ());
  (* no copy can be made: the question is asked in process *)
  Z3i.set_seq_axiom_fork_runner (Some (fun ~ms:_ _ -> `Not_forked));
  let unavailable = Atomic.get Z3i.seq_axiom_fork_unavailable in
  check "no copy possible: proved in process" (is_proved (prove law));
  check "no copy possible: counted"
    (Atomic.get Z3i.seq_axiom_fork_unavailable = unavailable + 1);
  (* the real runner, refused by a running second domain *)
  fork_on ();
  let stop = Atomic.make false in
  let d = Domain.spawn (fun () -> while not (Atomic.get stop) do Domain.cpu_relax () done) in
  let unavailable = Atomic.get Z3i.seq_axiom_fork_unavailable in
  let r = prove law in
  Atomic.set stop true;
  Domain.join d;
  check
    (sprintf "a second domain running: %s, asked in process"
       (str_of_outcome r))
    (is_proved r && Atomic.get Z3i.seq_axiom_fork_unavailable = unavailable + 1)

(* the fallback's answer contract, with the copy asking *)
let contract () =
  fork_on ();
  Z3i.set_seq_axiom_fallback 10000;
  let ask answer phi =
    Z3i.with_seq_axiom_fallback ~caller_timeout:(Some budget) ~id:None fenv phi
      answer
  in
  check "undecided law becomes valid"
    (match ask `Timeout law with `Valid -> true | _ -> false);
  let wrong = snd (List.hd_exn non_laws) in
  check "undecided non-law stays undecided"
    (match ask `Timeout wrong with `Timeout -> true | _ -> false);
  check "a decided answer is kept"
    (match ask (`Invalid []) law with `Invalid _ -> true | _ -> false);
  check "no child left after the contract" (no_child_left ())

(* The per-domain runner ([Z3interface.with_seq_axiom_fork_runner], what the
   ladder's [zero_unknown.axioms.fork_fallbacks] sets) and the bound it
   gives.  A check that does not return -- Z3 reading neither its timeout nor
   its resource count, here a copy that sleeps far past both -- is ended by
   the kill: the fallback returns within [seq_axiom_fork_kill_ms] of its
   effective budget (the process-wide one, or the base that replaces it) plus
   the fork and reap, with no proof and no child left.  In process nothing
   would end it. *)
let scoped () =
  unforked ();
  Z3i.set_seq_axiom_fallback 500;
  let seen = ref None in
  let stuck_runner ~ms ask =
    seen := Some ms;
    FQ.run_forked ~ms (fun () ->
        Core_unix.sleep 60;
        ask ())
  in
  let fallback () =
    Z3i.with_seq_axiom_fallback ~caller_timeout:(Some budget) ~id:None fenv law
      `Timeout
  in
  let timed f =
    let t0 = Time_float.now () in
    let r = f () in
    (r, Time_float.Span.to_sec (Time_float.diff (Time_float.now ()) t0))
  in
  let bounded what ~kill =
    seen := None;
    let r, secs =
      timed (fun () ->
          Z3i.with_seq_axiom_fork_runner (Some stuck_runner) fallback)
    in
    check (sprintf "%s: killed at %d ms (runner given %s)" what kill
             (Option.value_map !seen ~default:"nothing" ~f:Int.to_string))
      (Option.equal Int.equal !seen (Some kill));
    check (sprintf "%s: returned in %.2f s, under %d ms + 1 s" what secs kill)
      Float.(secs < (Float.of_int kill /. 1000.) +. 1.);
    check (sprintf "%s: no proof" what)
      (match r with `Valid -> false | _ -> true);
    check (sprintf "%s: no child left" what) (no_child_left ())
  in
  bounded "process-wide 500 ms" ~kill:(Z3i.seq_axiom_fork_kill_ms 500);
  Z3i.with_seq_axiom_rlimit (Some 1_000_000) (fun () ->
      Z3i.with_seq_axiom_fallback_base (Some 400) (fun () ->
          bounded "base 400 ms with a count"
            ~kill:(Z3i.seq_axiom_fork_kill_ms 400)));
  (* the scope ends on return and on raise: the law is then asked here *)
  let forked = Atomic.get Z3i.seq_axiom_forked in
  check "after the scope: proved in process"
    (match fallback () with `Valid -> true | _ -> false);
  (try
     Z3i.with_seq_axiom_fork_runner (Some stuck_runner) (fun () ->
         failwith "raised inside")
   with Failure _ -> ());
  check "after a raise: proved in process"
    (match fallback () with `Valid -> true | _ -> false);
  check "after the scope: no copy made"
    (Atomic.get Z3i.seq_axiom_forked = forked);
  (* the real runner in scope, process-wide off: proved by a copy *)
  check "scoped real runner: proved"
    (match
       Z3i.with_seq_axiom_fork_runner
         (Some (fun ~ms ask -> FQ.run_forked ~ms ask))
         fallback
     with
    | `Valid -> true
    | _ -> false);
  check "scoped real runner: asked by a copy"
    (Atomic.get Z3i.seq_axiom_forked = forked + 1);
  check "scoped: no child left" (no_child_left ())

let policy () =
  let marker ~ms:_ _ = `Not_forked in
  Z3i.set_seq_axiom_fork_runner (Some marker);
  Z3i.with_seq_axiom_fork_runner None (fun () ->
      check "policy: explicit off overrides the global runner"
        (Option.is_none (Z3i.current_seq_axiom_fork_runner ()));
      Z3i.with_seq_axiom_fork_runner (Some marker) (fun () ->
          check "policy: nested on overrides off"
            (Option.is_some (Z3i.current_seq_axiom_fork_runner ())));
      check "policy: outer off restored after nesting"
        (Option.is_none (Z3i.current_seq_axiom_fork_runner ())));
  check "policy: global fallback restored"
    (Option.is_some (Z3i.current_seq_axiom_fork_runner ()));
  (try
     Z3i.with_seq_axiom_fork_runner None (fun () -> raise Exit)
   with Exit -> ());
  check "policy: global fallback restored after exception"
    (Option.is_some (Z3i.current_seq_axiom_fork_runner ()));
  Z3i.with_seq_axiom_fork_runner (Some marker) (fun () ->
      check "policy: runner inherited by child domain"
        (Domain.join
           (Domain.spawn (fun () ->
                Option.is_some (Z3i.current_seq_axiom_fork_runner ())))));
  Z3i.set_seq_axiom_fork_runner None

let () =
  agreement ();
  (* before [failures], whose last case spawns a second domain: OCaml
     refuses a fork once one has run, so the copies here would not be made *)
  scoped ();
  failures ();
  contract ();
  (* Last: spawning a domain makes every later fork illegal on OCaml 5. *)
  policy ();
  printf "%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
