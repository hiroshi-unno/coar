(* Can the OCaml garbage collector change the model Z3 returns to an identical
   query?  It can, and this test says by which channel.

   THE CHANNEL.  The OCaml bindings of Z3 wrap every AST, solver and model in a
   custom block whose finalizer calls [Z3_dec_ref] (for an AST) or the object's
   [dec_ref]; [Z3.mk_context] makes a reference-counted context with concurrent
   dec_ref enabled, so a finalizer only queues the decrement and the queue is
   applied at the next [Z3_inc_ref] or object creation in that context.  A
   node whose count reaches zero is deleted from the hash-consing table and
   its numeric id goes to a LIFO free list, from which the next new node takes
   its id (Z3 is built with [RECYCLE_FREE_AST_INDICES]).  So the id a newly
   built term gets depends on which earlier terms the collector has already
   finalized: a term still alive is found again by hash-consing with its old id;
   a term that was freed is rebuilt with a recycled or fresh one.  Z3 orders by
   id in many places -- [ast_lt_proc], the arithmetic rewriter's monomial order,
   the orientation of an equality, the model finder's instantiation sets -- so
   the search, and with it the model, depends on the ids.  When a finalizer runs
   is decided by the collector's schedule, which [OCAMLRUNPARAM] changes (the
   minor heap size [s], the space overhead [o]) without changing the program.

   WHAT IS ASKED.  Each case builds one context, asks a warm-up query, builds
   some unrelated terms and drops them, optionally runs [Gc.full_major], and
   then asks the query of interest; the model is compared between the two
   variants (collector run or not).  The query text is identical on both sides.
     raw          Z3 alone, four query shapes, asked on a pooled solver inside
                  push/pop (the solver interface's pattern) and on a new solver
                  of the same context.  Required: some case differs.
     raw-retain   the same, with every Z3 object the test ever makes kept
                  reachable, so that no finalizer can run.  Required: no case
                  differs -- this is the control that attributes the difference
                  to the finalizers rather than to anything else [Gc.full_major]
                  might do.
     interface    [Z3interface.check_sat] on the pooled instance, the pool
                  cleared between variants.  Recorded.
   These three run with the bindings' own finalizers, the default: nothing
   installs the held ones until a caller asks ([Z3Lifetime.uninstall] is
   called first all the same, so that the three do not depend on that).
     raw-held     raw again, nothing retained, with [Z3Lifetime]'s held
                  finalizers installed ([install]; with
                  [COAR_Z3_RELEASE_BY_COLLECTOR] in the environment the test
                  leaves them out: the deliberate defect this case must
                  catch).
                  Required: no case differs -- a finalized handle no longer
                  frees its object, so the identifiers, and the model, no
                  longer depend on the collector.
     raw-flushed  raw-held with [Z3Lifetime.flush ()] after the junk in both
                  variants: the dropped terms are released at that point, in
                  identifier order, whether the collector had already
                  finalized them (the [Gc.full_major] variant) or not.
                  Required: no case differs.
     interface-held  interface again, held.  Required: same.

   Outcomes and exit codes:
     0  raw differs somewhere, raw-retain nowhere, raw-held nowhere and
        interface-held the same;
     3  "Z3 or the bindings changed: the collector no longer moves a model here"
        -- raw differs nowhere; not a failure, the shapes may need renewing;
     1  raw-retain differs: something other than finalizers moves the model,
        and the explanation above is incomplete; or raw-held differs or
        interface-held differs: the held finalizers are not in force (not
        installed, or the bindings' layout or finalizers changed), or
        raw-flushed differs (a flush's release depends on the collector), or
        term decrements are not deferred (a kind's finalizer not replaced). *)

open Core
open Ast
open Ast.LogicOld

let n = 12

(* Every Z3 object made while [retain] is set is kept here for the life of the
   process. *)
let retain = ref false
let kept : Obj.t list ref = ref []
let hold v = if !retain then kept := Obj.repr v :: !kept

let x ctx i =
  let t = Z3.Arithmetic.Integer.mk_const_s ctx (sprintf "x%d" i) in
  hold t;
  t

let num ctx i =
  let t = Z3.Arithmetic.Integer.mk_numeral_i ctx i in
  hold t;
  t

let shapes =
  let open Z3 in
  [
    ( "pairs",
      fun ctx ->
        List.init (n / 2) ~f:(fun i ->
            Boolean.mk_and ctx
              [
                Boolean.mk_eq ctx
                  (Arithmetic.mk_add ctx [ x ctx (2 * i); x ctx ((2 * i) + 1) ])
                  (num ctx 5);
                Arithmetic.mk_ge ctx (x ctx (2 * i)) (num ctx 0);
                Arithmetic.mk_ge ctx (x ctx ((2 * i) + 1)) (num ctx 0);
              ]) );
    ( "sum",
      fun ctx ->
        Boolean.mk_eq ctx
          (Arithmetic.mk_add ctx (List.init n ~f:(x ctx)))
          (num ctx n)
        :: List.init n ~f:(fun i -> Arithmetic.mk_ge ctx (x ctx i) (num ctx 0))
    );
    ( "diseq",
      fun ctx ->
        List.init n ~f:(fun i ->
            Boolean.mk_and ctx
              [
                Arithmetic.mk_ge ctx (x ctx i) (num ctx 0);
                Arithmetic.mk_le ctx (x ctx i) (num ctx 3);
              ])
        @ List.init (n - 1) ~f:(fun i ->
            Boolean.mk_not ctx (Boolean.mk_eq ctx (x ctx i) (x ctx (i + 1))))
    );
    ( "or",
      fun ctx ->
        List.init (n / 2) ~f:(fun i ->
            Boolean.mk_or ctx
              [
                Arithmetic.mk_gt ctx (x ctx (2 * i)) (num ctx 7);
                Arithmetic.mk_lt ctx (x ctx ((2 * i) + 1)) (num ctx (-3));
              ]) );
  ]

(* unrelated terms, dropped at once unless [retain] *)
let junk ctx k =
  for i = 0 to k do
    hold
      (Z3.Arithmetic.mk_add ctx
         [ Z3.Arithmetic.Integer.mk_const_s ctx (sprintf "j%d" i); num ctx i ])
  done

let ask ctx pooled_solver ~pooled mk =
  let cs = mk ctx in
  List.iter cs ~f:hold;
  let s =
    if pooled then (
      Z3.Solver.push pooled_solver;
      pooled_solver)
    else Z3.Solver.mk_solver ctx None
  in
  hold s;
  Z3.Solver.add s cs;
  let r =
    match Z3.Solver.check s [] with
    | Z3.Solver.SATISFIABLE ->
        let m = Option.value_exn (Z3.Solver.get_model s) in
        hold m;
        String.concat ~sep:" "
        @@ List.init n ~f:(fun i ->
            let v = Option.value_exn (Z3.Model.eval m (x ctx i) true) in
            hold v;
            Z3.Expr.to_string v)
    | _ -> "?"
  in
  if pooled then Z3.Solver.pop pooled_solver 1;
  r

(* [flush]: [Z3Lifetime.flush ()] after the junk (and the collection), in both
   variants *)
let flush = ref false

let raw_case mk ~pooled ~gc ~k =
  let ctx = Z3.mk_context [ ("model", "true") ] in
  hold ctx;
  let s = Z3.Solver.mk_solver ctx None in
  hold s;
  ignore (ask ctx s ~pooled mk);
  junk ctx k;
  if gc then Gc.full_major ();
  if !flush then ignore (Z3Released.Z3Lifetime.flush () : int);
  ask ctx s ~pooled mk

(* number of (shape, solver mode, junk size) cases whose model differs *)
let raw_differences () =
  List.sum
    (module Int)
    shapes
    ~f:(fun (name, mk) ->
      List.sum
        (module Int)
        [ true; false ]
        ~f:(fun pooled ->
          List.count [ 0; 50; 500 ] ~f:(fun k ->
              let a = raw_case mk ~pooled ~gc:false ~k
              and b = raw_case mk ~pooled ~gc:true ~k in
              let differ = String.(a <> b) in
              if differ then
                printf "  %-6s %-6s junk=%3d\n    no gc: %s\n    gc:    %s\n"
                  name
                  (if pooled then "pooled" else "new")
                  k a b;
              differ)))

(* the "pairs" shape through the solver interface *)
let interface_case ~gc =
  Z3Smt.Z3interface.clear_instance_pool ();
  let v i = Term.mk_var (Ident.Tvar (sprintf "x%d" i)) T_int.SInt in
  let zero = T_int.mk_int Z.zero and five = T_int.mk_int (Z.of_int 5) in
  let phi order =
    Formula.and_of
    @@ order
    @@ List.init (n / 2) ~f:(fun i ->
        Formula.and_of
          [
            Formula.eq (T_int.mk_add (v (2 * i)) (v ((2 * i) + 1))) five;
            Formula.geq (v (2 * i)) zero;
            Formula.geq (v ((2 * i) + 1)) zero;
          ])
  in
  let model order =
    match Z3Smt.Z3interface.check_sat ~id:None (get_fenv ()) [ phi order ] with
    | `Sat m ->
        String.concat ~sep:" "
        @@ List.sort ~compare:String.compare
        @@ List.map m ~f:(fun ((x, _), t) ->
            Ident.name_of_tvar x ^ "="
            ^ Option.value_map t ~default:"_" ~f:Term.str_of)
    | _ -> "?"
  in
  ignore (model List.rev);
  if gc then Gc.full_major ();
  model Fn.id

let () =
  (* unbuffered, so that a crash in a later case still shows the earlier ones *)
  Stdlib.Out_channel.set_buffered Stdlib.stdout false;
  printf "Z3 version: %s\n" Z3.Version.to_string;
  printf "held kinds at start-up: %d\n"
    (List.length (Z3Released.Z3Lifetime.kinds ()));
  Z3Released.Z3Lifetime.uninstall ();
  printf "raw: models that differ with and without Gc.full_major\n";
  let raw = raw_differences () in
  printf "raw         %2d of 24 cases differ\n" raw;
  retain := true;
  let raw_retain = raw_differences () in
  printf "raw-retain  %2d of 24 cases differ\n" raw_retain;
  retain := false;
  let a = interface_case ~gc:false and b = interface_case ~gc:true in
  printf "interface   %s\n    no gc: %s\n    gc:    %s\n"
    (if String.(a = b) then "same" else "differs")
    a b;
  if Option.is_none (Sys.getenv "COAR_Z3_RELEASE_BY_COLLECTOR") then
    Z3Released.Z3Lifetime.install ~defer:true ();
  printf "held kinds: %s; term decrements deferred: %b\n"
    (String.concat ~sep:", " (Z3Released.Z3Lifetime.kinds ()))
    (Z3Released.Z3Lifetime.deferral_enabled ());
  printf "install: %s\n"
    (String.concat ~sep:", "
       (List.map (Z3Released.Z3Lifetime.install_report ()) ~f:(fun (k, st) ->
            k ^ " " ^ st)));
  let raw_held = raw_differences () in
  printf "raw-held    %2d of 24 cases differ\n" raw_held;
  flush := true;
  let raw_flushed = raw_differences () in
  flush := false;
  printf "raw-flushed %2d of 24 cases differ\n" raw_flushed;
  let a = interface_case ~gc:false and b = interface_case ~gc:true in
  let interface_held_same = String.(a = b) in
  printf "interface-held %s\n    no gc: %s\n    gc:    %s\n"
    (if interface_held_same then "same" else "differs")
    a b;
  if raw_retain > 0 then (
    printf
      "FAIL: the model moves although no finalizer can run; something other \
       than the finalizers is involved\n";
    exit 1)
  else if
    raw_held > 0 || raw_flushed > 0 || (not interface_held_same)
    || not (Z3Released.Z3Lifetime.deferral_enabled ())
  then (
    printf
      "FAIL: with the held finalizers installed the collector still moves a \
       model\n";
    exit 1)
  else if raw = 0 then (
    printf
      "Z3 or the bindings changed: the collector no longer moves a model here\n";
    exit 3)
  else
    printf
      "OK: finalizers move the model; retaining every object stops it, and so \
       do the held finalizers\n"
