(* Building the output program as a new Frama-C project.

   Contract: the functions here read the current project's AST and return a new
   project holding the output's AST; the current project is never modified, so
   the input stays available beside the output for the record and the checks.
   Each also returns the pairing of the copy's statements with the input's
   ([statement_pairs]), from which the record's source map is built.

   The identity transformation is the normalised program
   with the one front-end artefact the output must not contain removed: a
   variable-length array is allocated by a call to Frama-C's [__fc_vla_alloc]
   and released by [__fc_vla_free] at the end of its block. The identity output
   calls [alloca] instead and drops the release. For an execution with no
   undefined behaviour this preserves meaning: [alloca]'s block outlives the
   array's scope (it is released when the function returns), and a program that
   used the array after its scope ended already had undefined behaviour. *)

open Cil_types

let vla_alloc = "__fc_vla_alloc"
let vla_free = "__fc_vla_free"

(* In the current project: variable-length arrays allocated by [alloca], their
   release dropped. *)
let vla_to_alloca () =
      let file = Ast.get () in
      let drop_free =
        object
          inherit Visitor.frama_c_inplace

          method! vinst = function
            | Call (_, Var f, _, loc) when f.vname = vla_free ->
                Cil.ChangeTo [ Skip loc ]
            | _ -> Cil.SkipChildren
        end
      in
      Visitor.visitFramacFileSameGlobals drop_free file;
      file.globals <-
        List.filter
          (function
            | GFunDecl (_, vi, _) when vi.vname = vla_free -> false | _ -> true)
          file.globals;
      List.iter
        (function
          | GFunDecl (_, vi, _) when vi.vname = vla_alloc ->
              (* glibc's prototype, so that the declaration printed beside the
                 calls agrees with the compilers' built-in [alloca]. *)
              vi.vname <- "alloca";
              vi.vattr <- Ast_attributes.drop "FC_BUILTIN" vi.vattr
          | _ -> ())
        file.globals


(* The statements of the copy, each paired with the statement of the input it
   was copied from: (input sid, output sid). Taken right after the copy, before
   the transformation splits or adds statements; a statement it adds lies
   inside one of these, so the pairing names the input statement every output
   statement comes from. *)
let statement_pairs copier =
  let acc = ref [] in
  let v =
    object
      inherit Visitor.frama_c_inplace

      method! vstmt_aux s =
        (try
           let o = Visitor_behavior.Get_orig.stmt copier#behavior s in
           acc := (o.sid, s.sid) :: !acc
         with Not_found -> ());
        Cil.DoChildren
    end
  in
  Visitor.visitFramacFileSameGlobals v (Ast.get ());
  List.rev !acc

(* A copy of the current project named [name], with the pairing of its
   statements with the input's ([statement_pairs]), taken before anything
   rewrites the copy. *)
let copy name =
  let copier = ref None in
  let prj =
    File.create_project_from_visitor name (fun prj ->
        let v = new Visitor.frama_c_copy prj in
        copier := Some (v :> Visitor.frama_c_visitor);
        v)
  in
  let pairs =
    Project.on prj (fun () -> match !copier with Some c -> statement_pairs c | None -> []) ()
  in
  (prj, pairs)

(* The normalised program; with the statement pairs. *)
let identity () =
  let prj, pairs = copy "ptr2arr_output" in
  Project.on prj vla_to_alloca ();
  (prj, pairs)

(* -- The cycling allocation counter, where it never cycles ------------- *)

(* The cycling bump of [cb] in the current project: the block holding the
   premise call on the cell count immediately followed by the counter's
   assignment through a modulus, as [Transform.make_region]'s [cyclic_place]
   writes them; with its function. *)
let find_cyclic_bump (cb : Transform.cyclic_bump) =
  match Globals.Functions.find_by_name cb.cb_fn with
  | exception Not_found -> None
  | kf when not (Kernel_function.is_definition kf) -> None
  | kf ->
      let fd = Kernel_function.get_definition kf in
      let rec has_mod e =
        match e.enode with
        | BinOp (Mod, _, _, _) -> true
        | BinOp (_, a, b, _) -> has_mod a || has_mod b
        | CastE (_, a) | UnOp (_, a, _) -> has_mod a
        | _ -> false
      in
      let is_premise = function
        | Instr (Call (None, Var f, [ _ ], _)) ->
            String.starts_with ~prefix:"__ptr2arr_assume" f.vname
        | _ -> false
      in
      let found = ref None in
      let v =
        object
          inherit Visitor.frama_c_inplace

          method! vblock b =
            let rec scan = function
              | a :: ({ skind = Instr (Set ((Var fv, NoOffset), rhs, _)); _ } as st) :: _
                when !found = None && is_premise a.skind && fv.vname = cb.cb_free && has_mod rhs ->
                  found := Some (a, st, fv)
              | _ :: rest -> scan rest
              | [] -> ()
            in
            scan b.bstmts;
            Cil.DoChildren
        end
      in
      ignore (Visitor.visitFramacFunction v fd);
      let count = List.find_opt (fun v -> v.vname = cb.cb_count) (fd.sformals @ fd.slocals) in
      match (!found, count) with
      | Some (a, st, free), Some c -> Some (a, st, free, c)
      | _ -> None

(* The loop unrolling of the analysis below: Eva unrolls completely each loop
   whose iteration count it finds below this, which bounds an allocation made
   once per iteration of such a loop; it is the unrolling of Eva's own level
   2.  A loop it does not unroll is widened, and the bound is then lost, never
   wrong. *)
let bound_unroll = 32

(* The cycling counters that never cycle.  For each allocator of
   [ctx.cyclic_bumps], Frama-C's value analysis (Eva) is run on a scratch copy
   of the rewritten program (the current project), and where the interval of
   [free - 1 + c] (computed in 64 bits) before the cycling bump lies below the
   modulus [k], the bump is replaced in the current project by the plain
   [free = free + c] and its premise [c <= k - 1] by a skip.

   Why: the modulus keeps a counter of a program that allocates without bound
   cycling, so that such an execution stays infinite; but a proof about a
   program that allocates a bounded number of cells then needs an invariant
   bounding the counter, which the plain bump does not (a list built in a
   30-iteration loop and walked afterwards: proved terminating in seconds with
   the plain bump, a timeout with the modulus).

   Exactness: Eva's result covers every execution reaching the bump, under the
   conditions [IntScan.compute_eva] checks (else nothing changes).  With
   [free - 1 + c < k] on every such execution, [((free - 1 + c) mod k) + 1 =
   free + c] and [c <= k - 1] holds, so the replaced statements compute the
   same values and end the same executions; [free + c <= k <= 2^30] does not
   overflow.  The current project is not analysed: its own Eva state (the
   integer scan's, of the program before the rewriting) is left as it is.

   Precondition: the current project is the rewritten program; [ctx] is the
   rewriting's.  Returns the number of bumps replaced. *)
let bound_cyclic_bumps ~precision (ctx : Transform.ctx) =
  if ctx.cyclic_bumps = [] then 0
  else begin
    (* the rewriting declares and defines functions (_Exit, the allocators,
       the premise) without entering them in the kernel's function table, and
       copying a project visits every function through that table *)
    (* definitions first: a declaration entered first would leave a
       function the program defines without its body *)
    let globals = (Ast.get ()).globals in
    List.iter
      (function
        | GFun (fd, loc)
          when not
                 (Globals.Functions.mem fd.svar
                 && Kernel_function.is_definition (Globals.Functions.get fd.svar)) ->
            Globals.Functions.replace_by_definition (Cil.empty_funspec ()) fd loc
        | _ -> ())
      globals;
    List.iter
      (function
        | GFunDecl (_, vi, loc) when not (Globals.Functions.mem vi) ->
            Globals.Functions.replace_by_declaration (Cil.empty_funspec ()) vi loc
        | _ -> ())
      globals;
    let outcome cb o = ctx.cyclic_outcomes <- (cb.Transform.cb_fn, o) :: ctx.cyclic_outcomes in
    (* The rewriting leaves each function's control-flow graph as it was
       before (the successors of the statements it kept, a [sallstmts] list
       without the statements it added), and copying a project recomputes the
       graph of what it copies, which stops at a statement whose successors
       are already set.  So every statement's successors and predecessors
       are cleared, by a walk of the body rather than through the stale
       [sallstmts], and the graph is recomputed first.  The graph is not part
       of the printed program and nothing after the rewriting reads it. *)
    let clear =
      object
        inherit Visitor.frama_c_inplace

        method! vstmt s =
          s.succs <- [];
          s.preds <- [];
          Cil.DoChildren
      end
    in
    let recompute_cfg () =
      List.iter
        (function
          | GFun (fd, _) ->
              ignore (Visitor.visitFramacFunction clear fd);
              Cfg.cfgFun fd
          | _ -> ())
        (Ast.get ()).globals
    in
    let bounded =
      match
        recompute_cfg ();
        File.create_project_from_visitor "ptr2arr_bound" (fun prj -> new Visitor.frama_c_copy prj)
      with
      | exception (Sys.Break | Out_of_memory | Stack_overflow as e) -> raise e
      (* no graph or no copy, no analysis: every counter keeps its cycle *)
      | exception e ->
          List.iter (fun cb -> outcome cb ("no-copy: " ^ Printexc.to_string e)) ctx.cyclic_bumps;
          []
      | scratch -> (
      (* a failure inside the copy's preparation or analysis keeps every
         cycle, as a failed copy does *)
      try
      Fun.protect
        ~finally:(fun () -> Project.remove ~project:scratch ())
        (fun () ->
          Project.on scratch
            (fun () ->
              (* the value analysis needs a return statement in every function
                 it enters, and the rewriting defines void functions (the
                 premise, the checks) without one: the copy's such functions
                 get the [return;] the front end's normalisation would have
                 put at their end (the printed program is not this copy) *)
              List.iter
                (function
                  | GFun (fd, loc) when Ast_types.is_void (Cil.getReturnType fd.svar.vtype) ->
                      let has_return = ref false in
                      ignore
                        (Visitor.visitFramacFunction
                           (object
                              inherit Visitor.frama_c_inplace

                              method! vstmt s =
                                (match s.skind with Return _ -> has_return := true | _ -> ());
                                Cil.DoChildren
                           end)
                           fd);
                      if not !has_return then begin
                        fd.sbody.bstmts <- fd.sbody.bstmts @ [ Cil.mkStmt ~valid_sid:true (Return (None, loc)) ];
                        ignore (Visitor.visitFramacFunction clear fd);
                        Cfg.cfgFun fd
                      end
                  | _ -> ())
                (Ast.get ()).globals;
              match IntScan.compute_eva ~auto_loop_unroll:bound_unroll ~precision () with
              | Error why ->
                  List.iter (fun cb -> outcome cb ("no-analysis: " ^ why)) ctx.cyclic_bumps;
                  []
              | Ok () ->
                  List.filter
                    (fun (cb : Transform.cyclic_bump) ->
                      match find_cyclic_bump cb with
                      | None -> outcome cb "no-bump-found"; false
                      | Some (_, st, free, c) -> (
                          let ll = Cil_const.mk_tint ILongLong in
                          let cast v = Cil.mkCast ~newt:ll (Cil.evar v) in
                          let one = Cil.kinteger ~loc:Fileloc.unknown ILongLong 1 in
                          let e =
                            Cil.new_exp ~loc:Fileloc.unknown
                              (BinOp
                                 ( PlusA,
                                   Cil.new_exp ~loc:Fileloc.unknown
                                     (BinOp (MinusA, cast free, one, ll)),
                                   cast c,
                                   ll ))
                          in
                          if not (Eva.Results.is_reachable st) then (outcome cb "unreachable"; false)
                          else
                            match IntScan.ival_at st e with
                            | Some (_, hi) when Z.lt hi (Z.of_int cb.cb_k) ->
                                outcome cb ("bounded: " ^ Z.to_string hi); true
                            | Some (_, hi) -> outcome cb ("unbounded: " ^ Z.to_string hi); false
                            | None -> outcome cb "no-interval"; false))
                    ctx.cyclic_bumps)
            ())
      with
      | (Sys.Break | Out_of_memory | Stack_overflow) as e -> raise e
      | e ->
          List.iter (fun cb -> outcome cb ("no-analysis: " ^ Printexc.to_string e)) ctx.cyclic_bumps;
          [])
    in
    List.fold_left
      (fun n (cb : Transform.cyclic_bump) ->
        match find_cyclic_bump cb with
        | None -> outcome cb "not-replaced: no bump in the output"; n
        | Some (a, st, free, c) ->
            let loc = Cil_datatype.Stmt.loc st in
            a.skind <- Instr (Skip loc);
            st.skind <-
              Instr
                (Set
                   ( (Var free, NoOffset),
                     Cil.new_exp ~loc (BinOp (PlusA, Cil.evar free, Cil.evar c, Cil_const.intType)),
                     loc ));
            n + 1)
      0 bounded
  end

(* The pointer-replacing transformation: a copy of the input, transformed in
   place. Raises what [Transform.run] raises. *)
(* [wrap] is the --wrap-integers mode, if any; [check_overflow] adds the
   checks of signed overflow ([overflow_lines]: on those input lines only,
   an overflow elsewhere ending the execution), [arbitrary_overflow] (--wrap-integers=arbitrary)
   the choices of a value for an overflowing signed operation in their place; [check_data_race] the checks of conflicting
   accesses of threads, on the transformed program (DataRace); [uninit] is the --uninit mode. They rewrite
   the copy before the transformation: the nondeterministic starting values
   first, so that the reductions reduce what their generators draw, then the
   checks, so that the reductions do not see them and the checks see the
   program's own operations only. [integers_auto] (--integers=auto, with
   whether the value analysis is used, at the level [eva_precision]) replaces [wrap]: the scan runs where
   the reductions would, on the program they would rewrite, and either
   chooses the fixed-width reading (no reductions) or places them leaving
   out those it shows cannot change a value. *)
let transform ?(defunc = Defunc.none) ~size ?unbounded ?counter_stops ?scalar_cells ~safety ?markers ?memtrack_check ?check_memtrack ?nonterminating ?narrow ~wrap
    ?(check_overflow = false) ?overflow_lines ?(arbitrary_overflow = false) ?(check_data_race = false)
    ?(uninit = "keep") ?integers_auto ?eva_precision () =
  let prj, pairs = copy "ptr2arr_output" in
  let ctx =
    Project.on prj
      (fun () ->
        (* the variables that start uninitialised, found before the passes
           below add their temporaries *)
        let uninit_targets =
          if uninit <> "check" then []
          else
            List.concat_map
              (function
                | Cil_types.GFun (fd, _) ->
                    List.map (fun t -> (fd.Cil_types.svar.vname, t)) (UninitTargets.targets fd)
                | _ -> [])
              (Ast.get ()).Cil_types.globals
        in
        let ust = if uninit = "nondet" then Some (Uninit.create ?fnid:defunc.fnid_type ()) else None in
        Option.iter Uninit.run ust;
        let ost =
          if check_overflow then Some (Overflow.create ?only:overflow_lines ())
          else if arbitrary_overflow then Some (Overflow.create ~choose:true ())
          else None
        in
        Option.iter Overflow.run ost;
        let wst =
          match integers_auto with
          | None -> Option.map (fun mode -> Wrap.create ~mode ()) wrap
          | Some eva -> (
              let scan = IntScan.run ~eva ?precision:eva_precision () in
              IntScan.last := Some scan;
              match scan.reading with
              | Bv -> None
              | Int -> Some (Wrap.create ~mode:Wrap.Unsigned ~scan ()))
        in
        Option.iter Wrap.run wst;
        let ctx =
          Transform.run ~size ?unbounded ?counter_stops ?scalar_cells ~safety ?markers ?memtrack_check ?check_memtrack ?nonterminating ?narrow
            ?wrap:(Option.map Wrap.fn wst) ?bad_call:defunc.bad_call ~uninit ~uninit_targets ()
        in
        (* where the value analysis is trusted on this program (the integer
           scan's own condition), a cycling counter it bounds below its
           modulus becomes the plain one *)
        (match integers_auto with
         | Some true -> ignore (bound_cyclic_bumps ~precision:(Option.value eva_precision ~default:1) ctx)
         | _ -> ());
        (* the temporaries of the calls through function pointers *)
        if defunc.temps <> [] then
          List.iter
            (function
              | Cil_types.GFun (fd, _) ->
                  List.iter
                    (fun (v : Cil_types.varinfo) ->
                      if List.mem (fd.svar.vname, v.vname) defunc.temps then
                        Hashtbl.replace ctx.Transform.roles v.vid "generated")
                    fd.slocals
              | _ -> ())
            (Ast.get ()).Cil_types.globals;
        Option.iter
          (fun w ->
            Wrap.finish w;
            List.iter
              (fun v -> Hashtbl.replace ctx.Transform.roles v.Cil_types.vid "generated")
              (Wrap.created w))
          wst;
        Option.iter
          (fun o ->
            Overflow.finish o;
            List.iter
              (fun v -> Hashtbl.replace ctx.Transform.roles v.Cil_types.vid "generated")
              (Overflow.created o);
            List.iter
              (fun v -> Hashtbl.replace ctx.Transform.roles v.Cil_types.vid "program")
              (Overflow.renamed o);
            Option.iter
              (fun v ->
                Hashtbl.replace ctx.Transform.roles v.Cil_types.vid "marker";
                ctx.Transform.overflow_marker <- Some v)
              (Overflow.marker o))
          ost;
        Option.iter
          (fun u ->
            List.iter
              (fun v -> Hashtbl.replace ctx.Transform.roles v.Cil_types.vid "generated")
              (Uninit.created u);
            ctx.Transform.uninit_generators <- Uninit.generators u;
            ctx.Transform.uninit_targets <-
              List.map
                (fun (v, func, leaves, placed) ->
                  { Transform.u_name = v.Cil_types.vorig_name; u_var = v.vname; u_func = func;
                    u_loc = v.vdecl;
                    u_leaves = leaves; u_placed = List.map Uninit.placement_name placed;
                    u_checked = None })
                (Uninit.targets u))
          ust;
        (* the race checks last, on the output as it is printed, whose shared
           memory is its globals *)
        if check_data_race then DataRace.run ctx;
        ctx)
      ()
  in
  (prj, pairs, ctx)

(* The input instrumented with the region monitor; with the statement
   pairs. *)
let monitor () =
  let prj, pairs = copy "ptr2arr_monitor" in
  (* The cleanup first: the instrumentation adds declarations of its runtime
     that the kernel's function table does not know, and a visit of the whole
     file after that stops on them. *)
  Project.on prj
    (fun () ->
      vla_to_alloca ();
      Monitor.run ())
    ();
  (prj, pairs)

(* An output of --wrap-integers, run as in the mathematical reading; with the
   statement pairs. *)
let zreading () =
  let prj, pairs = copy "ptr2arr_zreading" in
  Project.on prj Zreading.run ();
  (prj, pairs)
