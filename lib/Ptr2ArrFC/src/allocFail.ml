(* Allocations that may fail: every call of the external [malloc], [calloc]
   or [realloc] whose result is kept, [lv = f(args)], becomes

     __p2a_alloc_ok = __VERIFIER_nondet_int();
     if (__p2a_alloc_ok) lv = f(args); else lv = (T) 0;

   so that a verifier explores both the allocation and its failure.  C
   (7.22.3) lets each of the three return a null pointer when the space
   cannot be allocated, and a failed [realloc] leaves the old block
   allocated and unchanged, which is what the else-branch does by not calling
   it.  SV-COMP's benchmark conventions read allocation this way after
   SV-COMP 2026 ("malloc, calloc and realloc may return a NULL pointer"),
   while [alloca] and variable-length arrays never fail there, so they are
   left alone.

   One shape is left as it is: an allocation into a variable [v] whose next
   statement is a test that [v] is null whose then-branch only ends the
   execution, [abort()], [exit(n)] or [_Exit(n)] (the [safe_malloc] wrapper
   of the benchmarks, [p = malloc(n); if (p == 0) abort();]).  The failing
   executions of such an allocation end there having done nothing the
   success executions did not do before the allocation, so they reach no
   error location, overflow no operation, race no access and run forever in
   no loop; and a block lost before them is lost on every continuation of
   the same prefix (a lost block is never tracked again), which the success
   executions reach.  Leaving them out keeps the verdict of every property
   but valid-memcleanup, and keeps the branch out of the problem the verifier
   solves: rewriting them cost the answers of three concurrent tasks whose
   every allocation went through such a wrapper.  Under valid-memcleanup an
   execution that ends with a block still allocated is a violation by
   itself, so with [~cleanup] every allocation is rewritten.

   Without this pass the transformation reads every allocation as one that
   succeeds, and a test of a fresh allocation against NULL then has a
   then-branch no execution reaches; with it the test is an ordinary branch
   wherever the allocation was rewritten.

   A call whose result is discarded allocates nothing the program can reach
   and is left as it is.  A function the program defines under one of the
   three names is an ordinary function and is left too, as everywhere else
   in the transformation.

   Contract: [run ~cleanup ()] rewrites the current project in place, before the
   points-to analysis reads it, and returns the number of calls rewritten. *)

open Cil_types

let allocators = [ "malloc"; "calloc"; "realloc" ]
let is_allocator f = List.mem f.vname allocators && not (Fragment.is_defined f)

(* the external functions a call of which ends the execution and does
   nothing else a property can observe *)
let ending = [ "abort"; "exit"; "_Exit" ]

let var_of e =
  match (Fragment.strip_casts e).enode with
  | Lval (Var v, NoOffset) -> Some v
  | _ -> None

(* Whether [s] is [if (v == 0) { end } ] (or [if (!v)], the null constant on
   either side, casts ignored) with no else-branch and a then-branch of
   nothing but a call of an ending function, under nested blocks *)
let guarded_by_end v s =
  let null_tested c =
    match (Fragment.strip_casts c).enode with
    | UnOp (LNot, x, _) -> var_of x
    | BinOp (Eq, a, b, _) when Fragment.is_null_constant b -> var_of a
    | BinOp (Eq, a, b, _) when Fragment.is_null_constant a -> var_of b
    | _ -> None
  in
  let rec only_ends stmts =
    stmts <> []
    && List.for_all
         (fun s ->
           match s.skind with
           | Instr (Call (None, Var f, _, _)) ->
               List.mem f.vname ending && not (Fragment.is_defined f)
           | Block b -> only_ends b.bstmts
           | _ -> false)
         stmts
  in
  match s.skind with
  | If (c, th, el, _) -> (
      el.bstmts = [] && only_ends th.bstmts
      && match null_tested c with Some w -> w == v | None -> false)
  | _ -> false

let run ~cleanup () =
  let file = Ast.get () in
  let nondet = ref None in
  let nondet_int () =
    match !nondet with
    | Some vi -> vi
    | None ->
        let name = "__VERIFIER_nondet_int" in
        let vi =
          match LibModels.find_function file name with
          | Some vi -> vi
          | None ->
              let ft = Cil_const.mk_tfun Cil_const.intType (Some []) false in
              let vi = Cil.makeGlobalVar name ft in
              Cil.setFormalsDecl vi ft;
              let spec = Cil.empty_funspec () in
              file.globals <-
                Defunc.insert_before_functions
                  [ GFunDecl (spec, vi, Fileloc.unknown) ]
                  file.globals;
              Globals.Functions.replace_by_declaration spec vi Fileloc.unknown;
              vi
        in
        nondet := Some vi;
        vi
  in
  let count = ref 0 in
  List.iter
    (function
      | GFun (fd, _) ->
          let changed = ref false in
          (* [lv = f(args)] at [loc] as the draw and the branch on it *)
          let split lv f args loc =
            let ok =
              Cil.makeTempVar fd ~name:"__p2a_alloc_ok" Cil_const.intType
            in
            let call =
              Cil.mkStmtOneInstr ~valid_sid:true
                (Call (Some lv, Var f, args, loc))
            in
            let null =
              Cil.mkStmtOneInstr ~valid_sid:true
                (Set
                   ( lv,
                     Cil.mkCast ~newt:(Cil.typeOfLval lv) (Cil.zero ~loc),
                     loc ))
            in
            incr count;
            changed := true;
            Block
              (Cil.mkBlock
                 [
                   Cil.mkStmtOneInstr ~valid_sid:true
                     (Call (Some (Cil.var ok), Var (nondet_int ()), [], loc));
                   Cil.mkStmt ~valid_sid:true
                     (If
                        ( Cil.evar ~loc ok,
                          Cil.mkBlock [ call ],
                          Cil.mkBlock [ null ],
                          loc ));
                 ])
          in
          (* each statement with the one after it in its block; a rewritten
             statement's children are the call it was, not visited again *)
          let rec block b =
            let rec go = function
              | [] -> ()
              | s :: rest ->
                  let next = match rest with n :: _ -> Some n | [] -> None in
                  let guarded v =
                    (not cleanup)
                    &&
                    match next with
                    | Some n -> guarded_by_end v n
                    | None -> false
                  in
                  (match s.skind with
                  | Instr (Call (Some lv, Var f, args, loc)) when is_allocator f
                    -> (
                      match lv with
                      | Var v, NoOffset when guarded v -> ()
                      | _ -> s.skind <- split lv f args loc)
                  | Instr (Local_init (vi, ConsInit (f, args, Plain_func), loc))
                    when is_allocator f && not (guarded vi) ->
                      (* the declaration's initialisation becomes two
                          assignments, so the variable is no longer defined
                          by a local initialisation *)
                      vi.vdefined <- false;
                      s.skind <- split (Cil.var vi) f args loc
                  | Instr _ -> ()
                  | If (_, b1, b2, _) ->
                      block b1;
                      block b2
                  | Loop (_, b', _, _, _) | Switch (_, b', _, _) | Block b' ->
                      block b'
                  | _ -> ());
                  go rest
            in
            go b.bstmts
          in
          block fd.sbody;
          if !changed then begin
            Cfg.clearCFGinfo ~clear_id:false fd;
            Cfg.cfgFun fd
          end
      | _ -> ())
    file.globals;
  if !count > 0 then Fragment.mark_ast_changed ();
  !count
