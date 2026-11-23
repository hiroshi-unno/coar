(* The candidate atoms the Houdini-style pre-pass generates itself, beside the
 * declared ones: the qualifiers the qualifier generator extracts for an
 * unknown ([houdini_extracted_qualifiers]) and the atoms of the input's Bool
 * definitions instantiated at its parameters ([houdini.candidates.defined_body_atoms]),
 * capped per unknown ([houdini.quotas.candidates]).  What is held:
 *
 *   merge:    an atom mentioning a datatype defined differently from the
 *             problem's datatype of the same name is refused;
 *   merge:    the declared atoms are kept, in their order, even past the cap;
 *             the generated ones fill up to the cap, the smallest first, with
 *             no repetition and none repeating a declared atom; an atom over
 *             a free variable other than the parameters, applying an unknown
 *             or a Boolean literal is never offered, a quantified one over the
 *             parameters is; and the result
 *             does not depend on the order the generated atoms come in;
 *   off:      with both switches off the candidates are the declared ones
 *             exactly, and a problem with none gives the pre-pass nothing;
 *   extracted: the generated atoms of an unknown are the generator's own
 *             qualifiers for it, in both polarities, over its parameters; the
 *             same with the synthesizer's generator instantiated before or not
 *             at all; and on a loop whose invariant is among them the pre-pass
 *             returns a solution with nothing declared;
 *   defined:  the atoms of a Bool definition are offered at the unknown's
 *             parameters, and the pre-pass answers the same loop from them;
 *   cap:      no unknown carries more than the cap unless its declared atoms
 *             alone exceed it, in which case it carries exactly those.
 *
 * The pre-pass's own questions go to the solver in process; nothing else is
 * run.  Build and run from the repository root (configurations are read by
 * relative path) with
 *   dune build test/houdini_auto_cands.exe && ./_build/default/test/houdini_auto_cands.exe *)

open Core
open Ast
open Ast.LogicOld
open Common.Ext
module HC = Houdini.Candidates

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n" name)
  else (
    incr bad;
    printf "FAIL %s\n" name)

let parse_exn text =
  let file = Filename_unix.temp_file "houdini_auto_cands" ".smt2" in
  Out_channel.write_all file ~data:text;
  let res = PCSP.Parser.from_smt2_file ~print:(fun _ -> ()) ~inline:true file in
  Sys_unix.remove file;
  PCSP.Problem.to_cnf res

let strs phis = List.map phis ~f:Formula.str_of

(* ---- merge ---- *)

let a = Ident.Tvar "a" and b = Ident.Tvar "b" and z = Ident.Tvar "z"
let va = Term.mk_var a T_int.SInt
let vb = Term.mk_var b T_int.SInt
let vz = Term.mk_var z T_int.SInt
let int n = T_int.mk_int (Z.of_int n)
let params = [ (a, T_int.SInt); (b, T_int.SInt) ]
let d1 = Formula.geq va (int 0)
let d2 = Formula.eq va vb
let g_small = Formula.leq va (int 3)
let g_mid = Formula.leq (T_int.mk_add va vb) (int 3)
let g_big = Formula.leq (T_int.mk_add (T_int.mk_add va vb) va) (int 3)
let g_foreign = Formula.leq va vz
let g_quant =
  Formula.forall [ (z, T_int.SInt) ] (Formula.leq va vz)
let g_quant_open =
  Formula.forall [ (a, T_int.SInt) ] (Formula.leq va vz)

let () =
  let merge cap generated =
    HC.merge ~dtenv:Map.Poly.empty ~cap ~params ~declared:[ d1; d2 ] ~generated ()
  in
  let gen = [ g_big; g_foreign; g_mid; g_small; g_quant_open; d2; Formula.mk_true (); g_small ] in
  let r = merge 10 gen in
  check "merge: declared first, in order"
    (List.equal String.equal (List.take (strs r) 2) (strs [ d1; d2 ]));
  check "merge: the usable generated ones follow, smallest first, once each"
    (List.equal String.equal (List.drop (strs r) 2) (strs [ g_small; g_mid; g_big ]));
  check "merge: independent of the order of the generated atoms"
    (List.equal String.equal (strs r) (strs (merge 10 (List.rev gen))));
  check "merge: the cap bounds the total"
    (List.equal String.equal (strs (merge 3 gen)) (strs [ d1; d2; g_small ]));
  check "merge: declared atoms kept past the cap"
    (List.equal String.equal (strs (merge 1 gen)) (strs [ d1; d2 ]));
  check "merge: usable refuses a foreign free variable, also under a binder, and a literal"
    ((not (HC.usable params g_foreign))
    && (not (HC.usable params g_quant_open))
    && (not (HC.usable params (Formula.mk_true ())))
    && HC.usable params g_mid);
  check "merge: usable keeps a quantified atom over the parameters"
    (HC.usable params g_quant);
  check "merge: both polarities, the negation simplified"
    (List.equal String.equal
       (strs (HC.both_polarities [ g_small ]))
       (strs [ g_small; Evaluator.simplify_neg g_small ]))

(* ---- merge: datatypes that disagree with the problem's ---- *)

let dt_problem field =
  sprintf
    {|(set-logic HORN)
(declare-datatypes ((T 0)) (((mk (f %s)))))
(declare-fun P (T) Bool)
(assert (forall ((t T)) (=> (= t (mk %s)) (P t))))
(assert (forall ((t T)) (=> (P t) true)))
(check-sat)
|}
    field
    (if String.equal field "Int" then "0" else "true")

let () =
  let formulas p =
    Formula.and_of @@ Set.to_list @@ PCSP.Problem.old_formulas_of p
  in
  (* the parser registers each datatype (and its size function) in the
     process-global environments, so the second definition of [T] is read with
     the first one cleared *)
  let saved = get_dtenv () and saved_f = get_fenv () in
  let pa = formulas (parse_exn (dt_problem "Int")) in
  set_dtenv Map.Poly.empty;
  set_fenv saved_f;
  let pb = formulas (parse_exn (dt_problem "Bool")) in
  set_dtenv saved;
  set_fenv saved_f;
  let dtenv = DTEnv.of_formula pa in
  check "merge: an atom over the problem's own datatype agrees"
    (HC.agrees dtenv pa);
  check "merge: one over a different definition of the same name does not"
    (not (HC.agrees dtenv pb));
  (* an atom of [pb] that applies no unknown, over its own variables *)
  let pb =
    let pos, neg = Formula.atoms_of pb in
    Formula.mk_atom
    @@ Set.find_exn (Set.union pos neg) ~f:(fun a -> Set.is_empty (Atom.pvs_of a))
  in
  let ps = Set.to_list (Formula.term_sort_env_of pb) in
  check "merge: and is not usable, while it is against its own datatypes"
    ((not (HC.usable ~dtenv ps pb))
    && HC.usable ~dtenv:(DTEnv.of_formula pb) ps pb)

(* ---- the validator ---- *)

module type HOUDINI = sig
  val houdini_candidate : FunEnv.t -> ClauseSet.t -> CandSol.t option

  val houdini_candidates :
    ?stop:(unit -> bool) ->
    (Ident.tvar, Logic.Sort.t) Map.Poly.t ->
    PCSP.Params.t ->
    (Ident.tvar, sort_env_list * Formula.t list) Map.Poly.t
end

let gen_cfg =
  match
    Qualifier.Generator.Config.load_ext_file
      (Common.Util.ExtFile.Filename "./config/pcsat/qualifier/tb_cell.json")
  with
  | Ok (Common.Util.ExtFile.Instance c) -> c
  | Ok _ -> failwith "config not loaded"
  | Error e -> failwith (Error.to_string_hum e)

let validator ?(extracted = false) ?(defined = 0) ?(cap = 24) pcsp =
  let cfg =
    match
      Validation.Validator.Config.load_ext_file
        (Common.Util.ExtFile.Filename "./config/pcsat/validator/nce.json")
    with
    | Ok (Common.Util.ExtFile.Instance c) -> c
    | Ok _ -> failwith "config not loaded"
    | Error e -> failwith (Error.to_string_hum e)
  in
  (module Validation.Validator.Make
            (struct
              let config = PCSatCommon.RLConfig.disabled
            end)
            (struct
              let config =
                {
                  cfg with
                  Validation.Validator.Config.houdini =
                    (let h = (cfg).Validation.Validator.Config.houdini in
                     {
                       h with
                       candidates =
                         {
                           h.candidates with
                           defined_body_atoms = defined;
                           frame_equations = 0;
                           contract_memberships = 0;
                           oriented_inequalities = 0;
                           quantified_facts = 0;
                           relation_inclusions = 0;
                         };
                       quotas =
                         {
                           h.quotas with
                           candidates = cap;
                           quantified = 0;
                         };
                       budget_ms = None;
                       schedule = HoudiniConfig.Switch.schedule_of ~before_synthesis:(HoudiniConfig.Switch.before_synthesis h) ~in_parallel:(HoudiniConfig.Switch.in_parallel h) ~declared_atoms:true ~after_ms:(HoudiniConfig.Switch.after_ms h) ~parallel_unbounded:(HoudiniConfig.Switch.parallel_unbounded h) ~parallel_budget_ms:(HoudiniConfig.Switch.parallel_budget_ms h);
                     });
                  houdini_extracted_qualifiers =
                    (if extracted then
                       Some (Common.Util.ExtFile.Instance gen_cfg)
                     else None);
                  (* the other generated classes, the quantified quota and the
                     budget are on by default; this test is about the two
                     classes above alone, so it states the rest as off *)
                }
            end)
            (struct
              let problem = pcsp
            end) : HOUDINI)

let candidates (module V : HOUDINI) pcsp =
  V.houdini_candidates (PCSP.Problem.senv_of pcsp) (PCSP.Problem.params_of pcsp)

let solve (module V : HOUDINI) pcsp =
  V.houdini_candidate (PCSP.Problem.fenv_of pcsp) (PCSP.Problem.clauses_of pcsp)

let one_loop ?(pre = "") decl =
  sprintf
    {|(set-logic HORN)
%s
(declare-fun P (Int) Bool)
%s
(assert (forall ((x Int)) (=> (= x 0) (P x))))
(assert (forall ((x Int)) (=> (and (P x) (< x 10)) (P (+ x 1)))))
(assert (forall ((x Int)) (=> (and (P x) (> x 10)) false)))
(check-sat)
|}
    pre decl

let p_atoms cands =
  match Map.Poly.find cands (Ident.Tvar "P") with
  | Some (xs, atoms) -> Some (xs, atoms)
  | None -> None

let () =
  let decl = "(set-info :candidates (P ((y Int)) ((>= y 0) (= y 0))))" in
  let pcsp = parse_exn (one_loop decl) in
  (match p_atoms (candidates (validator pcsp) pcsp) with
  | Some (_, atoms) ->
      check "off: the declared atoms exactly" (List.length atoms = 2)
  | None -> check "off: the declared atoms exactly" false);
  let plain = parse_exn (one_loop "") in
  check "off: nothing declared gives nothing"
    (Map.Poly.is_empty (candidates (validator plain) plain));
  check "off: and the pre-pass has nothing to try"
    (Option.is_none (solve (validator plain) plain))

(* the generator's qualifiers for P over x1, as the template asks for them *)
let generator_quals pcsp =
  let module G =
    Qualifier.Generator.Make
      (struct
        let config = gen_cfg
      end)
      (struct
        let problem = pcsp
      end)
  in
  let quals =
    List.map ~f:snd @@ Set.to_list
    @@ G.generate (Ident.Pvar "P")
         [ (Ident.Tvar "x1", T_int.SInt) ]
         Set.Poly.empty
         (Map.Poly.empty, ClauseGraph.create ())
         0
  in
  Set.Poly.of_list (strs (HC.both_polarities quals))

let () =
  let pcsp = parse_exn (one_loop "") in
  let v1 = validator ~extracted:true pcsp in
  let first = candidates v1 pcsp in
  let gq = generator_quals pcsp in
  (match p_atoms first with
  | Some (xs, atoms) ->
      check "extracted: P gets atoms with nothing declared"
        (not (List.is_empty atoms));
      check "extracted: every one over P's parameters"
        (List.for_all atoms ~f:(HC.usable xs));
      check "extracted: every one a generator qualifier or its negation"
        (List.for_all (strs atoms) ~f:(Set.mem gq))
  | None -> check "extracted: P gets atoms with nothing declared" false);
  (* the synthesizer's generator has now been instantiated (generator_quals
     above); a fresh validator computes the same candidates *)
  let second = candidates (validator ~extracted:true pcsp) pcsp in
  check "extracted: the same with the synthesizer's generator run before"
    (Option.equal
       (fun (_, a1) (_, a2) -> List.equal String.equal (strs a1) (strs a2))
       (p_atoms first) (p_atoms second));
  check "extracted: the pre-pass answers with nothing declared"
    (Option.is_some (solve v1 pcsp));
  let capped = candidates (validator ~extracted:true ~cap:2 pcsp) pcsp in
  check "cap: at most the cap"
    (Map.Poly.for_all capped ~f:(fun (_, atoms) -> List.length atoms <= 2));
  let decl =
    "(set-info :candidates (P ((y Int)) ((>= y 0) (= y 0) (<= y 100))))"
  in
  let pd = parse_exn (one_loop decl) in
  match p_atoms (candidates (validator ~extracted:true ~cap:2 pd) pd) with
  | Some (_, atoms) ->
      check "cap: declared atoms past the cap are kept, nothing added"
        (List.length atoms = 3)
  | None -> check "cap: declared atoms past the cap are kept, nothing added" false

let () =
  let pre =
    "(define-fun bound ((a Int)) Bool (and (<= a 10) (>= a 0)))"
  in
  let pcsp = parse_exn (one_loop ~pre "") in
  let v = validator ~defined:8 pcsp in
  (match p_atoms (candidates v pcsp) with
  | Some (xs, atoms) ->
      let ten =
        List.exists atoms ~f:(fun phi ->
            String.is_substring (Formula.str_of phi) ~substring:"10")
      in
      check "defined: the body's atoms at P's parameter" ten;
      check "defined: every one over P's parameters"
        (List.for_all atoms ~f:(HC.usable xs))
  | None -> check "defined: the body's atoms at P's parameter" false);
  check "defined: the pre-pass answers from them"
    (Option.is_some (solve v pcsp))

let () =
  printf "houdini_auto_cands: %d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
