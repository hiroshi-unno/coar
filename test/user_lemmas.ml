(* Are the lemmas an input states about its recursive functions read in
 * standard SMT-LIB and used only once proved ([lemmas.user] of the
 * PCSat configuration, [PCSatCommon.RecFunReconstruct.reconstruct
 * ~user_lemmas:true])?  What is held:
 *   - reading: [(define-fun L ((y S)) Bool phi)] with [(set-info :lemma L)]
 *     registers the claim [forall y. phi]; the older
 *     [(set-info f (forall ...))] registers its formula as a claim too and no
 *     longer becomes [f]'s property; a [:lemma] naming no Boolean define-fun
 *     registers nothing;
 *   - a true inductive lemma ([length y >= 0]) is proved, recorded as the
 *     function's property and registered as proved in the complete defining
 *     context the pass ended with, the totality certificate accepts that
 *     context, and a projection to the function alone inherits it (the
 *     function reaches nothing the projection drops, and the proof's own
 *     context is certified), which the exact comparison alone refuses;
 *   - a projection inherits a registration only when the context it was
 *     registered against is certified: with an unproved property beside it
 *     there, the same projection is refused, and with a [true] one accepted;
 *     a projection that drops a function the registered one calls is
 *     refused;
 *   - a false lemma ([length y <= 0]) is never recorded, and the certificate
 *     refuses the function given that property by hand (so acceptance above
 *     is not vacuous);
 *   - a true lemma that is not inductive even with the built-in candidates
 *     ([length y = 2 => is-cons (tail y)]) is ignored, not recorded;
 *   - a lemma applying the function to anything but its own variables
 *     ([length (cons 0 y) > 0]) is not a candidate;
 *   - a lemma about a function another input defined is not tried on this
 *     input's functions;
 *   - with [~user_lemmas:false] nothing is proved for a function whose only
 *     source of lemmas is the user;
 *   - a registration is accepted after a datatype is added to the
 *     environment (which the exact comparison refuses) and refused once a
 *     recorded datatype is declared differently or removed; a second pass
 *     leaves an extended property as it was;
 *   - mutation: with an oracle that answers every question "valid", the
 *     false lemma is recorded, so the checks above can fail.
 *
 * Build and run from the repository root with
 *   dune build test/user_lemmas.exe && ./_build/default/test/user_lemmas.exe *)

open Core
open Ast
open Ast.LogicOld
module R = PCSatCommon.RecFunReconstruct

let ok = ref 0
let bad = ref 0

let check name cond =
  if cond then (
    incr ok;
    printf "ok   %s\n%!" name)
  else (
    incr bad;
    printf "FAIL %s\n%!" name)

let with_file text f =
  let file = Filename_unix.temp_file "user_lemmas" ".smt2" in
  Out_channel.write_all file ~data:text;
  Exn.protect ~f:(fun () -> f file) ~finally:(fun () -> Sys_unix.remove file)

let parse file =
  PCSP.Parser.from_smt2_file
    ~print:(fun _ -> ())
    ~inline:true ~skolem_pred:true file

(* a problem over a list type with a length function [len] and [lemmas], the
   lemma commands written after the definition *)
let problem ~len lemmas =
  sprintf
    {|(set-logic HORN)
(declare-datatypes ((Lst 0)) (((cons (head Int) (tail Lst)) (nil))))
(define-fun-rec %s ((x Lst)) Int (ite ((_ is nil) x) 0 (+ 1 (%s (tail x)))))
%s
(declare-fun P (Int) Bool)
(assert (forall ((x Lst)) (P (%s x))))
(assert (forall ((n Int)) (=> (P n) (>= n 0))))
(check-sat)
|}
    len len lemmas len

let lemma name body = sprintf "(define-fun %s ((y Lst)) Bool %s)\n(set-info :lemma %s)" name body name

let run ?(user_lemmas = true) text =
  with_file text @@ fun file ->
  let pcsp = parse file in
  R.reconstruct ~user_lemmas ~functions:false ~replace:false ~lemmas:false pcsp

let lemmas_of out name =
  List.find_map out.R.lemmas ~f:(fun (f, invs) ->
      if String.equal (Ident.name_of_tvar f) name then Some invs else None)

let strs invs = List.map invs ~f:Formula.str_of
let has sub invs = List.exists (strs invs) ~f:(String.is_substring ~substring:sub)

let entry name =
  Map.Poly.find (get_fenv ()) (Ident.Tvar name)

let only name =
  Map.Poly.filter_keys (get_fenv ()) ~f:(fun k ->
      String.equal (Ident.name_of_tvar k) name)

let user_lemma_count () = List.length (get_user_lemmas ())

(* Registrations made by hand against a context that holds only the
   function [h] (property [forall x. h x >= 0],
   body [0], or a call of [w] whose body is [0]) and a function [g] whose
   property is [true] or the unproved, false [forall y. g y >= 1]; each is
   then asked about the projection that drops [g]. *)
let projection_tests () =
  let int = T_int.SInt in
  let fresh name = Ident.Tvar (name ^ "_" ^ Int.to_string (Random.bits ())) in
  let x = Ident.Tvar "x" in
  let xv = Term.mk_var x int in
  let app f = Term.mk_fvar_app f [ int ] int [ xv ] in
  let nonneg f bound =
    Formula.mk_forall [ (x, int) ]
      (Formula.mk_atom (T_int.mk_geq (app f) (T_int.from_int bound)))
  in
  let entry body prop = ([ (x, int) ], int, body, false, prop) in
  let case ~calls_w ~g_prop =
    let h = fresh "proj_h" and g = fresh "proj_g" and w = fresh "proj_w" in
    let base = Map.Poly.empty in
    let base =
      if calls_w then Map.Poly.set base ~key:w ~data:(entry (T_int.zero ()) (Formula.mk_true ()))
      else base
    in
    let h_prop = nonneg h 0 in
    let h_body = if calls_w then app w else T_int.zero () in
    let with_h = Map.Poly.set base ~key:h ~data:(entry h_body h_prop) in
    let g_prop = if g_prop then Formula.mk_true () else nonneg g 1 in
    let recorded = Map.Poly.set with_h ~key:g ~data:(entry (T_int.zero ()) g_prop) in
    Z3Smt.Z3interface.register_proved_property ~fenv:recorded h h_prop;
    (with_h, w)
  in
  let projected, _ = case ~calls_w:false ~g_prop:true in
  check "projection: accepted when the registered context is certified"
    (Z3Smt.Z3interface.has_total_defining_context_uncached ~id:None projected);
  let projected, _ = case ~calls_w:false ~g_prop:false in
  check "projection: refused when the registered context holds an unproved property"
    (not (Z3Smt.Z3interface.has_total_defining_context_uncached ~id:None projected));
  let with_w, w = case ~calls_w:true ~g_prop:true in
  check "projection: accepted when it keeps the function the property's function calls"
    (Z3Smt.Z3interface.has_total_defining_context_uncached ~id:None with_w);
  check "projection: refused when it drops the function the property's function calls"
    (not
       (Z3Smt.Z3interface.has_total_defining_context_uncached ~id:None
          (Map.Poly.remove with_w w)))

let generated_tests () =
  let saved_fenv = get_fenv () and saved_dtenv = get_dtenv () in
  Exn.protect
    ~finally:(fun () ->
      set_fenv saved_fenv;
      set_dtenv saved_dtenv)
    ~f:(fun () ->
      let text =
        {|(set-logic HORN)
(declare-sort GeneratedLemmaSort 0)
(define-fun-rec SizeOf_fake ((n Int)) Int
  (ite (<= n 0) 0 (+ 2 (SizeOf_fake (- n 1)))))
(declare-fun generated_lemma_p (GeneratedLemmaSort) Bool)
(assert (forall ((x GeneratedLemmaSort)) (generated_lemma_p x)))
(check-sat)
|}
      in
      let pcsp = with_file text parse in
      let dt =
        List.find_exn
          (Map.Poly.data (get_dtenv ()))
          ~f:(fun dt -> String.equal (Datatype.name_of dt) "GeneratedLemmaSort")
      in
      let size_name, expected = Datatype.size_fun_of dt in
      let before = Map.Poly.find_exn (get_fenv ()) size_name in
      check "generated size starts as its complete factory entry"
        (Poly.equal before expected);
      let out =
        R.reconstruct ~user_lemmas:false ~functions:false ~replace:false
          ~lemmas:true pcsp
      in
      check "automatic lemmas leave the complete generated size entry unchanged"
        (match Map.Poly.find (get_fenv ()) size_name with
        | Some actual -> Poly.equal actual expected
        | None -> false);
      check "generated size is absent from the automatic lemma results"
        (Option.is_none (lemmas_of out (Ident.name_of_tvar size_name)));
      check "a user function named SizeOf_fake still receives built-in lemmas"
        (match lemmas_of out "SizeOf_fake" with
        | Some invs -> has ">= 0" invs
        | None -> false);
      let size_only =
        Map.Poly.singleton size_name (Map.Poly.find_exn (get_fenv ()) size_name)
      in
      check "the generated-only context remains total after the lemma pass"
        (Z3Smt.Z3interface.has_total_defining_context_uncached ~id:None
           size_only);
      let extra =
        Datatype.make "GeneratedLemmaUnrelated"
          [
            {
              (Datatype.mk_dt "GeneratedLemmaUnrelated" []) with
              conses = [ Datatype.mk_cons "generated_lemma_unrelated" ];
            };
          ]
          Datatype.FDt
      in
      set_dtenv
        (Map.Poly.set (get_dtenv ())
           ~key:(Datatype.instance_key extra)
           ~data:extra);
      check "generated-only totality survives an unrelated datatype extension"
        (Z3Smt.Z3interface.has_total_defining_context_uncached ~id:None
           size_only))

(* Reprocessing an already strengthened context must not lose the proof of
   properties this very pass established. No datatype is added between passes. *)
let repeated_lemma_tests () =
  let saved_fenv = get_fenv () and saved_dtenv = get_dtenv () in
  Exn.protect
    ~finally:(fun () -> set_fenv saved_fenv; set_dtenv saved_dtenv)
    ~f:(fun () ->
      let text =
        {|(set-logic HORN)
(define-fun-rec repeated_lemma_dbl ((n Int)) Int
  (ite (<= n 0) 0 (+ 2 (repeated_lemma_dbl (- n 1)))))
(declare-fun repeated_lemma_p (Int) Bool)
(assert (forall ((n Int)) (repeated_lemma_p (repeated_lemma_dbl n))))
(check-sat)
|}
      in
      let pcsp = with_file text parse in
      let apply pcsp =
        R.reconstruct ~user_lemmas:false ~functions:false ~replace:false
          ~lemmas:true pcsp
      in
      let first = apply pcsp in
      let before = get_fenv () and datatypes = get_dtenv () in
      let key = Ident.Tvar "repeated_lemma_dbl" in
      check "the first built-in lemma pass certifies its complete context"
        (Z3Smt.Z3interface.has_total_defining_context_uncached ~id:None before);
      let second = apply first.R.problem in
      let after = get_fenv () in
      check "repeated lemma generation adds no datatype"
        (Map.Poly.equal Poly.equal datatypes (get_dtenv ()));
      let shape_and_property env =
        let args, ret, body, recursive, property = Map.Poly.find_exn env key in
        ((args, ret, body, recursive), property)
      in
      let shape_before, property_before = shape_and_property before in
      let shape_after, property_after = shape_and_property after in
      check "repeated lemma generation preserves the function definition"
        (Poly.equal shape_before shape_after);
      printf "repeated lemma pass: property changed=%b\n%!"
        (not (Poly.equal property_before property_after));
      check "repeated built-in lemma generation retains the context certificate"
        (Z3Smt.Z3interface.has_total_defining_context_uncached ~id:None after);
      let third = apply second.R.problem in
      check "a third built-in lemma pass retains the context certificate"
        (Z3Smt.Z3interface.has_total_defining_context_uncached ~id:None
           (get_fenv ()));
      let args, ret, body, recursive, _ = Map.Poly.find_exn (get_fenv ()) key in
      let forged = (args, ret, body, recursive, Formula.mk_forall args (Formula.mk_false ())) in
      let forged_fenv = Map.Poly.set (get_fenv ()) ~key ~data:forged in
      set_fenv forged_fenv;
      let forged_problem =
        PCSP.Problem.map_params third.R.problem ~f:(fun params ->
            { params with PCSP.Params.fenv =
                Map.Poly.set params.PCSP.Params.fenv ~key ~data:forged })
      in
      check "a forged false property is not a certified input context"
        (not (Z3Smt.Z3interface.has_total_defining_context_uncached ~id:None forged_fenv));
      let _ = apply forged_problem in
      check "reprocessing a false property cannot register it as proved"
        (not (Z3Smt.Z3interface.has_total_defining_context_uncached ~id:None
                (get_fenv ()))))

(* A registration made before a datatype is added still counts: the
   datatype environment only extends the recorded one, which leaves the
   meaning of the recorded definitions unchanged.  A recorded datatype that is
   declared differently or removed is refused.  A second pass adds no lemma a
   property already holds, so the property stays the registered one. *)
let extension_tests () =
  let saved_fenv = get_fenv () and saved_dtenv = get_dtenv () in
  Exn.protect
    ~finally:(fun () -> set_fenv saved_fenv; set_dtenv saved_dtenv)
    ~f:(fun () ->
      let pcsp = with_file (problem ~len:"ext_len" "") parse in
      let apply pcsp =
        R.reconstruct ~user_lemmas:false ~functions:false ~replace:false
          ~lemmas:true pcsp
      in
      let first = apply pcsp in
      let key = Ident.Tvar "ext_len" in
      let fenv = get_fenv () and measures = get_declared_measures () in
      let recorded = get_dtenv () in
      let _, _, _, _, prop = Map.Poly.find_exn fenv key in
      check "extension: a lemma is proved for the user function"
        (Option.is_some (lemmas_of first "ext_len"));
      check "extension: registered in its own context"
        (Z3Smt.Z3interface.is_proved_property ~context:(fenv, measures, recorded)
           key prop);
      let extra =
        Datatype.make "ExtensionUnrelated"
          [
            {
              (Datatype.mk_dt "ExtensionUnrelated" []) with
              conses = [ Datatype.mk_cons "extension_unrelated" ];
            };
          ]
          Datatype.FDt
      in
      set_dtenv
        (Map.Poly.set recorded ~key:(Datatype.instance_key extra) ~data:extra);
      let extended = get_dtenv () in
      check "extension: a datatype was added after the registration"
        (Map.Poly.length extended > Map.Poly.length recorded);
      check "extension: the exact comparison refuses the extended context"
        (not
           (Z3Smt.Z3interface.total_context_key_equal (fenv, measures, recorded)
              (fenv, measures, extended)));
      check "extension: the registration is accepted in the extended context"
        (Z3Smt.Z3interface.is_proved_property ~context:(fenv, measures, extended)
           key prop);
      check "extension: the certificate accepts the extended context"
        (Z3Smt.Z3interface.has_total_defining_context_uncached ~id:None fenv);
      let lst_key =
        fst
          (List.find_exn (Map.Poly.to_alist recorded) ~f:(fun (_, dt) ->
               String.equal (Datatype.name_of dt) "Lst"))
      in
      check "mutation: a recorded datatype declared differently is refused"
        (not
           (Z3Smt.Z3interface.is_proved_property
              ~context:(fenv, measures, Map.Poly.set extended ~key:lst_key ~data:extra)
              key prop));
      check "mutation: a recorded datatype removed is refused"
        (not
           (Z3Smt.Z3interface.is_proved_property
              ~context:(fenv, measures, Map.Poly.remove extended lst_key)
              key prop));
      let _ = apply first.R.problem in
      check "a second pass leaves the property as it was"
        (match Map.Poly.find (get_fenv ()) key with
        | Some (_, _, _, _, prop') -> Poly.equal prop prop'
        | None -> false))

let tests () =
  (* reading *)
  let before = user_lemma_count () in
  let _ =
    with_file (problem ~len:"len0" (lemma "len0_nonneg" "(>= (len0 y) 0)"))
      parse
  in
  check "the standard form registers one claim" (user_lemma_count () = before + 1);
  check "the claim is [forall y. len0 y >= 0]"
    (List.exists (get_user_lemmas ()) ~f:(fun (env, phi) ->
         List.length env = 1
         && String.is_substring (Formula.str_of phi) ~substring:"len0"));
  let before = user_lemma_count () in
  let _ =
    with_file
      (problem ~len:"len1"
         "(set-info len1 (forall ((y Lst)) (or ((_ is nil) y) (> (len1 y) 0))))")
      parse
  in
  check "the older form registers one claim" (user_lemma_count () = before + 1);
  check "the older form no longer sets the property"
    (match entry "len1" with
    | Some (_, _, _, _, prop) -> Formula.is_true prop
    | None -> false);
  let before = user_lemma_count () in
  let _ =
    with_file
      (problem ~len:"len2" "(declare-const k Int)\n(set-info :lemma k)\n(set-info :lemma nothing)")
      parse
  in
  check "a :lemma naming no Boolean define-fun registers nothing"
    (user_lemma_count () = before);
  (* a true inductive lemma *)
  let out = run (problem ~len:"len3" (lemma "len3_nonneg" "(>= (len3 y) 0)")) in
  (match (lemmas_of out "len3", entry "len3") with
  | Some invs, Some (_, _, _, _, prop) ->
      check "the true lemma is proved" (has ">= 0" invs);
      check "it is the recorded property" (Formula.is_bind prop);
      (* the proof is registered against the complete defining environment
         the pass ended with (here the global one, which holds every
         function this process read), its measures and its datatypes *)
      let context = (get_fenv (), get_declared_measures (), get_dtenv ()) in
      check "it is registered as proved in its complete context"
        (Z3Smt.Z3interface.is_proved_property ~context (Ident.Tvar "len3") prop);
      check "the certificate accepts the complete context with it"
        (Z3Smt.Z3interface.has_total_defining_context_uncached ~id:None
           (get_fenv ()));
      check "a projection keeping what the function reaches inherits the proof"
        (Z3Smt.Z3interface.has_total_defining_context_uncached ~id:None
           (only "len3"));
      check "the exact comparison alone refuses that projection"
        (not
           (Z3Smt.Z3interface.is_proved_property
              ~context:(only "len3", get_declared_measures (), get_dtenv ())
              (Ident.Tvar "len3") prop));
      projection_tests ();
      let fenv = get_fenv () in
      check "every recorded lemma is valid"
        (List.for_all invs ~f:(fun inv ->
             Z3Smt.Z3interface.is_valid ~id:None fenv
               (Formula.mk_forall (Set.to_list (Formula.term_sort_env_of inv)) inv)))
  | _ -> check "the true lemma is proved" false);
  (* a false lemma *)
  let out = run (problem ~len:"len4" (lemma "len4_nonpos" "(<= (len4 y) 0)")) in
  let invs = Option.value (lemmas_of out "len4") ~default:[] in
  check "the false lemma is not recorded" (not (has "<= 0" invs));
  (match entry "len4" with
  | Some (formals, sret, body, r, _) ->
      let x, s = List.hd_exn formals in
      let forged =
        Formula.mk_forall formals
          (Formula.mk_atom
             (T_int.mk_leq
                (Term.mk_fvar_app (Ident.Tvar "len4") [ s ] sret [ Term.mk_var x s ])
                (T_int.zero ())))
      in
      check "the certificate refuses the false lemma given as the property"
        (not
           (Z3Smt.Z3interface.has_total_defining_context_uncached ~id:None
              (Map.Poly.singleton (Ident.Tvar "len4") (formals, sret, body, r, forged))))
  | None -> check "len4 is defined" false);
  (* a true, non-inductive lemma *)
  let out =
    run
      (problem ~len:"len5"
         (lemma "len5_two" "(=> (= (len5 y) 2) ((_ is cons) (tail y)))"))
  in
  let invs = Option.value (lemmas_of out "len5") ~default:[] in
  check "the true non-inductive lemma is ignored" (not (has "= 2" invs));
  (* not of the candidate shape *)
  let out =
    run (problem ~len:"len6" (lemma "len6_cons" "(> (len6 (cons 0 y)) 0)"))
  in
  let invs = Option.value (lemmas_of out "len6") ~default:[] in
  check "a lemma at a non-variable argument is not a candidate"
    (not (has "> 0" invs) || has ">= 0" invs && not (has "cons" invs));
  (* another input's lemma *)
  let out = run (problem ~len:"len7" "") in
  check "another input's lemmas are not tried on this input's function"
    (Option.is_none (lemmas_of out "len7"));
  (* switched off *)
  let out =
    run ~user_lemmas:false
      (problem ~len:"len8" (lemma "len8_nonneg" "(>= (len8 y) 0)"))
  in
  check "with ~user_lemmas:false no lemma is proved"
    (Option.is_none (lemmas_of out "len8"));
  (* mutation *)
  let saved = !R.oracle in
  (R.oracle := fun ~fenv:_ _ -> true);
  Exn.protect
    ~finally:(fun () -> R.oracle := saved)
    ~f:(fun () ->
      let out =
        run (problem ~len:"len9" (lemma "len9_nonpos" "(<= (len9 y) 0)"))
      in
      check "mutation: a lying oracle records the false lemma"
        (match lemmas_of out "len9" with
        | Some invs -> has "<= 0" invs
        | None -> false))

let () =
  generated_tests ();
  repeated_lemma_tests ();
  extension_tests ();
  tests ();
  printf "%d ok, %d failed\n" !ok !bad;
  if !bad > 0 then exit 1
