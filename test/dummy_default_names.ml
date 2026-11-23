(* The default dummy of an uninterpreted sort or a sort variable
   ([T_dt.mk_dummy]) is a variable whose name encodes the sort's structural
   key, and it is registered in the dummy term list that
   [get_dummy_term_senv] quantifies.  The name is remembered per sort and the
   registration is skipped while the list has not been replaced, so two
   properties hold that no benchmark checks:

   - the name is the one the per-byte form gives:
       "dummy_default_" ^ concat (sprintf "%02x" byte) over
       [Sexp.to_string (Datatype.structural_sort_key sort)],
     on the first call and on every later one;
   - after the list is replaced ([init_dummy_term_senv],
     [set_dummy_term_senv]), the next [mk_dummy] registers the name again, so
     the list holds every default dummy made since the replacement.

   Build and run with
     dune build test/dummy_default_names.exe && ./_build/default/test/dummy_default_names.exe *)

open Core
open Ast
open Ast.LogicOld

let ok = ref 0
let violations = ref 0

let check name cond =
  if cond then incr ok
  else (
    incr violations;
    print_endline @@ "FAIL " ^ name)

let old_encoding text =
  String.concat_map text ~f:(fun c -> sprintf "%02x" (Char.to_int c))

let expected_name sort =
  "dummy_default_"
  ^ old_encoding (Sexp.to_string (Datatype.structural_sort_key sort))

let name_of_dummy sort =
  match T_dt.mk_dummy sort with
  | Term.Var (Ident.Tvar name, _, _) -> Some name
  | _ -> None

let registered sort name =
  List.exists (get_dummy_term_senv ()) ~f:(fun (Ident.Tvar n, s) ->
      String.equal n name && Stdlib.(s = sort))

(* sorts with every byte class the key can carry: names with punctuation and
   non-ASCII bytes, nested parameters, and sort variables *)
let sorts =
  [
    T_dt.SUS ("A", []);
    T_dt.SUS ("node", [ T_int.SInt ]);
    T_dt.SUS ("weird name (x) \"q\" \xe3\x81\x82", [ T_bool.SBool ]);
    T_dt.SUS ("pair", [ T_dt.SUS ("A", []); T_seq.SSeq T_int.SInt ]);
    Sort.SVar (Ident.Svar "a");
    Sort.SVar (Ident.Svar "'b_1");
    T_dt.SUS
      ("deep", [ T_dt.SUS ("deep", [ T_dt.SUS ("deep", [ T_real.SReal ]) ]) ]);
  ]

let () =
  init_dummy_term_senv ();
  (* three calls per sort: the first computes and registers, the others hit
     the memo; every one must give the per-byte name and leave it registered *)
  List.iter sorts ~f:(fun sort ->
      let want = expected_name sort in
      for round = 1 to 3 do
        let label = sprintf "%s round %d" want round in
        (match name_of_dummy sort with
        | Some got -> check ("name " ^ label) (String.equal got want)
        | None -> check ("not a variable " ^ label) false);
        check ("registered " ^ label) (registered sort want)
      done);
  (* the list replaced: each name must come back on the next call, once *)
  List.iter [ `Init; `Set_other ] ~f:(fun how ->
      (match how with
      | `Init -> init_dummy_term_senv ()
      | `Set_other ->
          set_dummy_term_senv [ (Ident.Tvar "unrelated", T_int.SInt) ]);
      List.iter sorts ~f:(fun sort ->
          let want = expected_name sort in
          check
            ("absent after replacement " ^ want)
            (not (registered sort want));
          ignore (T_dt.mk_dummy sort : Term.t);
          ignore (T_dt.mk_dummy sort : Term.t);
          check ("re-registered " ^ want) (registered sort want);
          check
            ("registered once " ^ want)
            (List.count (get_dummy_term_senv ()) ~f:(fun (Ident.Tvar n, _) ->
                 String.equal n want)
            = 1)));
  printf "dummy_default_names: %d ok, %d violations\n" !ok !violations;
  if !violations > 0 then exit 1
