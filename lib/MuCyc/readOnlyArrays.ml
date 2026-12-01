(* Elimination of an array variable that is only read, by Ackermann's
   reduction: an array read at finitely many indices is treated as a unary
   function, each application replaced by a fresh value and functional
   consistency stated between every pair.

   Statement.  Let [x] be a variable of sort [Array si se] that occurs in a
   formula [F] only as [select x i_1], ..., [select x i_m], no [i_k]
   mentioning [x], and none of these reads under a binder.  With fresh
   [v_1], ..., [v_m] of sort [se] and [Ack = /\_{k<l} (i_k = i_l => v_k = v_l)],
   in every model of the array theory
     [forall x. F]  iff  [forall v~. Ack => F[v_k / select x i_k]]
   and dually [exists x. F] iff [exists v~. Ack /\ F[v_k / select x i_k]].
   Proof: the reads of any array satisfy [Ack]; conversely, for values [v_k]
   that agree wherever their indices do, the array that stores [v_k] at [i_k]
   over any base array reads them back. *)

open Core
open Common.Ext
open Ast
open Ast.LogicOld

(* [replace_reads x se k]: calls [k map_t map_f], where [map_t] and [map_f]
   replace in a term or a formula every read [select x i] whose index does not
   mention [x] and that is not under a binder by a variable of sort [se], one
   fresh variable per distinct index (compared structurally), shared between
   all the calls [k] makes.  Returns [k]'s result and the reads, as pairs of
   index and variable in order of first occurrence.  The rewrite is bottom-up,
   so a read whose index is itself such a read is replaced too.  Whether [x]
   still occurs afterwards (under a binder, as an argument, under a store) is
   the caller's question: only when it does not is the result the statement's
   right-hand side. *)
let replace_reads x se k =
  let reads = ref [] in
  let read_of i =
    match List.find !reads ~f:(fun (i', _) -> Stdlib.( = ) i i') with
    | Some (_, v) -> v
    | None ->
        let v = Ident.mk_fresh_tvar () in
        reads := !reads @ [ (i, v) ];
        v
  in
  let rw = function
    | Term.FunApp (T_array.ASelect _, [ Term.Var (x', _, _); i ], _)
      when Ident.tvar_equal x x' && not (Set.mem (Term.tvs_of i) x) ->
        Term.mk_var (read_of i) se
    | t -> t
  in
  let res =
    k (Term.map_term_no_binders ~f:rw) (Formula.map_term_no_binders ~f:rw)
  in
  (res, !reads)

(* [ackermann se reads]: the constraints [i_k = i_l => v_k = v_l] for each
   pair [k < l] of [reads] ([replace_reads]'s second result). *)
let ackermann se reads =
  List.concat_mapi reads ~f:(fun k (ik, vk) ->
      List.filteri reads ~f:(fun l _ -> l > k)
      |> List.map ~f:(fun (il, vl) ->
          Formula.mk_imply (Formula.eq ik il)
            (Formula.eq (Term.mk_var vk se) (Term.mk_var vl se))))

(* [elim_clause (uni_senv, phi)]: for a clause [forall uni_senv. phi], the
   clause with every array variable of [uni_senv] that [phi] only reads
   eliminated as in the statement above (universal case: [phi] becomes
   [Ack => phi']), one variable at a time until none is left; [None] when no
   variable was eliminated.  A variable [phi] does not mention at all, or
   mentions otherwise than by reads (also under a binder), is left as it is.
   Precondition: [phi]'s free term variables are among [uni_senv]'s.
   Guarantee: the result is equivalent to the input in every model of the
   array theory; its universals are [uni_senv]'s minus the eliminated arrays
   plus the fresh element variables. *)
let elim_clause (uni_senv, phi) =
  let elim (uni_senv, phi) (x, s) =
    match s with
    | T_array.SArray (_, se) ->
        let phi', reads = replace_reads x se (fun _ map_f -> map_f phi) in
        if List.is_empty reads || Set.mem (Formula.tvs_of phi') x then None
        else
          let uni_senv =
            List.fold reads ~init:(Map.Poly.remove uni_senv x)
              ~f:(fun m (_, v) -> Map.Poly.set m ~key:v ~data:se)
          in
          let phi =
            match ackermann se reads with
            | [] -> phi'
            | ack -> Formula.mk_imply (Formula.and_of ack) phi'
          in
          Some (uni_senv, phi)
    | _ -> None
  in
  let rec loop changed c =
    match List.find_map (Map.Poly.to_alist (fst c)) ~f:(elim c) with
    | None -> if changed then Some c else None
    | Some c -> loop true c
  in
  loop false (uni_senv, phi)
