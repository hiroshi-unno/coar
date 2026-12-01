(* Do the enumerations behind MuStrat's [relative_completeness] keep their
   contract ([MuStrat.RelComplete])?

   Part A, integer terms ([Ints]): over one and two parameters, layers 1 to 3
   -- each layer's list extends the previous one as a prefix, no term is
   listed twice, the constants of layer [l] are exactly [-l .. l], and
   [p0 div 2] is in layer 2 over one parameter (the Skolem function of
   [forall x. exists y. 2y <= x <= 2y + 1]); and the old term a term is
   rendered as means what [Ints.eval] computes (floor division, negative
   arguments included), asked of Z3 at random points.

   Part B, vectors ([Vectors]): over two one-parameter slots, every vector of
   layers 1 and 2 is returned exactly once before any vector of layer 3, and
   every vector of layer 1 before any vector with a component new in layer 2.

   Part C, rankings ([Rankings]): every relation the cursor returns, over an
   integer and over a real state, is transitive (asked of Z3), as Lemma
   10.43.3's proof says of every ranking-function relation; a mutant without
   the equalities of the earlier components is reported not transitive, so
   the check can fail.  Layer 1 over one integer position holds exactly one
   relation per term of layer 1. *)

open Core
open Ast
open Ast.LogicOld
module RC = MuStrat.RelComplete

let ok = ref 0
let bad = ref 0

let fail what =
  incr bad;
  print_endline ("VIOLATION  " ^ what)

let pass what =
  incr ok;
  print_endline ("ok    " ^ what)

let valid phi =
  match
    Z3Smt.Z3interface.check_valid ~timeout:(Some 10000) ~id:None
      (LogicOld.get_fenv ()) phi
  with
  | `Valid -> Some true
  | `Invalid _ -> Some false
  | _ -> None

let tv s = Ident.Tvar s

(* ------------------------------------------------------------------ *)

let part_a () =
  List.iter [ 1; 2 ] ~f:(fun arity ->
      let layers = List.init 4 ~f:(fun l -> RC.Ints.layer ~arity l) in
      List.iteri layers ~f:(fun l a ->
          if l >= 1 then (
            let prev = List.nth_exn layers (l - 1) in
            let prefix =
              Array.length prev <= Array.length a
              && Array.for_alli prev ~f:(fun i t -> RC.Ints.compare t a.(i) = 0)
            in
            if prefix then pass (sprintf "A1 arity %d: layer %d extends layer %d" arity l (l - 1))
            else fail (sprintf "A1 arity %d: layer %d does not extend layer %d" arity l (l - 1));
            let strs = Array.to_list (Array.map a ~f:RC.Ints.to_string) in
            if List.contains_dup strs ~compare:String.compare then
              fail (sprintf "A2 arity %d: layer %d lists a term twice" arity l)
            else pass (sprintf "A2 arity %d: layer %d (%d terms) lists each once" arity l (Array.length a));
            let consts =
              Array.to_list a
              |> List.filter ~f:(fun t -> List.is_empty t.RC.Ints.lin)
              |> List.map ~f:(fun t -> Z.to_int t.RC.Ints.const)
              |> List.sort ~compare:Int.compare
            in
            if List.equal Int.equal consts (List.init ((2 * l) + 1) ~f:(fun i -> i - l))
            then pass (sprintf "A3 arity %d: the constants of layer %d are -%d .. %d" arity l l l)
            else fail (sprintf "A3 arity %d: layer %d's constants are not -%d .. %d" arity l l l))));
  let l2 = RC.Ints.layer ~arity:1 2 in
  if Array.exists l2 ~f:(fun t -> String.equal (RC.Ints.to_string t) "(p0 div 2)")
  then pass "A4: p0 div 2 is in layer 2 over one parameter"
  else fail "A4: p0 div 2 is not in layer 2 over one parameter";
  (* A5: rendering against evaluation *)
  let params = [| tv "p0"; tv "p1" |] in
  let layer3 = RC.Ints.layer ~arity:2 3 in
  let rng = Random.State.make [| 7 |] in
  let checked = ref 0 and wrong = ref 0 in
  for _ = 1 to 60 do
    let t = layer3.(Random.State.int rng (Array.length layer3)) in
    let env = [| Z.of_int (Random.State.int rng 21 - 10); Z.of_int (Random.State.int rng 21 - 10) |] in
    let v = RC.Ints.eval env t in
    let phi =
      Formula.mk_imply
        (Formula.and_of
           (Array.to_list
              (Array.mapi params ~f:(fun i x ->
                   Formula.eq (Term.mk_var x T_int.SInt) (T_int.mk_int env.(i))))))
        (Formula.eq (RC.Ints.to_term params t) (T_int.mk_int v))
    in
    match valid phi with
    | Some true -> incr checked
    | _ ->
        incr wrong;
        print_endline ("  rendered term disagrees: " ^ RC.Ints.to_string t)
  done;
  if !wrong = 0 then pass (sprintf "A5: %d rendered terms mean what eval computes" !checked)
  else fail (sprintf "A5: %d of %d rendered terms disagree with eval" !wrong (!checked + !wrong))

let part_a_concurrent () =
  let workers = 8 in
  let ready = Atomic.make 0 in
  let go = Atomic.make false in
  let ints = Array.create ~len:workers None in
  let reals = Array.create ~len:workers None in
  let work i =
    ignore (Atomic.fetch_and_add ready 1 : int);
    while not (Atomic.get go) do
      Domain.cpu_relax ()
    done;
    ints.(i) <- Some (RC.Ints.layer ~arity:5 2);
    reals.(i) <- Some (RC.Reals.layer ~arity:5 2)
  in
  let domains = List.init workers ~f:(fun i -> Domain.spawn (fun () -> work i)) in
  while Atomic.get ready <> workers do
    Domain.cpu_relax ()
  done;
  Atomic.set go true;
  List.iter domains ~f:Domain.join;
  let same a =
    match a.(0) with
    | None -> false
    | Some first ->
        Array.for_all a ~f:(function
          | Some value -> phys_equal first value
          | None -> false)
  in
  if same ints && same reals then
    pass
      (sprintf
         "A6: %d concurrent misses return one installed integer and real layer"
         workers)
  else
    fail "A6: concurrent layer misses returned different installed arrays"

(* ------------------------------------------------------------------ *)

let part_b () =
  let slot = RC.int_slot [| tv "p0" |] in
  let cur = RC.Vectors.create [| slot; slot |] in
  let size l = slot.RC.size l in
  let seen = Hashtbl.Poly.create () in
  let order = ref [] in
  let rec go () =
    match RC.Vectors.next cur with
    | Some v when cur.RC.Vectors.layer <= 2 ->
        let key = Array.map v ~f:Term.str_of |> Array.to_list |> String.concat ~sep:"|" in
        Hashtbl.update seen key ~f:(function None -> 1 | Some n -> n + 1);
        order := v :: !order;
        go ()
    | _ -> ()
  in
  go ();
  let n = Hashtbl.length seen in
  let dups = Hashtbl.count seen ~f:(fun c -> c > 1) in
  if n = size 2 * size 2 && dups = 0 then
    pass (sprintf "B1: the %d vectors of layers 1-2 each returned once" n)
  else fail (sprintf "B1: %d distinct vectors (%d repeated), expected %d" n dups (size 2 * size 2));
  (* B2: layer-1 vectors first *)
  let l1 = RC.Ints.layer ~arity:1 1 |> Array.map ~f:(fun t -> Term.str_of (RC.Ints.to_term [| tv "p0" |] t)) in
  let in_l1 v = Array.for_all v ~f:(fun t -> Array.mem l1 (Term.str_of t) ~equal:String.equal) in
  let order = List.rev !order in
  let first_new = List.findi order ~f:(fun _ v -> not (in_l1 v)) in
  let last_old = List.foldi order ~init:(-1) ~f:(fun i acc v -> if in_l1 v then i else acc) in
  match first_new with
  | Some (i, _) when last_old < i -> pass "B2: every layer-1 vector precedes the first new one"
  | _ -> fail "B2: a layer-1 vector comes after a vector new in layer 2"

(* ------------------------------------------------------------------ *)

let transitive k phi_of =
  (* [phi_of a b] is the relation from state [a] to state [b] *)
  let n = Array.length k.RC.Rankings.earlier in
  let st prefix =
    List.init n ~f:(fun i ->
        let _, s = k.RC.Rankings.earlier.(i) in
        (tv (sprintf "%s%d" prefix i), s))
  in
  let a = st "a" and b = st "b" and c = st "c" in
  let ren from to_ phi =
    Formula.subst
      (Map.Poly.of_alist_exn
         (List.map2_exn from to_ ~f:(fun (x, _) (y, s) -> (x, Term.mk_var y s))))
      phi
  in
  let earlier = Array.to_list k.RC.Rankings.earlier and later = Array.to_list k.RC.Rankings.later in
  let at x y = ren (earlier @ later) (x @ y) phi_of in
  valid (Formula.mk_imply (Formula.and_of [ at a b; at b c ]) (at a c))

let part_c () =
  let check_key name k count =
    let cur = RC.Rankings.cursor [ k ] in
    let checked = ref 0 and wrong = ref 0 and unknown = ref 0 in
    for _ = 1 to count do
      match RC.Rankings.next cur with
      | Some [ phi ] -> (
          match transitive k phi with
          | Some true -> incr checked
          | Some false ->
              incr wrong;
              print_endline ("  not transitive: " ^ Formula.str_of phi)
          | None -> incr unknown)
      | _ -> ()
    done;
    if !wrong = 0 && !checked > 0 then
      pass (sprintf "C1 %s: %d relations transitive (%d undecided)" name !checked !unknown)
    else fail (sprintf "C1 %s: %d of %d relations not transitive" name !wrong (!checked + !wrong))
  in
  let int_key =
    RC.Rankings.key_of
      ~earlier:[ (tv "x0", T_int.SInt); (tv "x1", T_int.SInt) ]
      ~later:[ (tv "y0", T_int.SInt); (tv "y1", T_int.SInt) ]
  in
  check_key "integer state" int_key 120;
  let real_key =
    RC.Rankings.key_of ~earlier:[ (tv "x0", T_real.SReal) ] ~later:[ (tv "y0", T_real.SReal) ]
  in
  check_key "real state" real_key 40;
  (* C2: the mutant without the earlier components' equalities *)
  let x = Term.mk_var (tv "x0") T_int.SInt and y = Term.mk_var (tv "y0") T_int.SInt in
  let k1 =
    RC.Rankings.key_of ~earlier:[ (tv "x0", T_int.SInt) ] ~later:[ (tv "y0", T_int.SInt) ]
  in
  let c1 = x and c2 = T_int.mk_neg x in
  let c1y = y and c2y = T_int.mk_neg y in
  let dec a b = Formula.and_of [ Formula.geq (T_int.mk_sub a b) (T_int.mk_int Z.one); Formula.geq a (T_int.mk_int Z.zero) ] in
  let mutant = Formula.or_of [ dec c1 c1y; dec c2 c2y ] in
  (match transitive k1 mutant with
  | Some false -> pass "C2: the mutant without earlier-component equalities is reported not transitive"
  | _ -> fail "C2: the mutant was not reported not transitive");
  (* C3: layer 1 over one integer position *)
  let cur = RC.Rankings.cursor [ k1 ] in
  let n = ref 0 in
  let rec go () =
    match RC.Rankings.next cur with
    | Some _ when cur.RC.Rankings.layer <= 1 ->
        incr n;
        go ()
    | _ -> ()
  in
  go ();
  let expected = Array.length (RC.Ints.layer ~arity:1 1) in
  if !n = expected then pass (sprintf "C3: layer 1 holds %d relations, one per term" !n)
  else fail (sprintf "C3: layer 1 holds %d relations, expected %d" !n expected)

let () =
  part_a ();
  part_a_concurrent ();
  part_b ();
  part_c ();
  printf "%d ok, %d violations\n" !ok !bad;
  if !bad > 0 then exit 1
