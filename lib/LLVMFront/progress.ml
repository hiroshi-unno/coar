(* The forward-progress rule of C11 6.8.5p6 on one function's control-flow
   graph: which blocks lie inside an iteration statement the rule lets an
   implementation assume to terminate, and in which outermost one.

   clang (C11 and later, without -fno-finite-loops) attaches
   [llvm.loop.mustprogress] to the back-edge branch of every iteration
   statement whose controlling expression is not a constant expression.  An
   execution that from some point on stays inside one activation of such a
   statement and performs no observable event diverges silently, which the
   rule makes undefined.  The activation of a statement is left only by
   leaving its outermost enclosing marked statement: an inner statement's
   exit into the body of an outer marked one stays inside the outer
   activation.  So the unit is the outermost marked natural loop.

   The graph is reducible for the code clang emits from C without a [goto]
   into a loop; a marked branch none of whose successors dominates it (an
   irreducible loop) is reported, and the caller refuses the function. *)

(* The immediate dominators of the nodes reachable from node 0 of [succs]:
   [idom.(v)] for a reachable [v <> 0], [idom.(0) = 0], and [-1] for an
   unreachable node.  Cooper, Harvey and Kennedy, "A simple, fast dominance
   algorithm" (Software Practice and Experience, 2001): the iterative
   algorithm over a reverse postorder, intersecting along the current
   dominator tree. *)
let idoms (succs : int list array) : int array =
  let n = Array.length succs in
  let idom = Array.make n (-1) in
  if n = 0 then idom
  else begin
    (* reverse postorder by an explicit stack *)
    let seen = Array.make n false and post = ref [] in
    let rec visit stack =
      match stack with
      | [] -> ()
      | (v, rest) :: up -> (
          match rest with
          | w :: ws ->
              if seen.(w) then visit ((v, ws) :: up)
              else (
                seen.(w) <- true;
                visit ((w, succs.(w)) :: (v, ws) :: up))
          | [] ->
              post := v :: !post;
              visit up)
    in
    seen.(0) <- true;
    visit [ (0, succs.(0)) ];
    let rpo = Array.of_list !post in
    let order = Array.make n (-1) in
    Array.iteri (fun k v -> order.(v) <- k) rpo;
    let preds = Array.make n [] in
    Array.iteri
      (fun v ss ->
        if order.(v) >= 0 then
          List.iter (fun w -> preds.(w) <- v :: preds.(w)) ss)
      succs;
    let rec intersect a b =
      if a = b then a
      else if order.(a) > order.(b) then intersect idom.(a) b
      else intersect a idom.(b)
    in
    idom.(0) <- 0;
    let changed = ref true in
    while !changed do
      changed := false;
      Array.iter
        (fun v ->
          if v <> 0 then
            let processed = List.filter (fun p -> idom.(p) >= 0) preds.(v) in
            match processed with
            | [] -> ()
            | p :: ps ->
                let d = List.fold_left intersect p ps in
                if idom.(v) <> d then (
                  idom.(v) <- d;
                  changed := true))
        rpo
    done;
    idom
  end

(* Whether [a] dominates [b], both reachable. *)
let dominates idom a b =
  let rec up v = v = a || (v <> 0 && up idom.(v)) in
  idom.(b) >= 0 && up b

type result =
  | Regions of int option array
      (** for each block, the head of the outermost marked natural loop that
          contains it, if any *)
  | Irreducible of int
      (** a marked branch's block none of whose successors dominates it *)

(* [regions succs marked]: [succs] the successor lists of a function's blocks
   (block 0 the entry), [marked] the blocks whose terminator carries
   [llvm.loop.mustprogress].

   Contract: for a reachable marked block [b], every successor [h] of [b]
   that dominates [b] is a marked loop head, and the loop's body is [h] and
   every block that reaches [b] without passing [h] (the natural loop of the
   back edge [b -> h], loops of one head merged).  A block's region is the
   head of the largest marked body containing it; natural loops are nested
   or disjoint, so that body contains every other marked body containing the
   block.  Unreachable and unmarked-only blocks get [None], and an
   unreachable marked block is ignored. *)
let regions (succs : int list array) (marked : int list) : result =
  let n = Array.length succs in
  let idom = idoms succs in
  let preds = Array.make n [] in
  Array.iteri
    (fun v ss ->
      if idom.(v) >= 0 then List.iter (fun w -> preds.(w) <- v :: preds.(w)) ss)
    succs;
  let bodies = Hashtbl.create 8 in
  let rec loops = function
    | [] -> None
    | b :: rest when idom.(b) < 0 -> loops rest
    | b :: rest -> (
        match List.filter (fun h -> dominates idom h b) succs.(b) with
        | [] -> Some b
        | heads ->
            List.iter
              (fun h ->
                let body =
                  match Hashtbl.find_opt bodies h with
                  | Some s -> s
                  | None ->
                      let s = Array.make n false in
                      s.(h) <- true;
                      Hashtbl.replace bodies h s;
                      s
                in
                let rec back = function
                  | [] -> ()
                  | v :: vs ->
                      if body.(v) then back vs
                      else (
                        body.(v) <- true;
                        back (preds.(v) @ vs))
                in
                back [ b ])
              heads;
            loops rest)
  in
  match loops marked with
  | Some b -> Irreducible b
  | None ->
      let region = Array.make n None and size = Array.make n 0 in
      Hashtbl.iter
        (fun h body ->
          let k = Array.fold_left (fun k x -> if x then k + 1 else k) 0 body in
          Array.iteri
            (fun v inside ->
              if inside && k > size.(v) then (
                region.(v) <- Some h;
                size.(v) <- k))
            body)
        bodies;
      Regions region
