(* Does [Common.Ext.Hashtbl.mem_lazy t key] answer [Hashtbl.mem t (Lazy.force key)] and force [key] only
   when [t] is nonempty?  The validator looks a per-clause key (the clause printed whole and digested) up in
   tables that stay empty on most problems; the helper is what keeps that key from being built.

   Random tables of 0-4 string keys, random lookups: the answer must equal the plain lookup's, and an empty
   table must leave the key unforced.  Prints "ok N" and exits 0, or the first counterexample and exits 1.

   dune build test/hashtbl_mem_lazy.exe && ./_build/default/test/hashtbl_mem_lazy.exe *)
open Core

let () =
  let rng = Random.State.make [| 20261030 |] in
  let n = 10_000 in
  for i = 1 to n do
    let t = Hashtbl.create (module String) in
    for _ = 1 to Random.State.int rng 5 do
      Hashtbl.set t ~key:(Int.to_string (Random.State.int rng 6)) ~data:()
    done;
    let k = Int.to_string (Random.State.int rng 6) in
    let forced = ref false in
    let key =
      lazy
        (forced := true;
         k)
    in
    let got = Common.Ext.Hashtbl.mem_lazy t key in
    let want = Hashtbl.mem t k in
    if not (Bool.equal got want) then (
      eprintf "case %d: mem_lazy %b, mem %b\n" i got want;
      exit 1);
    if Hashtbl.is_empty t && !forced then (
      eprintf "case %d: key forced on an empty table\n" i;
      exit 1)
  done;
  printf "ok %d\n" n
