(* The untyped AST of the input, kept for the whole run.

   Frama-C clears its untyped AST together with the states that depend on
   the typed AST, and not only on [Ast.mark_as_changed]: [Ast.mark_as_grown]
   clears it too, and the kernel calls that itself, for instance from
   [Globals.Vars.add_string_literal].  The source map reads the extents of
   the input's statements and functions from the untyped AST; without it
   every entry loses its function and falls back to the position Frama-C
   gave the statement, which for an assignment is its right-hand side.

   Contract: [remember] runs once per run, right after the input is parsed
   and before any pass changes the AST; it replaces what an earlier run in
   the same process remembered.  [get] is the kernel's untyped AST when it
   still has one, else the remembered one, else [None].  [restore] puts the
   remembered one back into the kernel when the kernel has none. *)

let remembered : Cabs.file list option ref = ref None

let current () =
  try Some (Ast.UntypedFiles.get ()) with Ast.NoUntypedAst | Ast.Bad_Initialization _ -> None

let remember () = remembered := current ()

let get () = match current () with Some _ as u -> u | None -> !remembered

let restore () =
  match (current (), !remembered) with
  | None, Some u -> Ast.UntypedFiles.set u
  | _ -> ()
