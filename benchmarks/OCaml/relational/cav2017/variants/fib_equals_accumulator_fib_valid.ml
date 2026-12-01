(* [fast_fib] was used here but never defined, so OCaml rejected the file.
   It is defined below as the usual accumulator version of [fib], which its
   name and the assertion's question (do the two Fibonacci functions agree)
   ask for. *)
let rec fib x =
  if x = 0 then 0
  else if x = 1 then 1
  else fib (x - 1) + fib (x - 2)

let rec fib_acc n a b =
  if n = 0 then a
  else fib_acc (n - 1) b (a + b)

let fast_fib x = fib_acc x 0 1

let main x = assert(fib x = fast_fib x)
