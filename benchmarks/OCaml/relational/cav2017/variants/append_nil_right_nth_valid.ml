type list = Nil | Cons of int * list

let rec make_list n =
  if n < 0
  then Nil
  else Cons((*Rondom.int *)0, make_list (n - 1))

let rec append xs ys =
  match xs with
  | Nil -> ys
  | Cons(x, xs') ->
    let rs = append xs' ys in
    Cons(x, rs)

let rec nth_aux l n =
  match l with
  | Nil -> 0(*assert false*)
  | Cons(a,l) -> if n = 0 then a else nth_aux l (n-1)

let nth l n =
  if n < 0 then 0(*assert false*) else nth_aux l n

let main i n =
  let xs = make_list n in
  let ys = append xs Nil in
  assert (nth ys i = nth xs i)
