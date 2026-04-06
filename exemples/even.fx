/* f calcule si x est pair, g calcule si x est impair */
def f(x) = if x == 0 then 1 else g(x-1)
def g(x) = if x == 0 then 0 else f(x-1)
val r = f(6)
val _ = print_int(r)
val _ = print_string("\n")
/* answer: 1 */
