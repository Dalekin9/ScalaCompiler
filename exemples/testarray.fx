val t = new[2]
val _ = t[0] := new[2]
val _ = t[1] := new[2]
val _ = t[0][1] := 6
val _ = t[1][0] := 2

val _ = print_int(t[1][0])