inductive Num where
|   Zero : Num
|   Next : Num → Num
deriving Repr

#print Num.Zero
#check Num.Next (Num.Zero)

def My_One := Num.Next (Num.Zero)

def My_Add (a : Num) (b : Num) :=
    match b with
    |   Num.Zero => a
    |   Num.Next q => Num.Next (My_Add a q)

--
