import LeanProjects.CONTINUATIONS.Continuations.Continue

namespace basic_cont

def AND (l : List Bool) (hl : l ≠ []) : Bool := match l with
  | [x] => x
  | x :: y :: xs => x.and (AND (y :: xs) (by simp))


def AND_k (l : List Bool) (hl : l ≠ []) (k : Bool → Bool) : Bool := match l with
  | x :: [] => k x
  | x :: y :: xs =>
    if x = false then false
    else AND_k (y :: xs) (by simp) (fun v => k v)

#eval AND [true, false, true, true] (by simp)
#eval AND_k [true, false, true, true] (by simp) (fun v => v)
