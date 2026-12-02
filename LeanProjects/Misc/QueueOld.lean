inductive Queue (α : Type u)
  | nil
  | Enqueue : Queue α → α → Queue α

def Dequeue : Queue α → Queue α
  | .nil => .nil
  | .Enqueue .nil _x => .nil
  | .Enqueue Q x => .Enqueue (Dequeue Q) x

def Size : Queue α → Nat
  | .nil => 0
  | .Enqueue Q _x => 1 + (Size Q)


theorem size_dec : Q ≠ .nil → Size (Dequeue Q) < Size Q := by
  intro hQ
  fun_induction Dequeue
  · exact False.elim (hQ rfl)
  · simp [Size]
  · rename_i α Q x hx ih
    have := ih hx
    simp [this, Size]

#print size_dec
#print axioms size_dec
