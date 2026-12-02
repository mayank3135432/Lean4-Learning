inductive Queue (α : Type u)
  | nil
  | Enqueue : Queue α → α → Queue α

theorem hum {Q : Queue α} : Q.Enqueue y ≠ .nil := by
  intro h
  contradiction

#print hum
#print Queue.ctorIdx

def Queue.Dequeue (Q : Queue α) (hQ : Q ≠ .nil) : Queue α := match Q with
  | .nil => .nil
  | .Enqueue .nil _x => .nil
  | .Enqueue (.Enqueue Q y) x => .Enqueue (.Dequeue (.Enqueue Q y) (by simp)) x

#print Queue.Dequeue
#print Queue.Dequeue._f
def Size : Queue α → Nat
  | .nil => 0
  | .Enqueue Q _x => 1 + (Size Q)
