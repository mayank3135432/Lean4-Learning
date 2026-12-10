inductive myNat where
  | ze : myNat
  | succ : myNat → myNat

def myNat.add : myNat → myNat → myNat
  | .ze, n => n
  | .succ m, n => .succ (m.add n)

def myNat.mul : myNat → myNat → myNat
  | .ze, _n => .ze
  | .succ m, n => n.add (m.mul n)

def three := (myNat.ze.succ.succ.succ)
def two := (myNat.ze.succ.succ)

#eval three.mul two

def myNat.toNat : myNat → Nat
  | .ze => 0
  | .succ n => .succ (n.toNat)

def Nat.tomyNat : Nat → myNat
  | 0 => .ze
  | .succ n => .succ n.tomyNat

/-
theorem toadd : ∀ n m : myNat, (n.add m).toNat = n.toNat + m.toNat := by
  intro n m
  induction n
  · simp [myNat.toNat, myNat.add]
  · rename_i a aih
    induction a
    · simp [myNat.toNat, myNat.add, Nat.add_comm]
    · rename_i a ih
      grind [myNat.toNat, myNat.add, Nat.add_comm, *]
       -/
