def fact : Nat → Nat :=
    fun n => match n with
    |   0 => 1
    |   m + 1 => n * fact m
def fact_k (n : Nat) (k : Nat → Nat) : Nat :=
    match n with
    |   0 => k 1
    |   m + 1 => fact_k m (fun v => k (n * v))
def top_k : Nat → Nat := fun v => v

#eval fact 7
#eval fact_k 7 top_k

inductive Cont (α : Type) : Type where
|   TopK : Cont α
|   CloK : (α → α) → Cont α → Cont α

def apply_k (k : Cont α) (v  : α) : α :=
    match k with
    |   .TopK => v
    |   .CloK clo saved_k => apply_k saved_k (clo v)

def better_fact (n : Nat) (k : Cont Nat) : Nat :=
    match n with
    |   0 => apply_k k 1
    |   m + 1 => better_fact m (Cont.CloK (fun v => n * v) k)

#eval better_fact 7 .TopK


theorem helper : better_fact n k = apply_k k (fact n) := by
    induction n generalizing k with
    |   zero =>
            rfl
    |   succ n h =>
            simp [better_fact, fact]
            rw [@h (Cont.CloK (fun v ↦ (n + 1) * v) k)]
            simp [apply_k]

#check Nat.strongRecOn
theorem equfact : ∀ n, better_fact n .TopK = fact n := by
    intro n
    fun_induction fact with
    |   case1 => rfl
    |   case2 m ih1 =>
            simp [better_fact]
            apply helper
