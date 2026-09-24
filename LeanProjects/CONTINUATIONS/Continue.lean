--set_option trace.compiler.ir.result true
def fact : Nat → Nat :=
    fun n => match n with
    |   0 => 1
    |   m + 1 => n * fact m

namespace basic_cont
def fact_k (n : Nat) (k : Nat → Nat) : Nat :=
    match n with
    |   0 => k 1
    |   m + 1 => fact_k m (fun v => k (n * v))
def top_k : Nat → Nat := fun v => v

#eval fact 7
#eval fact_k 7 top_k
end basic_cont

namespace ADT_Cont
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
            simp only [apply_k]

#check Nat.strongRecOn
theorem equfact : ∀ n, better_fact n .TopK = fact n := by
    intro n
    fun_induction fact with
    |   case1 => rfl
    |   case2 m ih1 =>
            simp [better_fact]
            apply helper
end ADT_Cont

namespace GADT_Cont

def fib (n : Nat) : Nat := match n with
|   0 => 0
|   1 => 1
|   n + 2 => fib (n + 1) + fib n

-- weird Hmmm. Hummhumhummhummm
-- Hummhumhummhumm - Hum0-hum-hum-hum-hum- HuMM HUM HM
/- inductive Cont : Type → Type → Type 2 where
|   TopK : Cont ρ ρ
|   CloK : (α → (Cont ρ β) → β) → Cont ρ β → Cont ρ
 -/
-- Negative occurence ... does not work
/-
def apply_k (k : Cont ρ α) (v : α) : ρ :=
    match k with
    |   .TopK => v
    |   .CloK f c => apply_k c (f v)
 -/
/- def fib_k (n : Nat) (k : Cont Nat Nat) : Nat := match n with
|   0 => apply_k k 0
|   1 => apply_k k 1
|   n + 2 => fib_k (n + 1) (.CloK (fun v => ))
 -/
end GADT_Cont


namespace MonadicCont

def Cont (r α : Type) : Type := (α → r) → r

def runCont (c : Cont r α) (k : α → r) : r := c k

instance : Monad (Cont r) where
    pure x := fun k => k x
    bind c f := fun k => c (fun x => f x k)

def callCC {r α β : Type} (f : (α → Cont r β) → Cont r α) : Cont r α :=
    fun k => f (fun x => fun _ => k x) k


def fact (n : Nat) : Nat := match n with
|   0 => 1
|   m + 1 => n * fact m

def fact_k (n : Nat) : Cont Nat Nat := match n with
|   0 => pure 1
|   m + 1 => do
        let res ← fact_k m
        pure (n * res)

#eval fact 5
#eval runCont (fact_k 5) (fun v => v)
#eval runCont (fact_k 5) (fun v => 2*v)

theorem fact_and_fact {m : Nat} {foo : Nat → Nat} : (fact_k m foo) = foo (fact m) := by
    induction m generalizing foo with
    |   zero =>
            simp [fact_k, pure, fact]
    |   succ n hn =>
            simp only [fact_k, bind, pure, fact]
            rw [@hn (fun v => foo ((n + 1) * v))]

theorem fact_eq_fact : ∀ n, fact n = runCont (fact_k n) (fun v => v) := by
    intro n
    simp [runCont]
    induction n with
    |   zero =>
            rfl
    |   succ m hm =>
            simp only [fact, fact_k, bind, pure]
            rw [← @fact_and_fact m (fun x => (m + 1) * x)]

#print fact_and_fact

def fib (n : Nat) : Nat := match n with
|   0 => 0
|   1 => 1
|   n + 2 => fib (n + 1) + fib n

def fib_k (n : Nat) : Cont Nat Nat := match n with
|   0 => pure 0
|   1 => pure 1
|   n + 2 => do
        let res₁ ← fib_k n
        let res₂ ← fib_k (n + 1) -- skonger beehive
        pure (res₁ + res₂)

#print fib_k



#eval fib 6
#eval (fib_k 6) (fun v => v)
#eval (fib_k 6) (fun v => 2*v)
-- fun x ↦ fib_k (n + 1) fun x_1 ↦ x + x_1
#eval fib 8
#eval (fib_k 6) (fun x ↦ fib_k (6 + 1) fun x_1 ↦ x + x_1)
def foo : Nat → Nat → Nat := fun x y => x * y
#eval (fun x ↦ fib_k (6 + 1) fun x_1 ↦ (foo x x_1)) (fib 6)
#eval (fib_k 6) (fun x ↦ fib_k (6 + 1) fun x_1 ↦ (foo x x_1))

theorem fib_my_fib {m : Nat} {foo : Nat → Nat → Nat} :
    fib_k m (fun x => fib_k (m + 1) fun x₁ => (foo x x₁))
    = (fun x => fib_k (m + 1) fun x₁ => (foo x x₁)) (fib m) := by
    induction m generalizing foo with
    |   zero =>
            simp [fib_k, fib, pure]
    |   succ n hn =>
            simp [fib_k, bind, pure]
            simp at hn
            induction n with
            |   zero => simp [fib, fib_k, pure]
            |   succ n hn' =>
                    have := @hn (fun x₁ x₂ => foo (x₁ + fib n) (x₂))
                    sorry
                -- myf x₁ x₂ := foo (x₁ + fib (n)) (x₂ + x₁)

theorem fib_and_fib {m : Nat} {foo : Nat → Nat} : (fib_k m foo) = foo (fib m) := by
    induction m generalizing foo with
    |   zero => simp [fib_k, fib, pure]
    |   succ n hn =>
            cases n with
            |   zero =>
                    simp [fib_k, fib, pure]
            |   succ n =>
                    have := @hn (fun v => foo (fib n + v))
                    have t₂ : fib n + fib (n + 1) = fib (n + 1 + 1) := by
                        simp [fib]
                        grind
                    rw [t₂] at this
                    rw [← this]
                    simp [fib_k, pure, bind]

                    sorry

theorem fib_eq_fib : ∀ n, fib n = runCont (fib_k n) (fun v => v) := by
    intro n
    simp [runCont]
    induction n with
    |   zero =>
            simp [fib, fib_k, pure]
    |   succ n hn =>
            induction n with
            |   zero => simp [fib, fib_k, pure]
            |   succ n hn' =>
                    simp [fib, fib_k, pure, bind]

                    sorry

end MonadicCont
