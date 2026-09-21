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

def fib (n : Nat) : Nat := match n with
|   0 => 0
|   1 => 1
|   n + 2 => fib (n + 1) + fib n

-- yesh this does not work
def fib_k_BAD (n : Nat) (k : Cont Nat) : Nat :=
    match n with
    |   0 => apply_k k 0
    |   1 => apply_k k 1
    |   n + 2 => fib_k_BAD (n + 1) (Cont.CloK (fun v => fib_k_BAD n (Cont.CloK (fun w => v + w) k)) k)
#eval fib 7
#eval fib_k_BAD 4 Cont.TopK

-- neither does this
def fib_k (n : Nat) (k : Cont Nat) : Nat :=
    match n with
    |   0 => apply_k k 0
    |   1 => apply_k k 1
    |   n + 2 => fib_k (n + 1) (Cont.CloK (fun v => fib_k n (Cont.CloK (fun w => v + w) k)) k)

#eval fib 4
#eval fib_k 4 .TopK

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

theorem helper : (m + 2) * (fact_k m >>= fun res ↦ pure ((m + 1) * res)) (fun v ↦ v)
    = (fact_k (m + 1) >>= fun res ↦ pure ((m + 2) * res)) (fun v ↦ v) := by
    simp [fact_k, pure, bind]
    induction m with
    |   zero =>
            simp [fact_k, pure] -- wtf
    |   succ n hn =>
            simp [fact_k, pure, bind]

            sorry
theorem lem : (m + 1) * fact m = fact_k m fun x ↦ (m + 1) * x := by
    induction m with
    |   zero =>
            simp [fact, fact_k, pure]
    |   succ n hn =>
            simp [fact, fact_k, bind, pure, hn]

            sorry

theorem lemm {m : Nat} {foo : Nat → Nat} : (m + 1) * (fact_k m foo) = fact_k m fun x ↦ (m + 1) * (foo x) := by
    induction m generalizing foo with
    |   zero =>
            simp [fact_k, pure]
    |   succ n hn =>
            --simp [fact_k, bind, pure] at hn
            simp [fact_k, bind, pure]


            --generalize

            sorry

--theorem helper : better_fact n k = apply_k k (fact n) := by
theorem fact_and_fact {m : Nat} {foo : Nat → Nat} : (fact_k m foo) = foo (fact m) := by
    induction m generalizing foo with
    |   zero =>
            simp [fact_k, pure, fact]
    |   succ n hn =>
            simp only [fact_k, bind, pure, fact]
            rw [@hn (fun v ↦ foo ((n + 1) * v))]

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

end MonadicCont
