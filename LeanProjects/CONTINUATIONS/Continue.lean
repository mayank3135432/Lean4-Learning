--set_option trace.compiler.ir.result true


namespace basic_cont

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
end basic_cont

namespace ADT_Cont
inductive Cont (α : Type) : Type where
|   TopK : Cont α
|   CloK : (α → α) → Cont α → Cont α


def fact : Nat → Nat :=
    fun n => match n with
    |   0 => 1
    |   m + 1 => n * fact m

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


namespace examples

#check Classical.em
def ex1 : Cont r Nat := callCC (β := Unit) fun _exit => pure 5
#eval runCont ex1 (fun v => v + 1)      -- 6

def ex2 : Cont r Nat := callCC (β := Nat) fun exit => do
    let x ← exit 10
    pure (x + 1000)
#eval runCont ex2 (fun v => v + 1)      -- 11

def safeDiv (a b : Nat) : Cont r Nat := callCC (β := Unit) fun exit => do
    if b = 0 then exit 0
    pure (a / b)
#eval runCont (safeDiv 10 2) id         -- 5
#eval runCont (safeDiv 10 0) id         -- 0

def prodAux (exit : Nat → Cont r Nat) : List Nat → Cont r Nat
|   [] => pure 1
|   0 :: _ => exit 0
|   x :: xs => do
        let p ← prodAux exit xs
        pure (x * p)

def prod (xs : List Nat) : Cont r Nat := callCC fun exit => prodAux exit xs
#eval runCont (prod [2, 3, 4]) id       -- 24
#eval runCont (prod [2, 0, 4]) id       -- 0

def ex5 : Cont r Nat := do
    let v ← callCC (β := Nat) fun exit => do
        let _ ← exit 10
        pure 999
    pure (v * 2)
#eval runCont ex5 id                    -- 20
end examples


def fact (n : Nat) : Nat := match n with
|   0 => 1
|   m + 1 => n * fact m

def fact_k (n : Nat) : Cont Nat Nat := match n with
|   0 => pure 1
|   m + 1 => do
        let res ← fact_k m
        pure (n * res)

#check @callCC Nat Nat Nat (fun _ => (pure 1))
--#eval runCont (@callCC Nat Nat Nat (fun k => )) (fun v => v)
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
#eval (fib_k 6)
    (fun v => v)
#eval (fib_k 6) (fun v => 2*v)
-- fun x ↦ fib_k (n + 1) fun x_1 ↦ x + x_1
#eval fib 8
#eval (fib_k 6) (fun x ↦ fib_k (6 + 1) fun x_1 ↦ x + x_1)
def foo : Nat → Nat → Nat := fun x y => x * y
#eval (fun x ↦ fib_k (6 + 1) fun x_1 ↦ (foo x x_1)) (fib 6)
#eval (fib_k 6) (fun x ↦ fib_k (6 + 1) fun x_1 ↦ (foo x x_1))

theorem fib_and_fib {m : Nat} : ∀ foo : Nat → Nat, (fib_k m foo) = foo (fib m) := by
    fun_induction fib m with
    |   case1 => intro foo; rfl
    |   case2 => intro foo; rfl
    |   case3 n ih₁ ih₂ =>
            intro foo
            simp only [fib_k, bind, pure]
            rw [ih₂, ih₁, Nat.add_comm]

theorem fib_eq_fib : ∀ n, fib n = runCont (fib_k n) (fun v => v) := by
    intro n
    simp only [runCont]
    rw [fib_and_fib]


end MonadicCont
