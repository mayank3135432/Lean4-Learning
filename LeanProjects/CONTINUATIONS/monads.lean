-- 1. Define the Continuation Monad wrapper
def Cont (r α : Type) : Type := (α → r) → r

-- 2. Define how to execute it
def runCont (c : Cont r α) (k : α → r) : r := c k

-- 3. Make it a Monad so we can use Lean 4's `do` notation
instance : Monad (Cont r) where
    pure x := fun k => k x
    bind c f := fun k => c (fun x => f x k)

-- 4. Implement callCC (Call with Current Continuation)
def callCC {r α β : Type} (f : (α → Cont r β) → Cont r α) : Cont r α :=
    fun k => f (fun x => fun _ => k x) k
