import Mathlib

--#check Embedding
#check (· ↪ ·)
def limit {α : Set ℝ} (f : {x // x ∈ α} → ℝ) (a : {x // x ∈ α}) (L : ℝ) : Prop :=
    ∀ ε > 0, ∃ δ > 0, ∀ x : {x // x ∈ α}, |x.val - a| < δ → |f x - L| < ε

#check limit
--#eval limit (fun (x : {x // x ∈ }) => x*x )
