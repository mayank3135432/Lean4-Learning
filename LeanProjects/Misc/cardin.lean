import Mathlib
import Hammer

def EqCard (α : Type) (β : Type) := α ≃ β
def EvenNat := {n : ℕ // 2 ∣ n}

def foo : ℕ ≃ EvenNat := {
    toFun := fun n => ⟨2*n , by simp⟩
    invFun := fun n => n.val / 2
    left_inv := by grind
    right_inv := by
        unfold Function.RightInverse
        unfold Function.LeftInverse
        dsimp
        intro n
        rcases n with ⟨n, hn⟩
        rcases hn with ⟨k, rfl⟩
        grind
}
