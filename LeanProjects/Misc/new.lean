theorem dne_implies_lem' (dnn : ∀ q : Prop, ¬¬q → q) : (∀ p : Prop, p ∨ ¬p) := by
    intro A
    have dnlem : ¬(A ∨ ¬A) → False:= by
        intro h₁
        have hnp : ¬A := by
            intro hn
            have : A ∨ ¬ A := Or.inl hn
            exact h₁ this
        apply h₁
        apply Or.inr
        exact hnp
    rw [imp_false] at dnlem
    have := dnn (A ∨ ¬A)
    have := this dnlem
    exact this
