theorem modus_tollens {P Q : Prop} (hpq : P → Q) (hnq : ¬Q) : ¬ P :=
    fun hp => absurd (hpq hp) hnq


    /- intro hp
    exact absurd (hpq hp) hnq -/


set_option trace.grind true
theorem modus_tollens' {P Q : Prop} (hpq : ¬P → ¬Q) (hnq : ¬¬ Q) : P := by
    have := modus_tollens hpq hnq
    simp only [Classical.not_not] at this
    exact this

theorem yoo (A : Prop) : A ∨ ¬A := by
    sorry
