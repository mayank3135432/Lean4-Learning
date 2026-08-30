set_option trace.grind true
theorem stuff (p : Prop) : ¬¬(p ∨ ¬p) := by
    intro h₁
    have hnp : ¬p := by
        intro hn
        have : p ∨ ¬ p := Or.inl hn
        exact h₁ this
    apply h₁
    apply Or.inr
    exact hnp

theorem dne_implies_lem : (∀ q : Prop, ¬¬q → q) → (∀ p : Prop, p ∨ ¬p) :=
    fun dn p ↦ dn (p ∨ ¬ p) (stuff p)

theorem lem_implies_dne : (∀ p : Prop, p ∨ ¬p) → (∀ q : Prop, ¬¬q → q) :=
    fun llm q hnnq => Or.resolve_right (llm q) hnnq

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


example : ∀ n : Nat, 0 ≤ n := by
    intro n
    apply Nat.zero_le

example : ∀ n : Nat, 0 ≤ n :=
    fun n => n.zero_le


def Forall.Elim' (h : α → β) (y : α) : β := h y
theorem Forall.Elim (P : α → Prop) (h : ∀ x, P x) (y : α) : P y := h y

--def f∀wd := 4
#check Exists.intro
--#eval Exists.intro
#check Exists.elim
