import Mathlib

@[grind, simp]
def h_l (a : List ℕ) : List ℕ :=
  a.take ((a.length + 1) / 2)
@[grind, simp]
def h_r (a : List ℕ) : List ℕ :=
  a.drop ((a.length + 1) / 2)

theorem halfMem2 (l : List ℕ) : ∀ x ∈ l, x ∈ (h_l l) ∨ x ∈ (h_r l) := by
  intro x hx
  by_contra
  simp at this
  have h : l.idxOf x < l.length := by
    grind
  rw [←List.idxOf_eq_length_iff] at this
  simp at this
  sorry
