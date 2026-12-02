theorem helper_lemma (p : Prop) : ¬¬(p ∨ ¬p) := by
    intro h₁
    have hnp : ¬p := by
        intro hn
        have : p ∨ ¬ p := Or.inl hn
        exact h₁ this
    apply h₁
    apply Or.inr
    exact hnp

def dne : Prop := ∀ q : Prop, ¬¬q → q
def pierce : Prop := ∀ p q : Prop, ((p → q) → p) → p
def lem : Prop := ∀ p : Prop, p ∨ ¬p

theorem dne_implies_lem : dne → lem :=
    fun hdn p ↦ hdn (p ∨ ¬ p) (helper_lemma p)

theorem lem_implies_dne : lem → dne :=
    fun llm q hnnq => Or.resolve_right (llm q) hnnq

theorem inv_dne : ∀ p : Prop, p → ¬¬p := fun _p hp hnp => hnp hp

theorem dne_iff (hdne : dne) : ∀ P : Prop, ¬¬P ↔ P := by
    intro P
    constructor
    · exact hdne P
    · clear hdne
      intro hp hnp
      exact hnp hp --- How to extract this proof out given that it does not depend on hdne ?

theorem dne_implies_IMPLIES_OR (hdne : dne) : ∀ p q : Prop, p → q ↔ ¬ p ∨ q := by
    intro P Q
    constructor
    intro hPQ
    apply hdne
    intro h
    rw [not_or] at h
    exact h.right (hPQ (hdne P h.left))
    intro h hP
    have hnnP : ¬¬P := fun hnP => hnP hP
    exact Or.resolve_right (id (Or.symm h)) hnnP


#print axioms dne_implies_IMPLIES_OR
#print dne_implies_IMPLIES_OR



theorem dne_implies_pierce (hdne : dne) : pierce := by
    intro P Q h
    have dp := hdne P
    apply dp
    intro hnP
    rw [dne_implies_IMPLIES_OR hdne (P → Q) (P)] at h
    rw [dne_implies_IMPLIES_OR hdne P Q] at h
    simp only [not_or] at h
    rw [dne_iff hdne] at h
    rw [and_or_right] at h
    exact hnP (Or.elim h.left (fun a ↦ a) fun a ↦ a)

theorem pierce_implies_dne (pierce : ∀ p q : Prop, ((p → q) → p) → p) : ∀ q : Prop, ¬¬q → q := by
    intro r hnnr
    have h₃ := (fun q p => pierce p q) False r
    exact h₃ (fun u => (False.elim) (hnnr u))

#print axioms pierce_implies_dne


theorem weird_lemma (p : Prop) : ¬¬¬p → ¬p := by
  intro hnnnp hp
  have hnnp_implies_p := inv_dne p
  exact hnnnp (hnnp_implies_p hp)
