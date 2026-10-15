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


theorem ff : ¬(p ∨ q) ↔ ¬p ∧ ¬q := not_or
#print axioms ff
#print axioms Classical.not_not

example (p q : Prop) : (p ∨ q) → ¬p → q :=
    fun a a_1 ↦ Or.resolve_right (id (Or.symm a)) a_1

theorem dne_iff (dne : ∀ q : Prop, ¬¬q → q) : ∀ P : Prop, ¬¬P ↔ P := by
    intro P
    constructor
    exact dne P
    intro hP
    intro hnP
    exact hnP hP

theorem dne_implies_IMPLIES_OR (dne : ∀ q : Prop, ¬¬q → q) : ∀ p q : Prop, p → q ↔ ¬ p ∨ q := by
    intro P Q
    constructor
    intro hPQ
    apply dne
    intro h
    rw [not_or] at h
    exact h.right (hPQ (dne P h.left))
    intro h hP
    have hnnP : ¬¬P := fun hnP => hnP hP
    exact Or.resolve_right (id (Or.symm h)) hnnP


#print axioms dne_implies_IMPLIES_OR
#print dne_implies_IMPLIES_OR
#check Classical.byCases
#check Classical.not_not
#check Or.elim
--theorem classical_

theorem dne_implies_pierce (dne : ∀ q : Prop, ¬¬q → q) : ∀ p q : Prop, ((p → q) → p) → p := by
    intro P Q h
    have dp := dne P
    apply dp
    intro hnP
    rw [dne_implies_IMPLIES_OR dne (P → Q) (P)] at h
    rw [dne_implies_IMPLIES_OR dne P Q] at h
    simp only [not_or] at h
    rw [dne_iff dne] at h
    rw [and_or_right] at h
    exact hnP (Or.elim h.left (fun a ↦ a) fun a ↦ a)

#print axioms dne_implies_pierce

example (P Q R : Prop) : (P ∧ Q) ∨ R ↔ (P ∨ R) ∧ (Q ∨ R) := by
    exact and_or_right

example (P : Prop) : P ∨ P → P := by
    exact fun a ↦ Or.elim a (fun a ↦ a) fun a ↦ a

theorem pierce_implies_dne (pierce : ∀ p q : Prop, ((p → q) → p) → p) : ∀ q : Prop, ¬¬q → q := by
    intro r hnnr
    have h₃ := (fun q p => pierce p q) False r
    exact h₃ (fun u => (False.elim) (hnnr u))

#check False.elim
example : (p → q) → (q → r) → (p → r) := by
    intro hpq hqr
    exact fun a ↦ Forall.Elim' hqr (hpq a)
--example : ¬ (¬ p → p) := by grind


theorem ligma (pierce : ∀ p q : Prop, ((p → q) → p) → p) : ∀ q : Prop, ¬¬q → q := by
    grind
#print axioms ligma
#print ligma

--#check Lean.Grind.AC
