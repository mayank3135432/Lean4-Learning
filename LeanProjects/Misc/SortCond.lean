-- A custom structure for total orders, using only Lean 4 Core
class TotalOrder (α : Type u) extends LE α where
  /-- The relation must be reflexive -/
  le_refl (a : α) : a ≤ a
  /-- The relation must be transitive -/
  le_trans {a b c : α} : a ≤ b → b ≤ c → a ≤ c
  /-- The relation must be antisymmetric -/
  le_antisymm {a b : α} : a ≤ b → b ≤ a → a = b
  /-- The total order axiom: every pair of elements is comparable -/
  le_total (a b : α) : a ≤ b ∨ b ≤ a
  /-- The relation must be decidable (computable) -/
  decidableLE : DecidableRel (· ≤ · : α → α → Prop)

-- Register the decidability instance so `if a ≤ b then ...` compiles smoothly
attribute [instance] TotalOrder.decidableLE


inductive isSorted [TotalOrder α] : List α → Prop where
  | empty : isSorted []
  | step (a : α) (la : List α) (hla : isSorted la) (h : ∀ x ∈ la, a ≤ x) : isSorted (a :: la)

def isSorted' [TotalOrder α] : List α → Prop := fun l =>
  match l with
    | [] => True
    | a :: as => (isSorted' as) ∧ (∀ x ∈ as, a ≤ x)

def isSorted'' [TotalOrder α] : List α → Prop := fun l =>
  ∀ i j, (hij : i ≤ j) → (hlen : j < l.length) → l[i] ≤ l[j]'(by exact hlen)


theorem hSorts₁ [TotalOrder α] : ∀ l : List α, isSorted l ↔ isSorted' l := by
  intro l
  induction l with
    | nil =>
      constructor
      · simp [isSorted']
      · exact fun _ => isSorted.empty
    | cons a as ih =>
      constructor
      · intro h
        cases h
        rename_i hla h
        unfold isSorted'
        exact ⟨ih.mp hla, h⟩
      · unfold isSorted'
        rintro ⟨his, hfo⟩
        exact isSorted.step a as (ih.mpr his) hfo

theorem hSorts₂ [TotalOrder α] : ∀ l : List α, isSorted l ↔ isSorted'' l := by
  intro l
  induction l with
    | nil =>
      simp [isSorted'']
      exact isSorted.empty
    | cons a as ih =>
      constructor
      · intro hso
        unfold isSorted''
        intro i j hij hlen
        sorry

      sorry
