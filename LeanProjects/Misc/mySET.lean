def Set (α : Type u) := α → Prop

@[grind, simp]
instance Set.Membership : Membership α (Set α) := ⟨fun S a => S a⟩

def Set.isFin (S : Set α) : Prop := ∃ l : List α, ∀ a : α, a ∈ S ↔ a ∈ l

def Set.Union : Set α → Set α → Set α := fun S₁ S₂ => fun a => a ∈ S₁ ∨ a ∈ S₂
def Set.Intersect : Set α → Set α → Set α := fun S₁ S₂ => fun a => a ∈ S₁ ∧ a ∈ S₂
def Set.SET_SubsetOf : Set α → Set α → Set α := fun S₁ S₂ => fun a => a ∈ S₁ → a ∈ S₂
def Set.SubsetOf : Set α → Set α → Prop := fun S₁ S₂ => ∀ a, a ∈ S₁ → a ∈ S₂
def Set.Eq : Set α → Set α → Set α := fun S₁ S₂ => fun a => a ∈ S₁ ↔ a ∈ S₂

theorem finset_union_fin (S₁ : Set α) (hS₁ : S₁.isFin) (S₂ : Set α) (hS₂ : S₂.isFin) :(S₁.Union S₂).isFin := by
  unfold Set.isFin
  rcases hS₁ with ⟨l₁, hl₁⟩
  rcases hS₂ with ⟨l₂, hl₂⟩
  refine ⟨l₁++l₂, ?_⟩
  intro x
  constructor
  · unfold Set.Union
    intro h
    cases h
    · rename_i h
      have t₁ := (hl₁ x).mp h
      simp [t₁]
    · rename_i h
      have t₂ := (hl₂ x).mp h
      simp [t₂]
  · unfold Set.Union
    intro hl
    simp at hl
    cases hl
    · rename_i hl
      have ht₁ := (hl₁ x).mpr hl
      simp [*]
      exact Or.inl hl
    · rename_i hl
      have ht₁ := (hl₂ x).mpr hl
      apply Or.inr
      exact ht₁

#eval (List.range 10)
def lessten : Set Nat := fun n => n < 10
example : lessten.isFin := by
  unfold lessten
  unfold Set.isFin
  refine ⟨List.range 10, ?_⟩
  intro n
  constructor
  · intro h
    simp
    exact h
  · simp
    intro h
    exact h
#check List.le_max_of_mem
def natset : Set Nat := fun _ ↦ True
theorem nat_not_finite : ¬ natset.isFin := by
  unfold Set.isFin
  rintro ⟨li, hli⟩
  have linn : li ≠ [] := by
    have := (hli 0).mp (by exact trivial)
    grind
  let M := li.max linn
  have := li.le_max_of_mem ((hli (M + 1)).mp (trivial))
  simp [M] at this
  exact Nat.lt_irrefl _ this

theorem finsubset (hS : S.isFin) : ∀ A : Set α, A.SubsetOf S → A.isFin := by
  simp [Set.SubsetOf]
  intro A hAS
  rcases hS with ⟨lis, hlis⟩
  --let mis := lis.filter (fun a => decide a ∈ A)
  sorry

/- theorem finset_union_fin' (S₁ : Set α) (S₂ : Set α) (hS : (S₁.Union S₂).isFin) : S₁.isFin := by
  simp [Set.isFin]
  simp [Set.isFin] at hS
  rcases hS with ⟨lis, hlis⟩
   -/



theorem infinset_union_fin (S₁ : Set α) (hS₁ : ¬ S₁.isFin) (S₂ : Set α) (hS₂ : S₂.isFin) : ¬ (S₁.Union S₂).isFin := by

  sorry
