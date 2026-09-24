/-
# Sets, from scratch

A set of elements of `α` is a predicate on `α`.  We build the usual Boolean algebra of
sets, images, preimages and indexed unions/intersections, with the standard lemmas.
-/

namespace RealAnalysis

/-- A set of elements of `α`, represented by its membership predicate. -/
def Set (α : Type) : Type := α → Prop

namespace Set
variable {α β γ ι : Type}

/-- The set `{x | p x}`. -/
def setOf (p : α → Prop) : Set α := p

instance : Membership α (Set α) := ⟨fun s a => s a⟩

/-- Set-builder notation `{x | p x}` and `{x : α | p x}`. -/
syntax "{" ident " | " term "}" : term
syntax "{" ident " : " term " | " term "}" : term
macro_rules
  | `({ $x:ident | $p }) => `(Set.setOf fun $x => $p)
  | `({ $x:ident : $t | $p }) => `(Set.setOf fun ($x : $t) => $p)

@[simp] theorem mem_setOf {p : α → Prop} {a : α} : a ∈ setOf p ↔ p a := Iff.rfl

theorem ext {s t : Set α} (h : ∀ x, x ∈ s ↔ x ∈ t) : s = t :=
  funext fun x => propext (h x)

/-! ### Basic operations -/

def univ : Set α := fun _ => True
instance : EmptyCollection (Set α) := ⟨fun _ => False⟩
def union (s t : Set α) : Set α := fun x => x ∈ s ∨ x ∈ t
def inter (s t : Set α) : Set α := fun x => x ∈ s ∧ x ∈ t
def diff (s t : Set α) : Set α := fun x => x ∈ s ∧ x ∉ t
def compl (s : Set α) : Set α := fun x => x ∉ s
def Subset (s t : Set α) : Prop := ∀ x, x ∈ s → x ∈ t

instance : Union (Set α) := ⟨union⟩
instance : Inter (Set α) := ⟨inter⟩
instance : SDiff (Set α) := ⟨diff⟩
instance : HasSubset (Set α) := ⟨Subset⟩
instance : Singleton α (Set α) := ⟨fun a => fun x => x = a⟩
instance : Insert α (Set α) := ⟨fun a s => fun x => x = a ∨ x ∈ s⟩

/-- Complement `sᶜ`. -/
postfix:max "ᶜ" => Set.compl

/-- Image of a set under a function. -/
def image (f : α → β) (s : Set α) : Set β := fun y => ∃ x, x ∈ s ∧ f x = y
/-- Preimage of a set under a function. -/
def preimage (f : α → β) (t : Set β) : Set α := fun x => f x ∈ t
/-- Indexed union `⋃ i, U i`. -/
def iUnion (U : ι → Set α) : Set α := fun x => ∃ i, x ∈ U i
/-- Indexed intersection `⋂ i, U i`. -/
def iInter (U : ι → Set α) : Set α := fun x => ∀ i, x ∈ U i
/-- A set is nonempty. -/
def Nonempty (s : Set α) : Prop := ∃ x, x ∈ s
/-- Two sets are disjoint. -/
def Disjoint (s t : Set α) : Prop := ∀ x, x ∈ s → x ∈ t → False

/-! ### Membership lemmas -/

@[simp] theorem mem_univ (a : α) : a ∈ (univ : Set α) := trivial
@[simp] theorem not_mem_empty (a : α) : a ∉ (∅ : Set α) := fun h => h
@[simp] theorem mem_union {s t : Set α} {a : α} : a ∈ s ∪ t ↔ a ∈ s ∨ a ∈ t := Iff.rfl
@[simp] theorem mem_inter {s t : Set α} {a : α} : a ∈ s ∩ t ↔ a ∈ s ∧ a ∈ t := Iff.rfl
@[simp] theorem mem_diff {s t : Set α} {a : α} : a ∈ s \ t ↔ a ∈ s ∧ a ∉ t := Iff.rfl
@[simp] theorem mem_compl {s : Set α} {a : α} : a ∈ sᶜ ↔ a ∉ s := Iff.rfl
@[simp] theorem mem_singleton {a b : α} : a ∈ ({b} : Set α) ↔ a = b := Iff.rfl
@[simp] theorem mem_insert {a b : α} {s : Set α} : a ∈ insert b s ↔ a = b ∨ a ∈ s := Iff.rfl
@[simp] theorem mem_image {f : α → β} {s : Set α} {y : β} :
    y ∈ image f s ↔ ∃ x, x ∈ s ∧ f x = y := Iff.rfl
@[simp] theorem mem_preimage {f : α → β} {t : Set β} {x : α} :
    x ∈ preimage f t ↔ f x ∈ t := Iff.rfl
@[simp] theorem mem_iUnion {U : ι → Set α} {x : α} : x ∈ iUnion U ↔ ∃ i, x ∈ U i := Iff.rfl
@[simp] theorem mem_iInter {U : ι → Set α} {x : α} : x ∈ iInter U ↔ ∀ i, x ∈ U i := Iff.rfl

theorem subset_def {s t : Set α} : s ⊆ t ↔ ∀ x, x ∈ s → x ∈ t := Iff.rfl

theorem mem_of_subset {s t : Set α} (h : s ⊆ t) {x : α} (hx : x ∈ s) : x ∈ t := h x hx

/-! ### Subsets -/

theorem Subset.refl (s : Set α) : s ⊆ s := fun _ h => h

theorem Subset.trans {s t u : Set α} (h₁ : s ⊆ t) (h₂ : t ⊆ u) : s ⊆ u :=
  fun x hx => h₂ x (h₁ x hx)

theorem Subset.antisymm {s t : Set α} (h₁ : s ⊆ t) (h₂ : t ⊆ s) : s = t :=
  ext fun x => ⟨h₁ x, h₂ x⟩

theorem empty_subset (s : Set α) : ∅ ⊆ s := fun _ h => False.elim h
theorem subset_univ (s : Set α) : s ⊆ univ := fun _ _ => trivial
theorem subset_union_left (s t : Set α) : s ⊆ s ∪ t := fun _ h => Or.inl h
theorem subset_union_right (s t : Set α) : t ⊆ s ∪ t := fun _ h => Or.inr h
theorem inter_subset_left (s t : Set α) : s ∩ t ⊆ s := fun _ h => h.1
theorem inter_subset_right (s t : Set α) : s ∩ t ⊆ t := fun _ h => h.2
theorem diff_subset (s t : Set α) : s \ t ⊆ s := fun _ h => h.1

theorem union_subset {s t u : Set α} (h₁ : s ⊆ u) (h₂ : t ⊆ u) : s ∪ t ⊆ u :=
  fun x hx => hx.elim (h₁ x) (h₂ x)

theorem subset_inter {s t u : Set α} (h₁ : u ⊆ s) (h₂ : u ⊆ t) : u ⊆ s ∩ t :=
  fun x hx => ⟨h₁ x hx, h₂ x hx⟩

theorem subset_iUnion (U : ι → Set α) (i : ι) : U i ⊆ iUnion U := fun _ h => ⟨i, h⟩

theorem iInter_subset (U : ι → Set α) (i : ι) : iInter U ⊆ U i := fun _ h => h i

theorem eq_empty_iff {s : Set α} : s = ∅ ↔ ∀ x, x ∉ s :=
  ⟨fun h x hx => by rw [h] at hx; exact hx, fun h => ext fun x => ⟨fun hx => h x hx, False.elim⟩⟩

theorem nonempty_iff_ne_empty {s : Set α} : Nonempty s ↔ s ≠ ∅ := by
  constructor
  · rintro ⟨x, hx⟩ h; rw [h] at hx; exact hx
  · intro h
    refine Classical.byContradiction fun hne => h (eq_empty_iff.mpr fun x hx => hne ⟨x, hx⟩)

/-! ### Algebra of sets -/

theorem union_comm (s t : Set α) : s ∪ t = t ∪ s := ext fun _ => Or.comm
theorem inter_comm (s t : Set α) : s ∩ t = t ∩ s := ext fun _ => And.comm
theorem union_assoc (s t u : Set α) : s ∪ t ∪ u = s ∪ (t ∪ u) := ext fun _ => or_assoc
theorem inter_assoc (s t u : Set α) : s ∩ t ∩ u = s ∩ (t ∩ u) := ext fun _ => and_assoc
theorem union_self (s : Set α) : s ∪ s = s := ext fun _ => or_self_iff
theorem inter_self (s : Set α) : s ∩ s = s := ext fun _ => and_self_iff
theorem union_empty (s : Set α) : s ∪ ∅ = s := ext fun _ => ⟨fun h => h.elim id False.elim, Or.inl⟩
theorem inter_univ (s : Set α) : s ∩ univ = s := ext fun _ => ⟨And.left, fun h => ⟨h, trivial⟩⟩

theorem inter_union_distrib (s t u : Set α) : s ∩ (t ∪ u) = (s ∩ t) ∪ (s ∩ u) :=
  ext fun _ => and_or_left

theorem union_inter_distrib (s t u : Set α) : s ∪ (t ∩ u) = (s ∪ t) ∩ (s ∪ u) :=
  ext fun _ => or_and_left

theorem compl_compl (s : Set α) : sᶜᶜ = s :=
  ext fun _ => ⟨fun h => Classical.byContradiction h, fun h h' => h' h⟩

/-- De Morgan. -/
theorem compl_union (s t : Set α) : (s ∪ t)ᶜ = sᶜ ∩ tᶜ :=
  ext fun _ => not_or

/-- De Morgan. -/
theorem compl_inter (s t : Set α) : (s ∩ t)ᶜ = sᶜ ∪ tᶜ :=
  ext fun _ => ⟨fun h => Classical.byCases (fun hs : _ => Or.inr fun ht => h ⟨hs, ht⟩) Or.inl,
    fun h ⟨hs, ht⟩ => h.elim (· hs) (· ht)⟩

/-- De Morgan for indexed families. -/
theorem compl_iUnion (U : ι → Set α) : (iUnion U)ᶜ = iInter fun i => (U i)ᶜ :=
  ext fun _ => ⟨fun h i hi => h ⟨i, hi⟩, fun h ⟨i, hi⟩ => h i hi⟩

/-- De Morgan for indexed families. -/
theorem compl_iInter (U : ι → Set α) : (iInter U)ᶜ = iUnion fun i => (U i)ᶜ := by
  apply ext; intro x
  constructor
  · intro h
    exact Classical.byContradiction fun h' => h fun i =>
      Classical.byContradiction fun hi => h' ⟨i, hi⟩
  · rintro ⟨i, hi⟩ h; exact hi (h i)

theorem diff_eq (s t : Set α) : s \ t = s ∩ tᶜ := rfl

theorem compl_subset_compl {s t : Set α} : sᶜ ⊆ tᶜ ↔ t ⊆ s := by
  constructor
  · intro h x hx
    exact Classical.byContradiction fun hs => h x hs hx
  · intro h x hx ht; exact hx (h x ht)

theorem subset_compl_iff_disjoint {s t : Set α} : s ⊆ tᶜ ↔ Disjoint s t :=
  ⟨fun h x hs ht => h x hs ht, fun h x hs ht => h x hs ht⟩

/-! ### Images and preimages -/

theorem image_subset (f : α → β) {s t : Set α} (h : s ⊆ t) : image f s ⊆ image f t :=
  fun _ ⟨x, hx, e⟩ => ⟨x, h x hx, e⟩

theorem mem_image_of_mem (f : α → β) {s : Set α} {x : α} (h : x ∈ s) : f x ∈ image f s :=
  ⟨x, h, rfl⟩

theorem image_union (f : α → β) (s t : Set α) : image f (s ∪ t) = image f s ∪ image f t := by
  apply ext; intro y
  constructor
  · rintro ⟨x, hx | hx, rfl⟩
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr ⟨x, hx, rfl⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨x, Or.inl hx, rfl⟩
    · exact ⟨x, Or.inr hx, rfl⟩

theorem image_comp (f : α → β) (g : β → γ) (s : Set α) :
    image (fun x => g (f x)) s = image g (image f s) := by
  apply ext; intro z
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨f x, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩

theorem preimage_union (f : α → β) (s t : Set β) :
    preimage f (s ∪ t) = preimage f s ∪ preimage f t := rfl
theorem preimage_inter (f : α → β) (s t : Set β) :
    preimage f (s ∩ t) = preimage f s ∩ preimage f t := rfl
theorem preimage_compl (f : α → β) (s : Set β) : preimage f sᶜ = (preimage f s)ᶜ := rfl

theorem image_preimage_subset (f : α → β) (t : Set β) : image f (preimage f t) ⊆ t :=
  fun _ ⟨_, hx, e⟩ => e ▸ hx

theorem subset_preimage_image (f : α → β) (s : Set α) : s ⊆ preimage f (image f s) :=
  fun x hx => ⟨x, hx, rfl⟩

theorem image_subset_iff {f : α → β} {s : Set α} {t : Set β} :
    image f s ⊆ t ↔ s ⊆ preimage f t :=
  ⟨fun h x hx => h _ ⟨x, hx, rfl⟩, fun h _ ⟨x, hx, e⟩ => e ▸ h x hx⟩

end Set
end RealAnalysis
