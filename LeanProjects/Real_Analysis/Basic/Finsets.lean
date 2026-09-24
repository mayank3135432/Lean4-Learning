import LeanProjects.Real_Analysis.Basic.Sets
import LeanProjects.Real_Analysis.Algebra.OrderedField

/-
# Finite sets, from scratch

A set is *finite* if some list enumerates it.  A `Finset α` is a set packaged with a
proof that it is finite, so two finsets with the same elements are equal (unlike raw
lists).  The cardinality of a finset is the length of any duplicate-free enumeration;
we prove this does not depend on the enumeration chosen.

Main results: cardinality of `insert`, `∪`, images, subsets, `range n`; an induction
principle for finsets; the pigeonhole principle; finite sets of numbers are bounded.
-/

namespace RealAnalysis

/-! ### Duplicate-free lists -/

namespace ListAux
variable {α β : Type}

/-- A list without repetitions. -/
def NoDup : List α → Prop
  | [] => True
  | a :: l => a ∉ l ∧ NoDup l

open Classical in
/-- Remove all occurrences of `a`. -/
noncomputable def remove (a : α) : List α → List α
  | [] => []
  | b :: l => if b = a then remove a l else b :: remove a l

open Classical in
/-- Remove duplicates. -/
noncomputable def dedup : List α → List α
  | [] => []
  | a :: l => if a ∈ l then dedup l else a :: dedup l

theorem mem_remove {a b : α} : ∀ {l : List α}, b ∈ remove a l ↔ b ∈ l ∧ b ≠ a
  | [] => by simp [remove]
  | c :: l => by
    unfold remove
    by_cases h : c = a
    · rw [if_pos h, mem_remove, List.mem_cons]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd (h1.trans h) h2
        · exact ⟨h1, h2⟩
    · rw [if_neg h, List.mem_cons, List.mem_cons, mem_remove]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Or.inl rfl, h⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h2⟩

theorem length_remove_le (a : α) : ∀ l : List α, (remove a l).length ≤ l.length
  | [] => Nat.le_refl 0
  | c :: l => by
    unfold remove
    have := length_remove_le a l
    split <;> simp <;> omega

theorem length_remove_lt {a : α} : ∀ {l : List α}, a ∈ l → (remove a l).length < l.length
  | [], h => absurd h (List.not_mem_nil)
  | c :: l, h => by
    unfold remove
    split
    · have := length_remove_le a l; simp; omega
    · next hc =>
      have ha : a ∈ l := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hc
        · exact h
      have := length_remove_lt ha
      simp; omega

/-- A duplicate-free list contained in another list is not longer than it. -/
theorem length_le_of_subset : ∀ {l₁ l₂ : List α}, NoDup l₁ → (∀ x, x ∈ l₁ → x ∈ l₂) →
    l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l₁, l₂, hnd, hsub => by
    have hsub' : ∀ x, x ∈ l₁ → x ∈ remove a l₂ := fun x hx =>
      mem_remove.mpr ⟨hsub x (List.mem_cons_of_mem a hx), fun e => hnd.1 (e ▸ hx)⟩
    have h1 := length_le_of_subset hnd.2 hsub'
    have h2 := length_remove_lt (hsub a List.mem_cons_self)
    simp only [List.length_cons]; omega

theorem mem_dedup {a : α} : ∀ {l : List α}, a ∈ dedup l ↔ a ∈ l
  | [] => Iff.rfl
  | b :: l => by
    unfold dedup
    split
    · next h =>
      rw [mem_dedup, List.mem_cons]
      exact ⟨Or.inr, fun h' => h'.elim (fun e => e ▸ h) id⟩
    · rw [List.mem_cons, List.mem_cons, mem_dedup]

theorem nodup_dedup : ∀ l : List α, NoDup (dedup l)
  | [] => trivial
  | b :: l => by
    unfold dedup
    split
    · exact nodup_dedup l
    · next h => exact ⟨fun h' => h (mem_dedup.mp h'), nodup_dedup l⟩

theorem nodup_map {f : α → β} : ∀ {l : List α}, NoDup l →
    (∀ x, x ∈ l → ∀ y, y ∈ l → f x = f y → x = y) → NoDup (l.map f)
  | [], _, _ => trivial
  | a :: l, hnd, hinj => by
    refine ⟨fun h => ?_, nodup_map hnd.2 fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y
      (List.mem_cons_of_mem a hy)⟩
    obtain ⟨y, hy, e⟩ := List.mem_map.mp h
    have := hinj y (List.mem_cons_of_mem a hy) a List.mem_cons_self e
    exact hnd.1 (this ▸ hy)

theorem nodup_append : ∀ {l₁ l₂ : List α}, NoDup l₁ → NoDup l₂ →
    (∀ x, x ∈ l₁ → x ∈ l₂ → False) → NoDup (l₁ ++ l₂)
  | [], _, _, h₂, _ => h₂
  | a :: l₁, l₂, h₁, h₂, hd => by
    refine ⟨fun h => ?_, nodup_append h₁.2 h₂ fun x hx hx' => hd x (List.mem_cons_of_mem a hx) hx'⟩
    rcases List.mem_append.mp h with h | h
    · exact h₁.1 h
    · exact hd a List.mem_cons_self h

/-- `[n-1, …, 1, 0]`. -/
def natList : Nat → List Nat
  | 0 => []
  | n + 1 => n :: natList n

theorem mem_natList {k : Nat} : ∀ {n : Nat}, k ∈ natList n ↔ k < n
  | 0 => by simp [natList]
  | n + 1 => by rw [natList, List.mem_cons, mem_natList]; omega

theorem nodup_natList : ∀ n, NoDup (natList n)
  | 0 => trivial
  | n + 1 => ⟨fun h => Nat.lt_irrefl n (mem_natList.mp h), nodup_natList n⟩

theorem length_natList : ∀ n, (natList n).length = n
  | 0 => rfl
  | n + 1 => by rw [natList, List.length_cons, length_natList n]

end ListAux

open ListAux

/-- A set is finite if some list enumerates it. -/
def Set.Finite {α : Type} (s : Set α) : Prop := ∃ l : List α, ∀ x, x ∈ s ↔ x ∈ l

/-- Finite subsets of `α`. -/
def Finset (α : Type) : Type := {s : Set α // s.Finite}

namespace Finset
variable {α β : Type}

instance : Membership α (Finset α) := ⟨fun s a => a ∈ s.1⟩

/-- The underlying set. -/
def toSet (s : Finset α) : Set α := s.1

theorem mem_def {s : Finset α} {a : α} : a ∈ s ↔ a ∈ s.1 := Iff.rfl
@[simp] theorem mem_toSet {s : Finset α} {a : α} : a ∈ s.toSet ↔ a ∈ s := Iff.rfl

theorem ext {s t : Finset α} (h : ∀ x, x ∈ s ↔ x ∈ t) : s = t :=
  Subtype.ext (Set.ext h)

instance : HasSubset (Finset α) := ⟨fun s t => ∀ x, x ∈ s → x ∈ t⟩

theorem subset_def {s t : Finset α} : s ⊆ t ↔ ∀ x, x ∈ s → x ∈ t := Iff.rfl

/-- The finset enumerated by a list. -/
def ofList (l : List α) : Finset α := ⟨fun x => x ∈ l, l, fun _ => Iff.rfl⟩

@[simp] theorem mem_ofList {l : List α} {a : α} : a ∈ ofList l ↔ a ∈ l := Iff.rfl

/-- Every finset has a duplicate-free enumeration. -/
theorem exists_nodup (s : Finset α) : ∃ l : List α, NoDup l ∧ ∀ x, x ∈ s ↔ x ∈ l := by
  obtain ⟨l, hl⟩ := s.2
  exact ⟨dedup l, nodup_dedup l, fun x => (hl x).trans mem_dedup.symm⟩

/-- Cardinality: the length of a duplicate-free enumeration. -/
noncomputable def card (s : Finset α) : Nat := (Classical.choose s.exists_nodup).length

/-- The cardinality does not depend on the chosen enumeration. -/
theorem card_eq {s : Finset α} {l : List α} (hl : NoDup l) (h : ∀ x, x ∈ s ↔ x ∈ l) :
    card s = l.length := by
  have hc := Classical.choose_spec s.exists_nodup
  apply Nat.le_antisymm
  · exact length_le_of_subset hc.1 fun x hx => (h x).mp ((hc.2 x).mpr hx)
  · exact length_le_of_subset hl fun x hx => (hc.2 x).mp ((h x).mpr hx)

/-- If a (possibly repeating) list covers `s`, then `card s ≤` its length. -/
theorem card_le_length {s : Finset α} {l : List α} (h : ∀ x, x ∈ s → x ∈ l) :
    card s ≤ l.length := by
  have hc := Classical.choose_spec s.exists_nodup
  exact length_le_of_subset hc.1 fun x hx => h x ((hc.2 x).mpr hx)

/-! ### Constructions -/

instance : EmptyCollection (Finset α) := ⟨⟨∅, [], fun _ => ⟨False.elim, fun h => absurd h List.not_mem_nil⟩⟩⟩

@[simp] theorem not_mem_empty (a : α) : a ∉ (∅ : Finset α) := fun h => h

instance : Insert α (Finset α) :=
  ⟨fun a s => ⟨insert a s.1, by
    obtain ⟨l, hl⟩ := s.2
    exact ⟨a :: l, fun x => by rw [Set.mem_insert, List.mem_cons, hl]⟩⟩⟩

@[simp] theorem mem_insert {a b : α} {s : Finset α} : a ∈ insert b s ↔ a = b ∨ a ∈ s := Iff.rfl

instance : Singleton α (Finset α) := ⟨fun a => insert a ∅⟩

@[simp] theorem mem_singleton {a b : α} : a ∈ ({b} : Finset α) ↔ a = b :=
  ⟨fun h => h.elim id False.elim, Or.inl⟩

instance : Union (Finset α) :=
  ⟨fun s t => ⟨s.1 ∪ t.1, by
    obtain ⟨l₁, h₁⟩ := s.2
    obtain ⟨l₂, h₂⟩ := t.2
    exact ⟨l₁ ++ l₂, fun x => by rw [Set.mem_union, List.mem_append, h₁, h₂]⟩⟩⟩

@[simp] theorem mem_union {a : α} {s t : Finset α} : a ∈ s ∪ t ↔ a ∈ s ∨ a ∈ t := Iff.rfl

open Classical in
/-- The elements of `s` satisfying `p`. -/
noncomputable def filter (p : α → Prop) (s : Finset α) : Finset α :=
  ⟨fun x => x ∈ s ∧ p x, by
    obtain ⟨l, hl⟩ := s.2
    exact ⟨l.filter (fun x => decide (p x)), fun x => by
      rw [List.mem_filter, ← hl, decide_eq_true_iff]; exact Iff.rfl⟩⟩

@[simp] theorem mem_filter {p : α → Prop} {s : Finset α} {a : α} :
    a ∈ filter p s ↔ a ∈ s ∧ p a := Iff.rfl

noncomputable instance : Inter (Finset α) := ⟨fun s t => filter (· ∈ t) s⟩

@[simp] theorem mem_inter {a : α} {s t : Finset α} : a ∈ s ∩ t ↔ a ∈ s ∧ a ∈ t := Iff.rfl

/-- The image of a finset under a function. -/
def image (f : α → β) (s : Finset α) : Finset β :=
  ⟨Set.image f s.1, by
    obtain ⟨l, hl⟩ := s.2
    exact ⟨l.map f, fun y => by
      rw [Set.mem_image, List.mem_map]
      exact ⟨fun ⟨x, hx, e⟩ => ⟨x, (hl x).mp hx, e⟩, fun ⟨x, hx, e⟩ => ⟨x, (hl x).mpr hx, e⟩⟩⟩⟩

@[simp] theorem mem_image {f : α → β} {s : Finset α} {b : β} :
    b ∈ image f s ↔ ∃ a, a ∈ s ∧ f a = b := Iff.rfl

/-- `{0, 1, …, n-1}`. -/
def range (n : Nat) : Finset Nat := ⟨fun k => k < n, natList n, fun _ => mem_natList.symm⟩

@[simp] theorem mem_range {n k : Nat} : k ∈ range n ↔ k < n := Iff.rfl

/-! ### Cardinality -/

@[simp] theorem card_empty : card (∅ : Finset α) = 0 :=
  card_eq (l := []) trivial fun _ => ⟨False.elim, fun h => absurd h List.not_mem_nil⟩

theorem card_insert_of_not_mem {a : α} {s : Finset α} (h : a ∉ s) :
    card (insert a s) = card s + 1 := by
  obtain ⟨l, hl, hs⟩ := s.exists_nodup
  rw [card_eq hl hs, card_eq (l := a :: l) ⟨fun ha => h ((hs a).mpr ha), hl⟩]
  · rfl
  · intro x; rw [mem_insert, List.mem_cons, hs]

theorem insert_eq_of_mem {a : α} {s : Finset α} (h : a ∈ s) : insert a s = s :=
  ext fun _ => ⟨fun hx => hx.elim (fun e => e ▸ h) id, Or.inr⟩

theorem card_insert_le (a : α) (s : Finset α) : card (insert a s) ≤ card s + 1 := by
  by_cases h : a ∈ s
  · rw [insert_eq_of_mem h]; exact Nat.le_succ _
  · rw [card_insert_of_not_mem h]; exact Nat.le_refl _

@[simp] theorem card_singleton (a : α) : card ({a} : Finset α) = 1 := by
  show card (insert a ∅) = 1
  rw [card_insert_of_not_mem (not_mem_empty a), card_empty]

theorem card_le_of_subset {s t : Finset α} (h : s ⊆ t) : card s ≤ card t := by
  obtain ⟨l, hl, ht⟩ := t.exists_nodup
  rw [card_eq hl ht]
  exact card_le_length fun x hx => (ht x).mp (h x hx)

theorem card_union_le (s t : Finset α) : card (s ∪ t) ≤ card s + card t := by
  obtain ⟨l₁, hl₁, h₁⟩ := s.exists_nodup
  obtain ⟨l₂, hl₂, h₂⟩ := t.exists_nodup
  rw [card_eq hl₁ h₁, card_eq hl₂ h₂, ← List.length_append]
  exact card_le_length fun x hx => List.mem_append.mpr (hx.elim (Or.inl ∘ (h₁ x).mp) (Or.inr ∘ (h₂ x).mp))

theorem card_union_of_disjoint {s t : Finset α} (hd : ∀ x, x ∈ s → x ∈ t → False) :
    card (s ∪ t) = card s + card t := by
  obtain ⟨l₁, hl₁, h₁⟩ := s.exists_nodup
  obtain ⟨l₂, hl₂, h₂⟩ := t.exists_nodup
  rw [card_eq hl₁ h₁, card_eq hl₂ h₂, ← List.length_append]
  apply card_eq (nodup_append hl₁ hl₂ fun x hx hx' => hd x ((h₁ x).mpr hx) ((h₂ x).mpr hx'))
  intro x; rw [mem_union, List.mem_append, h₁, h₂]

theorem card_image_le (f : α → β) (s : Finset α) : card (image f s) ≤ card s := by
  obtain ⟨l, hl, hs⟩ := s.exists_nodup
  rw [card_eq hl hs, ← List.length_map (f := f)]
  exact card_le_length fun y ⟨x, hx, e⟩ => List.mem_map.mpr ⟨x, (hs x).mp hx, e⟩

theorem card_image_of_injOn {f : α → β} {s : Finset α}
    (hf : ∀ x, x ∈ s → ∀ y, y ∈ s → f x = f y → x = y) : card (image f s) = card s := by
  obtain ⟨l, hl, hs⟩ := s.exists_nodup
  rw [card_eq hl hs, ← List.length_map (f := f)]
  apply card_eq (nodup_map hl fun x hx y hy => hf x ((hs x).mpr hx) y ((hs y).mpr hy))
  intro y; rw [mem_image, List.mem_map]
  exact ⟨fun ⟨x, hx, e⟩ => ⟨x, (hs x).mp hx, e⟩, fun ⟨x, hx, e⟩ => ⟨x, (hs x).mpr hx, e⟩⟩

@[simp] theorem card_range (n : Nat) : card (range n) = n := by
  rw [card_eq (nodup_natList n) (fun _ => mem_natList.symm), length_natList]

theorem eq_empty_of_card_eq_zero {s : Finset α} (h : card s = 0) : s = ∅ := by
  obtain ⟨l, hl, hs⟩ := s.exists_nodup
  rw [card_eq hl hs] at h
  have : l = [] := List.eq_nil_of_length_eq_zero h
  subst this
  exact ext fun x => ⟨fun hx => absurd ((hs x).mp hx) List.not_mem_nil, False.elim⟩

theorem exists_mem_of_card_pos {s : Finset α} (h : 0 < card s) : ∃ x, x ∈ s := by
  obtain ⟨l, hl, hs⟩ := s.exists_nodup
  rw [card_eq hl hs] at h
  cases l with
  | nil => exact absurd h (Nat.lt_irrefl 0)
  | cons a l => exact ⟨a, (hs a).mpr List.mem_cons_self⟩

/-! ### Induction on finsets -/

/-- To prove `P s` for every finset `s`, prove it for `∅` and show it survives inserting
a new element. -/
theorem induction_on {P : Finset α → Prop} (s : Finset α) (h₀ : P ∅)
    (hins : ∀ (a : α) (s : Finset α), a ∉ s → P s → P (insert a s)) : P s := by
  obtain ⟨l, hl, hs⟩ := s.exists_nodup
  have key : ∀ l : List α, NoDup l → P (ofList l) := by
    intro l
    induction l with
    | nil =>
      intro _
      have : ofList ([] : List α) = ∅ :=
        ext fun x => ⟨fun h => absurd h List.not_mem_nil, False.elim⟩
      rw [this]; exact h₀
    | cons a l ih =>
      intro hnd
      have : ofList (a :: l) = insert a (ofList l) :=
        ext fun x => by rw [mem_insert, mem_ofList, mem_ofList, List.mem_cons]
      rw [this]
      exact hins a _ hnd.1 (ih hnd.2)
  have : s = ofList l := ext fun x => hs x
  rw [this]; exact key l hl

/-! ### Pigeonhole principle -/

/-- **Pigeonhole principle.** If `f` maps `s` into `t` and `t` is smaller than `s`, then
two distinct elements of `s` have the same image. -/
theorem exists_ne_map_eq_of_card_lt {s : Finset α} {t : Finset β} (f : α → β)
    (hf : ∀ x, x ∈ s → f x ∈ t) (h : card t < card s) :
    ∃ x, x ∈ s ∧ ∃ y, y ∈ s ∧ x ≠ y ∧ f x = f y := by
  refine Classical.byContradiction fun hne => ?_
  have hinj : ∀ x, x ∈ s → ∀ y, y ∈ s → f x = f y → x = y := fun x hx y hy e =>
    Classical.byContradiction fun hxy => hne ⟨x, hx, y, hy, hxy, e⟩
  have h1 := card_image_of_injOn hinj
  have h2 : card (image f s) ≤ card t := card_le_of_subset fun y ⟨x, hx, e⟩ => e ▸ hf x hx
  omega

/-! ### Bounds -/

/-- Finitely many natural numbers are bounded. -/
theorem exists_nat_bound (s : Finset α) (f : α → Nat) : ∃ N, ∀ x, x ∈ s → f x ≤ N := by
  refine induction_on (P := fun s => ∃ N, ∀ x, x ∈ s → f x ≤ N) s ⟨0, fun x h => absurd h (not_mem_empty x)⟩ ?_
  rintro a s _ ⟨N, hN⟩
  refine ⟨max N (f a), fun x hx => ?_⟩
  rcases hx with rfl | hx
  · exact Nat.le_max_right _ _
  · exact Nat.le_trans (hN x hx) (Nat.le_max_left _ _)

/-- Finitely many elements of an ordered field are bounded above. -/
theorem exists_bound {γ : Type} [OrderedField γ] (s : Finset α) (f : α → γ) :
    ∃ M, ∀ x, x ∈ s → f x ≤ M := by
  refine induction_on (P := fun s => ∃ M, ∀ x, x ∈ s → f x ≤ M) s ⟨0, fun x h => absurd h (not_mem_empty x)⟩ ?_
  rintro a s _ ⟨M, hM⟩
  refine ⟨max M (f a), fun x hx => ?_⟩
  rcases hx with rfl | hx
  · exact le_max_right _ _
  · exact le_trans (hM x hx) (le_max_left _ _)

/-- A nonempty finite set in an ordered field has a largest value of `f`. -/
theorem exists_max {γ : Type} [OrderedField γ] (s : Finset α) (f : α → γ) (hs : ∃ x, x ∈ s) :
    ∃ x, x ∈ s ∧ ∀ y, y ∈ s → f y ≤ f x := by
  revert hs
  refine induction_on (P := fun s => (∃ x, x ∈ s) → ∃ x, x ∈ s ∧ ∀ y, y ∈ s → f y ≤ f x) s
    (fun ⟨x, h⟩ => absurd h (not_mem_empty x)) ?_
  intro a s _ ih _
  by_cases hs : ∃ x, x ∈ s
  · obtain ⟨m, hm, hmax⟩ := ih hs
    rcases le_total (f m) (f a) with h | h
    · refine ⟨a, Or.inl rfl, fun y hy => ?_⟩
      rcases hy with rfl | hy
      · exact le_refl _
      · exact le_trans (hmax y hy) h
    · refine ⟨m, Or.inr hm, fun y hy => ?_⟩
      rcases hy with rfl | hy
      · exact h
      · exact hmax y hy
  · refine ⟨a, Or.inl rfl, fun y hy => ?_⟩
    rcases hy with rfl | hy
    · exact le_refl _
    · exact absurd ⟨y, hy⟩ hs

/-! ### Unions indexed by a finset -/

/-- `⋃_{i ∈ F} U i`. -/
def biUnion {ι : Type} (F : Finset ι) (U : ι → Set α) : Set α := fun x => ∃ i, i ∈ F ∧ x ∈ U i

@[simp] theorem mem_biUnion {ι : Type} {F : Finset ι} {U : ι → Set α} {x : α} :
    x ∈ biUnion F U ↔ ∃ i, i ∈ F ∧ x ∈ U i := Iff.rfl

end Finset
end RealAnalysis
