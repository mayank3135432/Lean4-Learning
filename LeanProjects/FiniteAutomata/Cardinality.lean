import LeanProjects.Real_Analysis.Numbers.Completeness
import LeanProjects.Real_Analysis.Basic.Finsets

/-
# Cardinality

* injective / surjective / bijective maps; *equinumerous* types; countable types;
* `ℕ × ℕ`, `ℤ` and `ℚ` are countable (`ℤ` is even in bijection with `ℕ`);
* **Cantor's theorem**: no map `α → Set α` is surjective, so `|α| < |Set α|`;
* **ℝ is uncountable** (nested-interval argument, using completeness);
* the **pigeonhole principle** and the infinitude of `ℕ`.
-/

namespace RealAnalysis

section Maps
variable {α β γ : Type}

def Injective (f : α → β) : Prop := ∀ x y, f x = f y → x = y
def Surjective (f : α → β) : Prop := ∀ y, ∃ x, f x = y
def Bijective (f : α → β) : Prop := Injective f ∧ Surjective f

theorem Injective.comp {g : β → γ} {f : α → β} (hg : Injective g) (hf : Injective f) :
    Injective (fun x => g (f x)) := fun _ _ h => hf _ _ (hg _ _ h)

theorem Surjective.comp {g : β → γ} {f : α → β} (hg : Surjective g) (hf : Surjective f) :
    Surjective (fun x => g (f x)) := fun z => by
  obtain ⟨y, rfl⟩ := hg z
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨x, rfl⟩

theorem injective_id : Injective (fun x : α => x) := fun _ _ h => h
theorem surjective_id : Surjective (fun x : α => x) := fun y => ⟨y, rfl⟩

/-- A surjection has a right inverse (axiom of choice). -/
theorem Surjective.exists_rightInverse {f : α → β} (hf : Surjective f) :
    ∃ g : β → α, ∀ y, f (g y) = y :=
  ⟨fun y => Classical.choose (hf y), fun y => Classical.choose_spec (hf y)⟩

/-- An injection from a nonempty type has a left inverse. -/
theorem Injective.exists_leftInverse {f : α → β} (hf : Injective f) (a₀ : α) :
    ∃ g : β → α, ∀ x, g (f x) = x := by
  classical
  refine ⟨fun y => if h : ∃ x, f x = y then Classical.choose h else a₀, fun x => ?_⟩
  have h : ∃ x', f x' = f x := ⟨x, rfl⟩
  simp only [dif_pos h]
  exact hf _ _ (Classical.choose_spec h)

end Maps

/-! ### Equinumerosity -/

/-- `α` and `β` have the same cardinality. -/
def Equinumerous (α β : Type) : Prop := ∃ f : α → β, Bijective f

/-- `|α| ≤ |β|`. -/
def CardLE (α β : Type) : Prop := ∃ f : α → β, Injective f

theorem Equinumerous.refl (α : Type) : Equinumerous α α := ⟨fun x => x, injective_id, surjective_id⟩

theorem Equinumerous.symm {α β : Type} (h : Equinumerous α β) : Equinumerous β α := by
  obtain ⟨f, hinj, hsurj⟩ := h
  obtain ⟨g, hg⟩ := hsurj.exists_rightInverse
  refine ⟨g, fun y y' e => by rw [← hg y, ← hg y', e], fun x => ⟨f x, hinj _ _ (hg (f x))⟩⟩

theorem Equinumerous.trans {α β γ : Type} (h₁ : Equinumerous α β) (h₂ : Equinumerous β γ) :
    Equinumerous α γ := by
  obtain ⟨f, hf₁, hf₂⟩ := h₁
  obtain ⟨g, hg₁, hg₂⟩ := h₂
  exact ⟨fun x => g (f x), hg₁.comp hf₁, hg₂.comp hf₂⟩

/-! ### Countability -/

/-- A type is countable if it injects into `ℕ`. -/
def Countable (α : Type) : Prop := CardLE α Nat
/-- A type is countably infinite if it is in bijection with `ℕ`. -/
def CountablyInfinite (α : Type) : Prop := Equinumerous Nat α

theorem countable_of_injective {α β : Type} (f : α → β) (hf : Injective f) (hβ : Countable β) :
    Countable α := by
  obtain ⟨g, hg⟩ := hβ
  exact ⟨fun x => g (f x), hg.comp hf⟩

theorem countable_nat : Countable Nat := ⟨fun n => n, injective_id⟩

/-- A nonempty type is countable iff it is the image of `ℕ`. -/
theorem countable_iff_exists_surjective {α : Type} (a₀ : α) :
    Countable α ↔ ∃ f : Nat → α, Surjective f := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨f, hf⟩ := hg.exists_leftInverse a₀
    exact ⟨f, fun x => ⟨g x, hf x⟩⟩
  · rintro ⟨f, hf⟩
    obtain ⟨g, hg⟩ := hf.exists_rightInverse
    exact ⟨g, fun x y e => by rw [← hg x, ← hg y, e]⟩

/-- Triangular numbers `0, 1, 3, 6, …`. -/
def tri : Nat → Nat
  | 0 => 0
  | s + 1 => tri s + s + 1

theorem tri_mono {s t : Nat} (h : s ≤ t) : tri s ≤ tri t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [← Nat.add_assoc]; simp only [tri]
    have := ih (Nat.le_add_right _ _); omega

/-- Cantor's pairing function `ℕ × ℕ → ℕ`. -/
def pair (p : Nat × Nat) : Nat := tri (p.1 + p.2) + p.1

theorem pair_injective : Injective pair := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [pair] at h
  have key : ∀ a b c d : Nat, a + b < c + d → tri (a + b) + a < tri (c + d) + c := by
    intro a b c d hlt
    have := tri_mono (Nat.succ_le_of_lt hlt)
    simp only [tri] at this
    omega
  rcases Nat.lt_trichotomy (a + b) (c + d) with hs | hs | hs
  · exact absurd h (Nat.ne_of_lt (key a b c d hs))
  · rw [hs] at h
    have : a = c := by omega
    subst this
    have : b = d := by omega
    subst this; rfl
  · exact absurd h.symm (Nat.ne_of_lt (key c d a b hs))

/-- **ℕ × ℕ is countable.** -/
theorem countable_nat_prod : Countable (Nat × Nat) := ⟨pair, pair_injective⟩

/-- A product of countable types is countable. -/
theorem countable_prod {α β : Type} (hα : Countable α) (hβ : Countable β) : Countable (α × β) := by
  obtain ⟨f, hf⟩ := hα
  obtain ⟨g, hg⟩ := hβ
  refine countable_of_injective (fun p => (f p.1, g p.2)) ?_ countable_nat_prod
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [Prod.mk.injEq] at h
  rw [hf a c h.1, hg b d h.2]

/-- The bijection `ℕ → ℤ`: `0, -1, 1, -2, 2, …`. -/
def natToInt (n : Nat) : Int := if n % 2 = 0 then ((n / 2 : Nat) : Int) else -(((n + 1) / 2 : Nat) : Int)

/-- **ℤ is countably infinite.** -/
theorem countablyInfinite_int : CountablyInfinite Int := by
  refine ⟨natToInt, fun m n h => ?_, fun z => ?_⟩
  · unfold natToInt at h
    split at h <;> split at h <;> omega
  · rcases Int.le_total 0 z with hz | hz
    · refine ⟨2 * z.toNat, ?_⟩
      unfold natToInt; split <;> omega
    · refine ⟨2 * (-z).toNat - 1, ?_⟩
      unfold natToInt
      by_cases h0 : z = 0
      · subst h0; decide
      · split <;> omega

theorem countable_int : Countable Int := by
  obtain ⟨f, hf⟩ := countablyInfinite_int.symm
  exact ⟨f, hf.1⟩

/-- **ℚ is countable.** -/
theorem countable_rat : Countable ℚ := by
  let rep : ℚ → Frac := fun q => Classical.choose (Rat.exists_rep q)
  have hrep : ∀ q, Rat.ofFrac (rep q) = q := fun q => Classical.choose_spec (Rat.exists_rep q)
  refine countable_of_injective (fun q => ((rep q).num, (rep q).den)) ?_
    (countable_prod countable_int countable_int)
  intro q q' h
  simp only [Prod.mk.injEq] at h
  rw [← hrep q, ← hrep q']
  have : rep q = rep q' := by
    cases hq : rep q; cases hq' : rep q'
    rw [hq, hq'] at h
    simp only at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  rw [this]

/-! ### Cantor's theorem -/

/-- **Cantor's theorem.** There is no surjection from a type onto its power set. -/
theorem cantor (α : Type) (f : α → Set α) : ¬ Surjective f := by
  intro hf
  let D : Set α := fun x => x ∉ f x
  obtain ⟨d, hd⟩ := hf D
  have h : d ∈ D ↔ d ∉ f d := Iff.rfl
  rw [hd] at h
  by_cases hD : d ∈ D
  · exact h.mp hD hD
  · exact hD (h.mpr hD)

/-- Consequently `|α| < |Set α|`: there is an injection, but no injection back. -/
theorem cardLE_set (α : Type) : CardLE α (Set α) ∧ ¬ CardLE (Set α) α := by
  refine ⟨⟨fun a => ({a} : Set α), fun a b h => ?_⟩, ?_⟩
  · have h' : ({a} : Set α) = {b} := h
    have : a ∈ ({b} : Set α) := by rw [← h']; exact Set.mem_singleton.mpr rfl
    exact Set.mem_singleton.mp this
  · rintro ⟨g, hg⟩
    obtain ⟨f, hf⟩ := hg.exists_leftInverse (∅ : Set α)
    exact cantor α f fun s => ⟨g s, hf s⟩

/-! ### The reals are uncountable -/

namespace Uncountable
open Classical

/-- Keep the outer third of `I = [a, b]` that does not contain `p`. -/
noncomputable def third (p : ℝ) (I : ℝ × ℝ) : ℝ × ℝ :=
  if p < I.2 - (I.2 - I.1) / 3 then (I.2 - (I.2 - I.1) / 3, I.2) else (I.1, I.1 + (I.2 - I.1) / 3)

theorem third_spec (p : ℝ) (I : ℝ × ℝ) (h : I.1 < I.2) :
    (third p I).1 < (third p I).2 ∧ I.1 ≤ (third p I).1 ∧ (third p I).2 ≤ I.2 ∧
      (p < (third p I).1 ∨ (third p I).2 < p) := by
  unfold third
  split
  · dsimp only; refine ⟨?_, ?_, le_refl _, Or.inl ‹_›⟩ <;> olinarith
  · dsimp only; refine ⟨?_, le_refl _, ?_, Or.inr ?_⟩ <;> olinarith

/-- Nested intervals avoiding the values of `f`. -/
noncomputable def nest (f : Nat → ℝ) : Nat → ℝ × ℝ
  | 0 => (0, 1)
  | n + 1 => third (f n) (nest f n)

theorem nest_lt (f : Nat → ℝ) : ∀ n, (nest f n).1 < (nest f n).2
  | 0 => zero_lt_one
  | n + 1 => (third_spec (f n) (nest f n) (nest_lt f n)).1

theorem nest_spec (f : Nat → ℝ) (n : Nat) :
    (nest f n).1 < (nest f n).2 ∧ (nest f n).1 ≤ (nest f (n + 1)).1 ∧
      (nest f (n + 1)).2 ≤ (nest f n).2 ∧
      (f n < (nest f (n + 1)).1 ∨ (nest f (n + 1)).2 < f n) :=
  ⟨nest_lt f n, (third_spec (f n) (nest f n) (nest_lt f n)).2⟩

end Uncountable

/-- **No sequence of reals exhausts ℝ.** -/
theorem not_surjective_nat_real (f : Nat → ℝ) : ¬ Surjective f := by
  intro hf
  open Uncountable in
  let a : Nat → ℝ := fun n => (nest f n).1
  let b : Nat → ℝ := fun n => (nest f n).2
  have spec := nest_spec f
  have ha : ∀ n k, a n ≤ a (n + k) := by
    intro n k; induction k with
    | zero => exact le_refl _
    | succ k ih => exact le_trans ih (spec (n + k)).2.1
  have hb : ∀ n k, b (n + k) ≤ b n := by
    intro n k; induction k with
    | zero => exact le_refl _
    | succ k ih => exact le_trans (spec (n + k)).2.2.1 ih
  have hab : ∀ m n, a m ≤ b n := by
    intro m n
    rcases Nat.le_total m n with h | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      exact le_trans (ha m k) (le_of_lt (spec (m + k)).1)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      exact le_trans (le_of_lt (spec (n + k)).1) (hb n k)
  let A : Set ℝ := fun x => ∃ n, x = a n
  have hne : Set.Nonempty A := ⟨a 0, 0, rfl⟩
  have hbdd : BddAbove A := ⟨b 0, fun x ⟨m, hm⟩ => hm ▸ hab m 0⟩
  let x := sSup A
  have hx₁ : ∀ n, a n ≤ x := fun n => le_sSup hbdd ⟨n, rfl⟩
  have hx₂ : ∀ n, x ≤ b n := fun n => sSup_le hne fun y ⟨m, hm⟩ => hm ▸ hab m n
  obtain ⟨n, hn⟩ := hf x
  have := hx₁ (n + 1)
  have := hx₂ (n + 1)
  rcases (spec n).2.2.2 with h | h <;> olinarith

/-- **ℝ is uncountable.** -/
theorem real_uncountable : ¬ Countable ℝ := by
  intro h
  obtain ⟨f, hf⟩ := (countable_iff_exists_surjective (0 : ℝ)).mp h
  exact not_surjective_nat_real f hf

/-! ### Finite sets -/

/-- **Pigeonhole principle.** If `n + 1` pigeons sit in `n` holes, two share a hole. -/
theorem pigeonhole (n : Nat) (f : Nat → Nat) (hf : ∀ i, i < n + 1 → f i < n) :
    ∃ i j, i < n + 1 ∧ j < n + 1 ∧ i ≠ j ∧ f i = f j := by
  obtain ⟨i, hi, j, hj, hne, e⟩ := Finset.exists_ne_map_eq_of_card_lt (s := Finset.range (n + 1))
    (t := Finset.range n) f (fun i hi => hf i hi) (by rw [Finset.card_range, Finset.card_range]; omega)
  exact ⟨i, j, hi, hj, hne, e⟩

/-- No injection from `Fin (n+1)` into `Fin n`. -/
theorem no_injection_fin (n : Nat) (g : Fin (n + 1) → Fin n) : ¬ Injective g := by
  intro hg
  let f : Nat → Nat := fun i => if h : i < n + 1 then (g ⟨i, h⟩).val else 0
  obtain ⟨i, j, hi, hj, hne, e⟩ := pigeonhole n f (fun i hi => by
    simp only [f, dif_pos hi]; exact (g ⟨i, hi⟩).isLt)
  simp only [f, dif_pos hi, dif_pos hj] at e
  have := hg ⟨i, hi⟩ ⟨j, hj⟩ (Fin.ext e)
  exact hne (Fin.mk.inj this)

/-- ℕ is infinite: it is not a finite set. -/
theorem nat_infinite : ¬ Set.Finite (Set.univ : Set Nat) := by
  rintro ⟨l, hl⟩
  obtain ⟨N, hN⟩ := Finset.exists_nat_bound (Finset.ofList l) (fun n => n)
  have := hN (N + 1) ((hl (N + 1)).mp trivial)
  omega

/-- A finite set of reals is bounded. -/
theorem finite_real_bdd (s : Finset ℝ) : ∃ M, ∀ x, x ∈ s → x ≤ M :=
  Finset.exists_bound s (fun x => x)

end RealAnalysis
