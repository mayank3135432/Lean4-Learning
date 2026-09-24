import LeanProjects.Real_Analysis.Numbers.Rat

/-
# The real numbers, via Cauchy sequences

A real number is an equivalence class of Cauchy sequences of rationals, two sequences
being equivalent when their difference tends to `0`.

* `CauSeq`: Cauchy sequences of rationals, with `+`, `-`, `*`, `⁻¹` (the inverse uses
  that a sequence not tending to `0` is eventually bounded away from `0`);
* `CauSeq.Pos f`: `f` is eventually `≥ δ` for some rational `δ > 0`; every Cauchy sequence
  is positive, negative, or tends to `0` (trichotomy);
* `ℝ := Quotient CauSeq.setoid`, with `x < y ↔ Pos (y - x)`; we prove `ℝ` is an
  `OrderedField`;
* the embedding `ofRat : ℚ → ℝ` and the basic approximation lemmas used later for the
  Archimedean property, density of `ℚ` and completeness.
-/

namespace RealAnalysis

/-! ### "Eventually" -/

/-- `P n` holds for all sufficiently large `n`. -/
def Eventually (P : Nat → Prop) : Prop := ∃ N, ∀ n, N ≤ n → P n

theorem Eventually.and {P Q : Nat → Prop} (hP : Eventually P) (hQ : Eventually Q) :
    Eventually fun n => P n ∧ Q n := by
  obtain ⟨N₁, h₁⟩ := hP
  obtain ⟨N₂, h₂⟩ := hQ
  exact ⟨max N₁ N₂, fun n hn => ⟨h₁ n (by omega), h₂ n (by omega)⟩⟩

theorem Eventually.mono {P Q : Nat → Prop} (hP : Eventually P) (h : ∀ n, P n → Q n) :
    Eventually Q := by
  obtain ⟨N, hN⟩ := hP
  exact ⟨N, fun n hn => h n (hN n hn)⟩

theorem Eventually.exists {P : Nat → Prop} (hP : Eventually P) : ∃ n, P n := by
  obtain ⟨N, hN⟩ := hP; exact ⟨N, hN N (Nat.le_refl N)⟩

theorem eventually_of_forall {P : Nat → Prop} (h : ∀ n, P n) : Eventually P := ⟨0, fun n _ => h n⟩

/-! ### Two auxiliary estimates (valid in any ordered field) -/

section Aux
variable {α : Type} [OrderedField α]

theorem inv_sub_inv {a b : α} (ha : a ≠ 0) (hb : b ≠ 0) : a⁻¹ - b⁻¹ = (b - a) * (a⁻¹ * b⁻¹) := by
  rw [sub_mul, mul_left_comm b, mul_inv hb, mul_one, ← mul_assoc, mul_inv ha, one_mul]

/-- If `|a| ≥ δ₁ > 0`, `|b| ≥ δ₂ > 0` and `|a - b| < ε δ₁ δ₂`, then `|a⁻¹ - b⁻¹| < ε`. -/
theorem abs_inv_sub_inv_lt {a b δ₁ δ₂ ε : α} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (ha : δ₁ ≤ |a|) (hb : δ₂ ≤ |b|) (h : |a - b| < ε * δ₁ * δ₂) : |a⁻¹ - b⁻¹| < ε := by
  have ha0 : a ≠ 0 := fun e => by rw [e, abs_zero] at ha; exact lt_irrefl 0 (lt_of_lt_of_le hδ₁ ha)
  have hb0 : b ≠ 0 := fun e => by rw [e, abs_zero] at hb; exact lt_irrefl 0 (lt_of_lt_of_le hδ₂ hb)
  have e : |a⁻¹ - b⁻¹| = |a - b| * (|a|⁻¹ * |b|⁻¹) := by
    rw [inv_sub_inv ha0 hb0, abs_mul, abs_mul, abs_inv, abs_inv, abs_sub_comm]
  rw [e]
  calc |a - b| * (|a|⁻¹ * |b|⁻¹) ≤ |a - b| * (δ₁⁻¹ * δ₂⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (inv_le_inv_of_le hδ₁ ha) (inv_le_inv_of_le hδ₂ hb)
          (le_of_lt (inv_pos hδ₁)) (inv_nonneg (abs_nonneg b))) (abs_nonneg _)
    _ < (ε * δ₁ * δ₂) * (δ₁⁻¹ * δ₂⁻¹) :=
        mul_lt_mul_of_pos_right h (mul_pos (inv_pos hδ₁) (inv_pos hδ₂))
    _ = ε * (δ₁ * δ₁⁻¹) * (δ₂ * δ₂⁻¹) := by oring
    _ = ε := by rw [mul_inv (ne_of_gt hδ₁), mul_inv (ne_of_gt hδ₂), mul_one, mul_one]

/-- If `|a| ≤ A`, `|d| ≤ D` and the differences are small, `a b` is close to `c d`. -/
theorem abs_mul_sub_mul_lt {a b c d A D ε : α} (hA : 0 < A) (hD : 0 < D)
    (ha : |a| ≤ A) (hd : |d| ≤ D) (h₁ : |b - d| < ε / 2 * A⁻¹) (h₂ : |a - c| < ε / 2 * D⁻¹) :
    |a * b - c * d| < ε := by
  have e : a * b - c * d = a * (b - d) + d * (a - c) := by oring
  rw [e]
  have k₁ : |a * (b - d)| < ε / 2 := by
    rw [abs_mul]
    calc |a| * |b - d| ≤ A * |b - d| := mul_le_mul_of_nonneg_right ha (abs_nonneg _)
      _ < A * (ε / 2 * A⁻¹) := mul_lt_mul_of_pos_left h₁ hA
      _ = ε / 2 * (A * A⁻¹) := by oring
      _ = ε / 2 := by rw [mul_inv (ne_of_gt hA), mul_one]
  have k₂ : |d * (a - c)| < ε / 2 := by
    rw [abs_mul]
    calc |d| * |a - c| ≤ D * |a - c| := mul_le_mul_of_nonneg_right hd (abs_nonneg _)
      _ < D * (ε / 2 * D⁻¹) := mul_lt_mul_of_pos_left h₂ hD
      _ = ε / 2 * (D * D⁻¹) := by oring
      _ = ε / 2 := by rw [mul_inv (ne_of_gt hD), mul_one]
  have := lt_of_le_of_lt (abs_add _ _) (add_lt_add k₁ k₂)
  rwa [add_halves] at this

end Aux

/-! ### Cauchy sequences of rationals -/

/-- A sequence of rationals is Cauchy. -/
def IsCauchy (f : Nat → ℚ) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ N : Nat, ∀ m, N ≤ m → ∀ n, N ≤ n → |f m - f n| < ε

/-- Cauchy sequences of rationals. -/
structure CauSeq where
  seq : Nat → ℚ
  cauchy : IsCauchy seq

namespace CauSeq

/-- Two Cauchy sequences are equivalent when their difference tends to `0`. -/
def Equiv (f g : CauSeq) : Prop :=
  ∀ ε : ℚ, 0 < ε → Eventually fun n => |f.seq n - g.seq n| < ε

theorem equiv_refl (f : CauSeq) : Equiv f f := fun _ hε =>
  eventually_of_forall fun _ => by rw [sub_self, abs_zero]; exact hε

theorem equiv_symm {f g : CauSeq} (h : Equiv f g) : Equiv g f := fun ε hε =>
  (h ε hε).mono fun _ hn => by rwa [abs_sub_comm]

theorem equiv_trans {f g h : CauSeq} (h₁ : Equiv f g) (h₂ : Equiv g h) : Equiv f h := fun ε hε =>
  ((h₁ (ε / 2) (half_pos hε)).and (h₂ (ε / 2) (half_pos hε))).mono fun _ ⟨a, b⟩ => by
    have := abs_sub_lt_of a b; rwa [add_halves] at this

instance setoid : Setoid CauSeq := ⟨Equiv, ⟨equiv_refl, equiv_symm, equiv_trans⟩⟩

theorem equiv_def {f g : CauSeq} : f ≈ g ↔ Equiv f g := Iff.rfl

/-- Sequences that agree from some point on are equivalent. -/
theorem equiv_of_eventually_eq {f g : CauSeq} (h : Eventually fun n => f.seq n = g.seq n) :
    f ≈ g := fun _ hε => h.mono fun _ hn => by rw [hn, sub_self, abs_zero]; exact hε

theorem equiv_of_eq {f g : CauSeq} (h : ∀ n, f.seq n = g.seq n) : f ≈ g :=
  equiv_of_eventually_eq (eventually_of_forall h)

/-- The constant sequence. -/
def const (q : ℚ) : CauSeq :=
  ⟨fun _ => q, fun _ hε => ⟨0, fun _ _ _ _ => by rw [sub_self, abs_zero]; exact hε⟩⟩

/-- Every Cauchy sequence is bounded. -/
theorem bounded (f : CauSeq) : ∃ B : ℚ, 0 < B ∧ ∀ n, |f.seq n| ≤ B := by
  obtain ⟨N, hN⟩ := f.cauchy 1 zero_lt_one
  have hs := sumRange_nonneg (fun i => abs_nonneg (f.seq i)) N
  refine ⟨sumRange (fun i => |f.seq i|) N + |f.seq N| + 1, ?_, fun n => ?_⟩
  · have := abs_nonneg (f.seq N); olinarith [zero_lt_one (α := ℚ)]
  · rcases Nat.lt_or_ge n N with h | h
    · have := le_sumRange_of_nonneg (fun i => abs_nonneg (f.seq i)) h
      have := abs_nonneg (f.seq N); olinarith [zero_lt_one (α := ℚ)]
    · have h1 := hN n h N (Nat.le_refl N)
      have h2 := abs_sub_le (f.seq n) (f.seq N) 0
      rw [sub_zero, sub_zero] at h2
      olinarith

/-- A sequence not equivalent to `0` is eventually bounded away from `0`. -/
theorem away_from_zero {f : CauSeq} (h : ¬ Equiv f (const 0)) :
    ∃ δ : ℚ, 0 < δ ∧ Eventually fun n => δ ≤ |f.seq n| := by
  have : ∃ ε : ℚ, 0 < ε ∧ ∀ N, ∃ n, N ≤ n ∧ ε ≤ |f.seq n| := by
    refine Classical.byContradiction fun hne => h fun ε hε => ?_
    refine Classical.byContradiction fun hev => hne ⟨ε, hε, fun N => ?_⟩
    refine Classical.byContradiction fun hN => hev ⟨N, fun n hn => ?_⟩
    show |f.seq n - 0| < ε
    rw [sub_zero]
    exact not_le.mp fun hle => hN ⟨n, hn, hle⟩
  obtain ⟨ε, hε, hfreq⟩ := this
  obtain ⟨N, hN⟩ := f.cauchy (ε / 2) (half_pos hε)
  obtain ⟨n₀, hn₀, hε₀⟩ := hfreq N
  refine ⟨ε / 2, half_pos hε, N, fun n hn => ?_⟩
  have h1 := hN n₀ hn₀ n hn
  have h2 := abs_sub_le (f.seq n₀) (f.seq n) 0
  rw [sub_zero, sub_zero] at h2
  olinarith

/-! ### Operations -/

def add (f g : CauSeq) : CauSeq :=
  ⟨fun n => f.seq n + g.seq n, by
    intro ε hε
    obtain ⟨N₁, h₁⟩ := f.cauchy (ε / 2) (half_pos hε)
    obtain ⟨N₂, h₂⟩ := g.cauchy (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun m hm n hn => ?_⟩
    have a := h₁ m (by omega) n (by omega)
    have b := h₂ m (by omega) n (by omega)
    have e : f.seq m + g.seq m - (f.seq n + g.seq n) = (f.seq m - f.seq n) + (g.seq m - g.seq n) := by
      oring
    rw [e]
    have := lt_of_le_of_lt (abs_add _ _) (add_lt_add a b)
    rwa [add_halves] at this⟩

def neg (f : CauSeq) : CauSeq :=
  ⟨fun n => -f.seq n, by
    intro ε hε
    obtain ⟨N, h⟩ := f.cauchy ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have e : -f.seq m - -f.seq n = -(f.seq m - f.seq n) := by oring
    rw [e, abs_neg]; exact h m hm n hn⟩

def mul (f g : CauSeq) : CauSeq :=
  ⟨fun n => f.seq n * g.seq n, by
    intro ε hε
    obtain ⟨A, hA, hfA⟩ := f.bounded
    obtain ⟨D, hD, hgD⟩ := g.bounded
    obtain ⟨N₁, h₁⟩ := g.cauchy (ε / 2 * A⁻¹) (mul_pos (half_pos hε) (inv_pos hA))
    obtain ⟨N₂, h₂⟩ := f.cauchy (ε / 2 * D⁻¹) (mul_pos (half_pos hε) (inv_pos hD))
    refine ⟨max N₁ N₂, fun m hm n hn => ?_⟩
    exact abs_mul_sub_mul_lt hA hD (hfA m) (hgD n) (h₁ m (by omega) n (by omega))
      (h₂ m (by omega) n (by omega))⟩

theorem inv_cauchy (f : CauSeq) (h : ¬ Equiv f (const 0)) : IsCauchy fun n => (f.seq n)⁻¹ := by
  obtain ⟨δ, hδ, N₀, hN₀⟩ := away_from_zero h
  intro ε hε
  obtain ⟨N, hN⟩ := f.cauchy (ε * δ * δ) (mul_pos (mul_pos hε hδ) hδ)
  refine ⟨max N₀ N, fun m hm n hn => ?_⟩
  exact abs_inv_sub_inv_lt hδ hδ (hN₀ m (by omega)) (hN₀ n (by omega)) (hN m (by omega) n (by omega))

open Classical in
/-- Inverse: pointwise inverse, or `0` for sequences tending to `0`. -/
noncomputable def inv (f : CauSeq) : CauSeq :=
  if h : Equiv f (const 0) then const 0 else ⟨fun n => (f.seq n)⁻¹, inv_cauchy f h⟩

/-! ### Operations respect equivalence -/

theorem add_respects {f f' g g' : CauSeq} (hf : f ≈ f') (hg : g ≈ g') : add f g ≈ add f' g' :=
  fun ε hε => ((hf (ε / 2) (half_pos hε)).and (hg (ε / 2) (half_pos hε))).mono fun n ⟨a, b⟩ => by
    show |f.seq n + g.seq n - (f'.seq n + g'.seq n)| < ε
    have e : f.seq n + g.seq n - (f'.seq n + g'.seq n) = (f.seq n - f'.seq n) + (g.seq n - g'.seq n) := by
      oring
    rw [e]
    have := lt_of_le_of_lt (abs_add _ _) (add_lt_add a b)
    rwa [add_halves] at this

theorem neg_respects {f f' : CauSeq} (hf : f ≈ f') : neg f ≈ neg f' :=
  fun ε hε => (hf ε hε).mono fun n h => by
    show |-f.seq n - -f'.seq n| < ε
    have e : -f.seq n - -f'.seq n = -(f.seq n - f'.seq n) := by oring
    rw [e, abs_neg]; exact h

theorem mul_respects {f f' g g' : CauSeq} (hf : f ≈ f') (hg : g ≈ g') : mul f g ≈ mul f' g' := by
  intro ε hε
  obtain ⟨A, hA, hfA⟩ := f.bounded
  obtain ⟨D, hD, hgD⟩ := g'.bounded
  exact ((hg (ε / 2 * A⁻¹) (mul_pos (half_pos hε) (inv_pos hA))).and
    (hf (ε / 2 * D⁻¹) (mul_pos (half_pos hε) (inv_pos hD)))).mono fun n ⟨a, b⟩ =>
    abs_mul_sub_mul_lt hA hD (hfA n) (hgD n) a b

theorem inv_respects {f f' : CauSeq} (hf : f ≈ f') : inv f ≈ inv f' := by
  unfold inv
  by_cases h : Equiv f (const 0)
  · have h' : Equiv f' (const 0) := equiv_trans (equiv_symm hf) h
    rw [dif_pos h, dif_pos h']; exact equiv_refl _
  · have h' : ¬ Equiv f' (const 0) := fun h' => h (equiv_trans hf h')
    rw [dif_neg h, dif_neg h']
    obtain ⟨δ, hδ, hev⟩ := away_from_zero h
    obtain ⟨δ', hδ', hev'⟩ := away_from_zero h'
    intro ε hε
    exact ((hev.and hev').and (hf (ε * δ * δ') (mul_pos (mul_pos hε hδ) hδ'))).mono
      fun n ⟨⟨a, b⟩, c⟩ => abs_inv_sub_inv_lt hδ hδ' a b c

/-! ### Positivity -/

/-- A Cauchy sequence is positive if it is eventually above some positive rational. -/
def Pos (f : CauSeq) : Prop := ∃ δ : ℚ, 0 < δ ∧ Eventually fun n => δ ≤ f.seq n

theorem pos_respects {f g : CauSeq} (h : f ≈ g) (hf : Pos f) : Pos g := by
  obtain ⟨δ, hδ, hev⟩ := hf
  refine ⟨δ / 2, half_pos hδ, (hev.and (h (δ / 2) (half_pos hδ))).mono fun n ⟨a, b⟩ => ?_⟩
  have := (abs_lt.mp b).2
  olinarith

theorem pos_of_eq {f g : CauSeq} (h : ∀ n, f.seq n = g.seq n) (hf : Pos f) : Pos g :=
  pos_respects (equiv_of_eq h) hf

theorem pos_add {f g : CauSeq} (hf : Pos f) (hg : Pos g) : Pos (add f g) := by
  obtain ⟨δ₁, h₁, e₁⟩ := hf
  obtain ⟨δ₂, h₂, e₂⟩ := hg
  exact ⟨δ₁ + δ₂, add_pos h₁ h₂, (e₁.and e₂).mono fun n ⟨a, b⟩ => add_le_add a b⟩

theorem pos_mul {f g : CauSeq} (hf : Pos f) (hg : Pos g) : Pos (mul f g) := by
  obtain ⟨δ₁, h₁, e₁⟩ := hf
  obtain ⟨δ₂, h₂, e₂⟩ := hg
  exact ⟨δ₁ * δ₂, mul_pos h₁ h₂, (e₁.and e₂).mono fun n ⟨a, b⟩ =>
    mul_le_mul a b (le_trans (le_of_lt h₁) a) (le_of_lt h₂)⟩

theorem not_pos_and_pos_neg {f : CauSeq} (hf : Pos f) (hg : Pos (neg f)) : False := by
  obtain ⟨δ₁, h₁, e₁⟩ := hf
  obtain ⟨δ₂, h₂, e₂⟩ := hg
  obtain ⟨n, a, b⟩ := (e₁.and e₂).exists
  change δ₂ ≤ -f.seq n at b
  olinarith

theorem not_pos_of_equiv_zero {f : CauSeq} (hf : Pos f) (h0 : Equiv f (const 0)) : False := by
  obtain ⟨δ, hδ, e⟩ := hf
  obtain ⟨n, a, b⟩ := (e.and (h0 δ hδ)).exists
  change |f.seq n - 0| < δ at b
  rw [sub_zero] at b
  have := le_abs_self (f.seq n)
  olinarith

/-- **Trichotomy** for Cauchy sequences. -/
theorem trichotomy (f : CauSeq) : Pos f ∨ Equiv f (const 0) ∨ Pos (neg f) := by
  by_cases h : Equiv f (const 0)
  · exact Or.inr (Or.inl h)
  obtain ⟨δ, hδ, N₁, hN₁⟩ := away_from_zero h
  obtain ⟨N₂, hN₂⟩ := f.cauchy (δ / 2) (half_pos hδ)
  let N := max N₁ N₂
  have hN : δ ≤ |f.seq N| := hN₁ N (by omega)
  rcases le_or_lt 0 (f.seq N) with hs | hs
  · rw [abs_of_nonneg hs] at hN
    refine Or.inl ⟨δ / 2, half_pos hδ, N, fun n hn => ?_⟩
    have := (abs_lt.mp (hN₂ n (by omega) N (by omega))).1
    olinarith
  · rw [abs_of_neg hs] at hN
    refine Or.inr (Or.inr ⟨δ / 2, half_pos hδ, N, fun n hn => ?_⟩)
    have := (abs_lt.mp (hN₂ n (by omega) N (by omega))).2
    show δ / 2 ≤ -f.seq n
    olinarith

end CauSeq

/-! ### The real numbers -/

/-- The real numbers: Cauchy sequences of rationals up to equivalence. -/
def Real : Type := Quotient CauSeq.setoid

@[inherit_doc] notation "ℝ" => RealAnalysis.Real

namespace Real
open CauSeq

/-- The real number represented by a Cauchy sequence. -/
def ofCauSeq (f : CauSeq) : ℝ := Quotient.mk _ f

theorem exists_rep (x : ℝ) : ∃ f : CauSeq, ofCauSeq f = x := Quotient.exists_rep x

theorem ofCauSeq_eq {f g : CauSeq} : ofCauSeq f = ofCauSeq g ↔ Equiv f g :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

protected def zero : ℝ := ofCauSeq (const 0)
protected def one : ℝ := ofCauSeq (const 1)

protected def add : ℝ → ℝ → ℝ :=
  Quotient.lift₂ (fun f g => ofCauSeq (CauSeq.add f g))
    (fun _ _ _ _ hf hg => Quotient.sound (add_respects hf hg))
protected def neg : ℝ → ℝ :=
  Quotient.lift (fun f => ofCauSeq (CauSeq.neg f)) (fun _ _ hf => Quotient.sound (neg_respects hf))
protected def mul : ℝ → ℝ → ℝ :=
  Quotient.lift₂ (fun f g => ofCauSeq (CauSeq.mul f g))
    (fun _ _ _ _ hf hg => Quotient.sound (mul_respects hf hg))
protected noncomputable def inv : ℝ → ℝ :=
  Quotient.lift (fun f => ofCauSeq (CauSeq.inv f)) (fun _ _ hf => Quotient.sound (inv_respects hf))

/-- Positivity of a real number. -/
def Pos : ℝ → Prop :=
  Quotient.lift CauSeq.Pos (fun _ _ h => propext ⟨pos_respects h, pos_respects (Setoid.symm h)⟩)

protected def lt (x y : ℝ) : Prop := Pos (Real.add y (Real.neg x))
protected def le (x y : ℝ) : Prop := Real.lt x y ∨ x = y

/-- Replace each real variable by a representing Cauchy sequence. -/
local macro "real_ind " "[" xs:ident,* "]" : tactic => do
  let mut t ← `(tactic| skip)
  for x in xs.getElems do
    t ← `(tactic| ($t; obtain ⟨$x, hx⟩ := exists_rep $x; subst hx))
  return t

theorem sound_of_eq {f g : CauSeq} (h : ∀ n, f.seq n = g.seq n) : ofCauSeq f = ofCauSeq g :=
  Quotient.sound (equiv_of_eq h)

/-! ### Field axioms -/

protected theorem add_assoc (x y z : ℝ) : Real.add (Real.add x y) z = Real.add x (Real.add y z) := by
  real_ind [x, y, z]; exact sound_of_eq fun n => RealAnalysis.add_assoc _ _ _

protected theorem add_comm (x y : ℝ) : Real.add x y = Real.add y x := by
  real_ind [x, y]; exact sound_of_eq fun n => RealAnalysis.add_comm _ _

protected theorem add_zero (x : ℝ) : Real.add x Real.zero = x := by
  real_ind [x]; exact sound_of_eq fun n => RealAnalysis.add_zero _

protected theorem add_neg (x : ℝ) : Real.add x (Real.neg x) = Real.zero := by
  real_ind [x]; exact sound_of_eq fun n => RealAnalysis.add_neg _

protected theorem mul_assoc (x y z : ℝ) : Real.mul (Real.mul x y) z = Real.mul x (Real.mul y z) := by
  real_ind [x, y, z]; exact sound_of_eq fun n => RealAnalysis.mul_assoc _ _ _

protected theorem mul_comm (x y : ℝ) : Real.mul x y = Real.mul y x := by
  real_ind [x, y]; exact sound_of_eq fun n => RealAnalysis.mul_comm _ _

protected theorem mul_one (x : ℝ) : Real.mul x Real.one = x := by
  real_ind [x]; exact sound_of_eq fun n => RealAnalysis.mul_one _

protected theorem mul_add (x y z : ℝ) : Real.mul x (Real.add y z) = Real.add (Real.mul x y) (Real.mul x z) := by
  real_ind [x, y, z]; exact sound_of_eq fun n => RealAnalysis.mul_add _ _ _

protected theorem mul_inv (x : ℝ) (h : x ≠ Real.zero) : Real.mul x (Real.inv x) = Real.one := by
  real_ind [x]
  have h' : ¬ Equiv x (const 0) := fun e => h (Quotient.sound e)
  apply Quotient.sound
  show Equiv (CauSeq.mul x (CauSeq.inv x)) (const 1)
  obtain ⟨δ, hδ, hev⟩ := away_from_zero h'
  apply equiv_of_eventually_eq
  refine hev.mono fun n hn => ?_
  show x.seq n * (CauSeq.inv x).seq n = 1
  unfold CauSeq.inv; rw [dif_neg h']
  apply RealAnalysis.mul_inv
  intro e; rw [e, abs_zero] at hn; exact lt_irrefl 0 (lt_of_lt_of_le hδ hn)

protected theorem inv_zero : Real.inv Real.zero = Real.zero := by
  apply Quotient.sound
  show Equiv (CauSeq.inv (const 0)) (const 0)
  unfold CauSeq.inv; rw [dif_pos (equiv_refl _)]; exact equiv_refl _

protected theorem zero_ne_one : Real.zero ≠ Real.one := by
  intro h
  have := Quotient.exact h (1 / 2) (half_pos zero_lt_one)
  obtain ⟨n, hn⟩ := this.exists
  change |(0 : ℚ) - 1| < 1 / 2 at hn
  rw [zero_sub, abs_neg, abs_one] at hn
  have := half_lt_self (zero_lt_one (α := ℚ))
  olinarith

/-! ### Order axioms -/

theorem lt_mk (f g : CauSeq) :
    Real.lt (ofCauSeq f) (ofCauSeq g) ↔ CauSeq.Pos (CauSeq.add g (CauSeq.neg f)) := Iff.rfl

protected theorem lt_irrefl (x : ℝ) : ¬ Real.lt x x := by
  real_ind [x]
  intro h
  rw [lt_mk] at h
  obtain ⟨δ, hδ, e⟩ := h
  obtain ⟨n, hn⟩ := e.exists
  change δ ≤ x.seq n + -x.seq n at hn
  rw [RealAnalysis.add_neg] at hn
  exact RealAnalysis.lt_irrefl 0 (lt_of_lt_of_le hδ hn)

protected theorem lt_trans (x y z : ℝ) : Real.lt x y → Real.lt y z → Real.lt x z := by
  real_ind [x, y, z]
  intro h₁ h₂
  rw [lt_mk] at *
  exact pos_of_eq (fun n => by
    show (z.seq n + -y.seq n) + (y.seq n + -x.seq n) = z.seq n + -x.seq n; oring) (pos_add h₂ h₁)

protected theorem lt_asymm (x y : ℝ) : Real.lt x y → ¬ Real.lt y x := by
  real_ind [x, y]
  intro h₁ h₂
  rw [lt_mk] at *
  exact not_pos_and_pos_neg h₁ (pos_of_eq (fun n => by
    show x.seq n + -y.seq n = -(y.seq n + -x.seq n); oring) h₂)

protected theorem lt_trichotomy (x y : ℝ) : Real.lt x y ∨ x = y ∨ Real.lt y x := by
  real_ind [x, y]
  rw [lt_mk, lt_mk]
  rcases trichotomy (CauSeq.add y (CauSeq.neg x)) with h | h | h
  · exact Or.inl h
  · right; left
    apply Quotient.sound
    intro ε hε
    exact (h ε hε).mono fun n hn => by
      change |y.seq n + -x.seq n - 0| < ε at hn
      show |x.seq n - y.seq n| < ε
      have e : x.seq n - y.seq n = -(y.seq n + -x.seq n - 0) := by oring
      rw [e, abs_neg]; exact hn
  · right; right
    exact pos_of_eq (fun n => by show -(y.seq n + -x.seq n) = x.seq n + -y.seq n; oring) h

protected theorem le_refl (x : ℝ) : Real.le x x := Or.inr rfl

protected theorem le_trans (x y z : ℝ) : Real.le x y → Real.le y z → Real.le x z := by
  rintro (h₁ | rfl) (h₂ | rfl)
  · exact Or.inl (Real.lt_trans _ _ _ h₁ h₂)
  · exact Or.inl h₁
  · exact Or.inl h₂
  · exact Or.inr rfl

protected theorem le_antisymm (x y : ℝ) : Real.le x y → Real.le y x → x = y := by
  rintro (h₁ | rfl) (h₂ | h₂)
  · exact absurd h₂ (Real.lt_asymm _ _ h₁)
  · exact h₂.symm
  · rfl
  · rfl

protected theorem le_total (x y : ℝ) : Real.le x y ∨ Real.le y x := by
  rcases Real.lt_trichotomy x y with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inl h)

protected theorem lt_iff_le_not_le (x y : ℝ) : Real.lt x y ↔ Real.le x y ∧ ¬ Real.le y x := by
  constructor
  · intro h
    refine ⟨Or.inl h, ?_⟩
    rintro (h' | rfl)
    · exact Real.lt_asymm _ _ h h'
    · exact Real.lt_irrefl _ h
  · rintro ⟨h₁ | rfl, h₂⟩
    · exact h₁
    · exact absurd (Real.le_refl _) h₂

protected theorem add_le_add_left (x y z : ℝ) : Real.le x y → Real.le (Real.add z x) (Real.add z y) := by
  rintro (h | rfl)
  · left
    real_ind [x, y, z]
    rw [lt_mk] at *
    exact pos_of_eq (fun n => by
      show y.seq n + -x.seq n = z.seq n + y.seq n + -(z.seq n + x.seq n); oring) h
  · exact Or.inr rfl

protected theorem mul_nonneg (x y : ℝ) : Real.le Real.zero x → Real.le Real.zero y →
    Real.le Real.zero (Real.mul x y) := by
  rintro (h₁ | rfl) (h₂ | rfl)
  · left
    real_ind [x, y]
    change CauSeq.Pos _ at h₁ h₂; change CauSeq.Pos _
    have p₁ : CauSeq.Pos x := pos_of_eq (fun n => by show x.seq n + -0 = x.seq n; oring) h₁
    have p₂ : CauSeq.Pos y := pos_of_eq (fun n => by show y.seq n + -0 = y.seq n; oring) h₂
    exact pos_of_eq (fun n => by show x.seq n * y.seq n = x.seq n * y.seq n + -0; oring) (pos_mul p₁ p₂)
  · right; real_ind [x]
    show ofCauSeq (const 0) = ofCauSeq (CauSeq.mul x (const 0))
    exact sound_of_eq fun n => by show (0 : ℚ) = x.seq n * 0; oring
  · right; real_ind [y]
    show ofCauSeq (const 0) = ofCauSeq (CauSeq.mul (const 0) y)
    exact sound_of_eq fun n => by show (0 : ℚ) = 0 * y.seq n; oring
  · right
    show ofCauSeq (const 0) = ofCauSeq (CauSeq.mul (const 0) (const 0))
    exact sound_of_eq fun n => by show (0 : ℚ) = 0 * 0; oring

end Real

/-- **ℝ is an ordered field.** -/
noncomputable instance Real.orderedField : OrderedField ℝ where
  add := Real.add
  mul := Real.mul
  neg := Real.neg
  inv := Real.inv
  le := Real.le
  lt := Real.lt
  zero := Real.zero
  one := Real.one
  add_assoc := Real.add_assoc
  add_comm := Real.add_comm
  add_zero := Real.add_zero
  add_neg := Real.add_neg
  mul_assoc := Real.mul_assoc
  mul_comm := Real.mul_comm
  mul_one := Real.mul_one
  mul_add := Real.mul_add
  mul_inv := Real.mul_inv
  inv_zero := Real.inv_zero
  zero_ne_one := Real.zero_ne_one
  le_refl := Real.le_refl
  le_trans := Real.le_trans
  le_antisymm := Real.le_antisymm
  le_total := Real.le_total
  lt_iff_le_not_le := Real.lt_iff_le_not_le
  add_le_add_left := Real.add_le_add_left
  mul_nonneg := Real.mul_nonneg

namespace Real
open CauSeq

/-! ### Rationals inside the reals -/

/-- The embedding `ℚ → ℝ` (constant sequences). -/
def ofRat (q : ℚ) : ℝ := ofCauSeq (const q)

theorem ofCauSeq_add (f g : CauSeq) : ofCauSeq f + ofCauSeq g = ofCauSeq (CauSeq.add f g) := rfl
theorem ofCauSeq_mul (f g : CauSeq) : ofCauSeq f * ofCauSeq g = ofCauSeq (CauSeq.mul f g) := rfl
theorem ofCauSeq_neg (f : CauSeq) : -ofCauSeq f = ofCauSeq (CauSeq.neg f) := rfl
theorem ofCauSeq_sub (f g : CauSeq) :
    ofCauSeq f - ofCauSeq g = ofCauSeq (CauSeq.add f (CauSeq.neg g)) := rfl

theorem zero_def : (0 : ℝ) = ofRat 0 := rfl
theorem one_def : (1 : ℝ) = ofRat 1 := rfl

theorem ofRat_add (p q : ℚ) : ofRat (p + q) = ofRat p + ofRat q := rfl
theorem ofRat_neg (q : ℚ) : ofRat (-q) = -ofRat q := rfl
theorem ofRat_sub (p q : ℚ) : ofRat (p - q) = ofRat p - ofRat q := rfl
theorem ofRat_mul (p q : ℚ) : ofRat (p * q) = ofRat p * ofRat q := rfl

theorem ofRat_natCast (n : Nat) : ofRat (n : ℚ) = (n : ℝ) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [natCast_succ, natCast_succ, ofRat_add, ih]; rfl

/-- `0 < ofCauSeq f` iff `f` is positive. -/
theorem pos_iff (f : CauSeq) : 0 < ofCauSeq f ↔ CauSeq.Pos f := by
  show Real.lt (ofCauSeq (const 0)) (ofCauSeq f) ↔ _
  rw [lt_mk]
  exact ⟨pos_of_eq fun n => by show f.seq n + -0 = f.seq n; oring,
    pos_of_eq fun n => by show f.seq n = f.seq n + -0; oring⟩

theorem ofRat_pos {q : ℚ} : 0 < ofRat q ↔ 0 < q := by
  rw [ofRat, pos_iff]
  constructor
  · rintro ⟨δ, hδ, e⟩
    obtain ⟨n, hn⟩ := e.exists
    exact lt_of_lt_of_le hδ hn
  · intro h; exact ⟨q, h, eventually_of_forall fun _ => RealAnalysis.le_refl q⟩

theorem ofRat_lt {p q : ℚ} : ofRat p < ofRat q ↔ p < q := by
  rw [← sub_pos, ← ofRat_sub, ofRat_pos, sub_pos]

theorem ofRat_le {p q : ℚ} : ofRat p ≤ ofRat q ↔ p ≤ q := by
  rw [← not_lt, ← not_lt, ofRat_lt]

theorem ofRat_inj {p q : ℚ} : ofRat p = ofRat q ↔ p = q :=
  ⟨fun h => RealAnalysis.le_antisymm (ofRat_le.mp (le_of_eq h)) (ofRat_le.mp (ge_of_eq h)),
    fun h => h ▸ rfl⟩

/-- If a Cauchy sequence is eventually `≤ q`, its limit is `≤ q`. -/
theorem le_ofRat_of_eventually {f : CauSeq} {q : ℚ} (h : Eventually fun n => f.seq n ≤ q) :
    ofCauSeq f ≤ ofRat q := by
  by_contra hlt
  have := (pos_iff _).mp (sub_pos.mpr (not_le.mp hlt))
  obtain ⟨δ, hδ, e⟩ := this
  obtain ⟨n, a, b⟩ := (e.and h).exists
  change δ ≤ f.seq n + -q at a
  olinarith

/-- If a Cauchy sequence is eventually `≥ q`, its limit is `≥ q`. -/
theorem ofRat_le_of_eventually {f : CauSeq} {q : ℚ} (h : Eventually fun n => q ≤ f.seq n) :
    ofRat q ≤ ofCauSeq f := by
  have : ofCauSeq (CauSeq.neg f) ≤ ofRat (-q) :=
    le_ofRat_of_eventually (h.mono fun n hn => by show -f.seq n ≤ -q; exact neg_le_neg hn)
  rw [← ofCauSeq_neg, ofRat_neg] at this
  exact neg_le_neg_iff.mp this

/-- **Approximation.** A real number is the limit of its defining rational sequence:
eventually `|x - f n| ≤ ε`. -/
theorem approx (f : CauSeq) {ε : ℚ} (hε : 0 < ε) :
    Eventually fun n => |ofCauSeq f - ofRat (f.seq n)| ≤ ofRat ε := by
  obtain ⟨N, hN⟩ := f.cauchy ε hε
  refine ⟨N, fun n hn => ?_⟩
  show |ofCauSeq f - ofRat (f.seq n)| ≤ ofRat ε
  have key : ofCauSeq f - ofRat (f.seq n) = ofCauSeq (CauSeq.add f (CauSeq.neg (const (f.seq n)))) := rfl
  rw [key]
  apply abs_le_of
  · apply le_ofRat_of_eventually
    refine ⟨N, fun m hm => ?_⟩
    show f.seq m + -f.seq n ≤ ε
    exact le_trans (le_abs_self _) (le_of_lt (hN m hm n hn))
  · rw [ofCauSeq_neg]
    have : ofCauSeq (CauSeq.neg (CauSeq.add f (CauSeq.neg (const (f.seq n))))) ≤ ofRat ε := by
      apply le_ofRat_of_eventually
      refine ⟨N, fun m hm => ?_⟩
      show -(f.seq m + -f.seq n) ≤ ε
      exact le_trans (neg_le_abs _) (le_of_lt (hN m hm n hn))
    exact this

/-- Every real number lies strictly below some rational. -/
theorem exists_rat_gt (x : ℝ) : ∃ q : ℚ, x < ofRat q := by
  obtain ⟨f, rfl⟩ := exists_rep x
  obtain ⟨B, _, hB⟩ := f.bounded
  refine ⟨B + 1, lt_of_le_of_lt (le_ofRat_of_eventually (eventually_of_forall fun n =>
    le_trans (le_abs_self _) (hB n))) (ofRat_lt.mpr (lt_add_of_pos_right B zero_lt_one))⟩

/-- Every real number lies strictly above some rational. -/
theorem exists_rat_lt (x : ℝ) : ∃ q : ℚ, ofRat q < x := by
  obtain ⟨q, hq⟩ := exists_rat_gt (-x)
  exact ⟨-q, by rw [ofRat_neg]; exact neg_lt.mp hq⟩

/-- Between `0` and a positive real there is a positive rational. -/
theorem exists_pos_rat_lt {x : ℝ} (hx : 0 < x) : ∃ q : ℚ, 0 < q ∧ ofRat q < x := by
  obtain ⟨f, rfl⟩ := exists_rep x
  obtain ⟨δ, hδ, e⟩ := (pos_iff f).mp hx
  refine ⟨δ / 2, half_pos hδ, lt_of_lt_of_le (ofRat_lt.mpr (half_lt_self hδ)) ?_⟩
  exact ofRat_le_of_eventually e

end Real
end RealAnalysis
