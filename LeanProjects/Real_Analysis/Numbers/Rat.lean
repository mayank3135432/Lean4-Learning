import LeanProjects.Real_Analysis.Algebra.Tactics

/-
# The rational numbers, from scratch

A *fraction* is a pair `num / den` of integers with `den > 0`.  Two fractions are
equivalent when `a.num * b.den = b.num * a.den`; the rationals `ℚ` are the quotient.
We lift `+ - * ⁻¹ ≤` through the quotient, prove that `ℚ` is an ordered field (our
own `OrderedField` class), and prove the Archimedean property of `ℚ`.

(Integer arithmetic is discharged with core Lean's `omega`/`grind` on `Int`.)
-/

namespace RealAnalysis

/-- A fraction `num / den` with positive denominator. -/
structure Frac where
  num : Int
  den : Int
  den_pos : 0 < den

namespace Frac

/-- Cross-multiplication equivalence of fractions. -/
def Equiv (a b : Frac) : Prop := a.num * b.den = b.num * a.den

theorem equiv_refl (a : Frac) : Equiv a a := rfl
theorem equiv_symm {a b : Frac} (h : Equiv a b) : Equiv b a := h.symm
theorem equiv_trans {a b c : Frac} (h₁ : Equiv a b) (h₂ : Equiv b c) : Equiv a c := by
  unfold Equiv at *
  have hb := b.den_pos
  have : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by grind
  exact Int.eq_of_mul_eq_mul_right (by omega) this

instance setoid : Setoid Frac := ⟨Equiv, ⟨equiv_refl, equiv_symm, equiv_trans⟩⟩

theorem equiv_def {a b : Frac} : a ≈ b ↔ a.num * b.den = b.num * a.den := Iff.rfl

def add (a b : Frac) : Frac :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩
def neg (a : Frac) : Frac := ⟨-a.num, a.den, a.den_pos⟩
def mul (a b : Frac) : Frac := ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩
def inv (a : Frac) : Frac :=
  if h : 0 < a.num then ⟨a.den, a.num, h⟩
  else if h' : a.num < 0 then ⟨-a.den, -a.num, by omega⟩
  else ⟨0, 1, by decide⟩
def le (a b : Frac) : Prop := a.num * b.den ≤ b.num * a.den

theorem add_respects {a a' b b' : Frac} (ha : a ≈ a') (hb : b ≈ b') : add a b ≈ add a' b' := by
  rw [equiv_def] at *; simp only [add]; grind

theorem neg_respects {a a' : Frac} (ha : a ≈ a') : neg a ≈ neg a' := by
  rw [equiv_def] at *; simp only [neg]; grind

theorem mul_respects {a a' b b' : Frac} (ha : a ≈ a') (hb : b ≈ b') : mul a b ≈ mul a' b' := by
  rw [equiv_def] at *; simp only [mul]; grind

theorem inv_respects {a a' : Frac} (ha : a ≈ a') : inv a ≈ inv a' := by
  rw [equiv_def] at ha
  have hd := a.den_pos
  have hd' := a'.den_pos
  -- equivalent fractions have numerators of the same sign
  have sgn₁ : 0 < a.num ↔ 0 < a'.num := by
    constructor
    · intro h; by_contra h'
      have e1 : 0 < a.num * a'.den := Int.mul_pos h hd'
      have e2 : a'.num * a.den ≤ 0 * a.den := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    · intro h; by_contra h'
      have e1 : 0 < a'.num * a.den := Int.mul_pos h hd
      have e2 : a.num * a'.den ≤ 0 * a'.den := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
  have sgn₂ : a.num < 0 ↔ a'.num < 0 := by
    constructor
    · intro h; by_contra h'
      have e1 : 0 < (-a.num) * a'.den := Int.mul_pos (by omega) hd'
      have e2 : 0 * a.den ≤ a'.num * a.den := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      rw [Int.neg_mul] at e1; omega
    · intro h; by_contra h'
      have e1 : 0 < (-a'.num) * a.den := Int.mul_pos (by omega) hd
      have e2 : 0 * a'.den ≤ a.num * a'.den := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      rw [Int.neg_mul] at e1; omega
  unfold inv
  by_cases h₁ : 0 < a.num
  · have h₁' := sgn₁.mp h₁
    rw [dif_pos h₁, dif_pos h₁', equiv_def]; simp only; grind
  · have h₁' : ¬ 0 < a'.num := fun h => h₁ (sgn₁.mpr h)
    rw [dif_neg h₁, dif_neg h₁']
    by_cases h₂ : a.num < 0
    · have h₂' := sgn₂.mp h₂
      rw [dif_pos h₂, dif_pos h₂', equiv_def]; simp only; grind
    · have h₂' : ¬ a'.num < 0 := fun h => h₂ (sgn₂.mpr h)
      rw [dif_neg h₂, dif_neg h₂']
      exact equiv_refl _

theorem le_respects {a a' b b' : Frac} (ha : a ≈ a') (hb : b ≈ b') (h : le a b) : le a' b' := by
  rw [equiv_def] at ha hb
  unfold le at *
  have hpos : 0 < a.den * b.den := Int.mul_pos a.den_pos b.den_pos
  have h1 := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos a'.den_pos b'.den_pos))
  have e1 : a.num * b.den * (a'.den * b'.den) = a'.num * b'.den * (a.den * b.den) := by grind
  have e2 : b.num * a.den * (a'.den * b'.den) = b'.num * a'.den * (a.den * b.den) := by grind
  rw [e1, e2] at h1
  exact Int.le_of_mul_le_mul_right h1 hpos

end Frac

/-- The rational numbers. -/
def Rat : Type := Quotient Frac.setoid

@[inherit_doc] notation "ℚ" => RealAnalysis.Rat

namespace Rat

/-- The rational `n / d`. -/
def mk (n d : Int) (h : 0 < d) : ℚ := Quotient.mk _ ⟨n, d, h⟩
/-- An integer, as a rational. -/
def ofInt (z : Int) : ℚ := Quotient.mk _ ⟨z, 1, by decide⟩

protected def zero : ℚ := ofInt 0
protected def one : ℚ := ofInt 1

protected def add : ℚ → ℚ → ℚ :=
  Quotient.lift₂ (fun a b => Quotient.mk Frac.setoid (Frac.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (Frac.add_respects ha hb))
protected def neg : ℚ → ℚ :=
  Quotient.lift (fun a => Quotient.mk Frac.setoid (Frac.neg a)) (fun _ _ ha => Quotient.sound (Frac.neg_respects ha))
protected def mul : ℚ → ℚ → ℚ :=
  Quotient.lift₂ (fun a b => Quotient.mk Frac.setoid (Frac.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (Frac.mul_respects ha hb))
protected def inv : ℚ → ℚ :=
  Quotient.lift (fun a => Quotient.mk Frac.setoid (Frac.inv a)) (fun _ _ ha => Quotient.sound (Frac.inv_respects ha))
protected def le : ℚ → ℚ → Prop :=
  Quotient.lift₂ Frac.le (fun _ _ _ _ ha hb =>
    propext ⟨Frac.le_respects ha hb, Frac.le_respects (Frac.equiv_symm ha) (Frac.equiv_symm hb)⟩)
protected def lt (a b : ℚ) : Prop := Rat.le a b ∧ ¬ Rat.le b a

/-! ### Field axioms -/

section Axioms
open Quotient

/-- Replace each rational variable by a representing fraction. -/
local macro "rat_ind " "[" xs:ident,* "]" : tactic => do
  let mut t ← `(tactic| skip)
  for x in xs.getElems do
    t ← `(tactic| ($t; obtain ⟨$x, hx⟩ := Quotient.exists_rep $x; subst hx))
  return t

theorem add_assoc (a b c : ℚ) : Rat.add (Rat.add a b) c = Rat.add a (Rat.add b c) := by
  rat_ind [a, b, c]; apply sound; rw [Frac.equiv_def]; simp only [Frac.add]; grind

theorem add_comm (a b : ℚ) : Rat.add a b = Rat.add b a := by
  rat_ind [a, b]; apply sound; rw [Frac.equiv_def]; simp only [Frac.add]; grind

theorem add_zero (a : ℚ) : Rat.add a Rat.zero = a := by
  rat_ind [a]; apply sound; rw [Frac.equiv_def]; simp only [Frac.add]; grind

theorem add_neg (a : ℚ) : Rat.add a (Rat.neg a) = Rat.zero := by
  rat_ind [a]; apply sound; rw [Frac.equiv_def]; simp only [Frac.add, Frac.neg]; grind

theorem mul_assoc (a b c : ℚ) : Rat.mul (Rat.mul a b) c = Rat.mul a (Rat.mul b c) := by
  rat_ind [a, b, c]; apply sound; rw [Frac.equiv_def]; simp only [Frac.mul]; grind

theorem mul_comm (a b : ℚ) : Rat.mul a b = Rat.mul b a := by
  rat_ind [a, b]; apply sound; rw [Frac.equiv_def]; simp only [Frac.mul]; grind

theorem mul_one (a : ℚ) : Rat.mul a Rat.one = a := by
  rat_ind [a]; apply sound; rw [Frac.equiv_def]; simp only [Frac.mul]; grind

theorem mul_add (a b c : ℚ) : Rat.mul a (Rat.add b c) = Rat.add (Rat.mul a b) (Rat.mul a c) := by
  rat_ind [a, b, c]; apply sound; rw [Frac.equiv_def]; simp only [Frac.mul, Frac.add]; grind

theorem eq_zero_iff (a : Frac) : (Quotient.mk Frac.setoid a : ℚ) = Rat.zero ↔ a.num = 0 := by
  constructor
  · intro h
    have := Quotient.exact h
    rw [Frac.equiv_def] at this; simp at this; exact this
  · intro h; apply sound; rw [Frac.equiv_def]; simp [h]

theorem mul_inv (a : ℚ) (h : a ≠ Rat.zero) : Rat.mul a (Rat.inv a) = Rat.one := by
  rat_ind [a]
  have hn : a.num ≠ 0 := fun e => h ((eq_zero_iff a).mpr e)
  apply sound; rw [Frac.equiv_def]
  unfold Frac.inv Frac.mul
  by_cases h₁ : 0 < a.num
  · rw [dif_pos h₁]; simp only; grind
  · rw [dif_neg h₁]
    have h₂ : a.num < 0 := by omega
    rw [dif_pos h₂]; simp only; grind

theorem inv_zero : Rat.inv Rat.zero = Rat.zero := by
  apply sound; rw [Frac.equiv_def]; unfold Frac.inv; simp

theorem zero_ne_one : Rat.zero ≠ Rat.one := by
  intro h
  have := Quotient.exact h
  rw [Frac.equiv_def] at this; simp at this

/-! ### Order axioms -/

theorem le_refl (a : ℚ) : Rat.le a a := by
  rat_ind [a]; exact Int.le_refl _

theorem le_trans (a b c : ℚ) : Rat.le a b → Rat.le b c → Rat.le a c := by
  rat_ind [a, b, c]
  intro h₁ h₂
  change Frac.le _ _ at h₁ h₂; change Frac.le _ _
  unfold Frac.le at *
  have hb := b.den_pos
  have e1 := Int.mul_le_mul_of_nonneg_right h₁ (Int.le_of_lt c.den_pos)
  have e2 := Int.mul_le_mul_of_nonneg_right h₂ (Int.le_of_lt a.den_pos)
  have : (a.num * c.den) * b.den ≤ (c.num * a.den) * b.den := by grind
  exact Int.le_of_mul_le_mul_right this hb

theorem le_antisymm (a b : ℚ) : Rat.le a b → Rat.le b a → a = b := by
  rat_ind [a, b]
  intro h₁ h₂
  change Frac.le _ _ at h₁ h₂
  unfold Frac.le at *
  apply sound; rw [Frac.equiv_def]; omega

theorem le_total (a b : ℚ) : Rat.le a b ∨ Rat.le b a := by
  rat_ind [a, b]
  show Frac.le _ _ ∨ Frac.le _ _
  unfold Frac.le; omega

theorem add_le_add_left (a b c : ℚ) : Rat.le a b → Rat.le (Rat.add c a) (Rat.add c b) := by
  rat_ind [a, b, c]
  intro h
  change Frac.le _ _ at h; change Frac.le _ _
  unfold Frac.le Frac.add at *; simp only
  have hc := c.den_pos
  have := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos hc hc))
  grind

theorem mul_nonneg (a b : ℚ) : Rat.le Rat.zero a → Rat.le Rat.zero b → Rat.le Rat.zero (Rat.mul a b) := by
  rat_ind [a, b]
  intro h₁ h₂
  change Frac.le _ _ at h₁ h₂; change Frac.le _ _
  unfold Frac.le Frac.mul at *; simp only at *
  have := Int.mul_nonneg (a := a.num) (b := b.num) (by omega) (by omega)
  omega

end Axioms

/-- **ℚ is an ordered field.** -/
instance : OrderedField ℚ where
  add := Rat.add
  mul := Rat.mul
  neg := Rat.neg
  inv := Rat.inv
  le := Rat.le
  lt := Rat.lt
  zero := Rat.zero
  one := Rat.one
  add_assoc := add_assoc
  add_comm := add_comm
  add_zero := add_zero
  add_neg := add_neg
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  mul_one := mul_one
  mul_add := mul_add
  mul_inv := mul_inv
  inv_zero := inv_zero
  zero_ne_one := zero_ne_one
  le_refl := le_refl
  le_trans := le_trans
  le_antisymm := le_antisymm
  le_total := le_total
  lt_iff_le_not_le := fun _ _ => Iff.rfl
  add_le_add_left := add_le_add_left
  mul_nonneg := mul_nonneg

/-! ### Computing with representatives -/

/-- The rational represented by a fraction. -/
def ofFrac (a : Frac) : ℚ := Quotient.mk _ a

theorem ofFrac_add (a b : Frac) : ofFrac a + ofFrac b = ofFrac (Frac.add a b) := rfl
theorem ofFrac_mul (a b : Frac) : ofFrac a * ofFrac b = ofFrac (Frac.mul a b) := rfl
theorem ofFrac_neg (a : Frac) : -ofFrac a = ofFrac (Frac.neg a) := rfl
theorem ofFrac_le (a b : Frac) : ofFrac a ≤ ofFrac b ↔ a.num * b.den ≤ b.num * a.den := Iff.rfl
theorem ofFrac_eq (a b : Frac) : ofFrac a = ofFrac b ↔ a.num * b.den = b.num * a.den :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

theorem ofInt_add (a b : Int) : ofInt (a + b) = ofInt a + ofInt b := by
  apply Quotient.sound; rw [Frac.equiv_def]; simp [Frac.add]

/-- The natural number `n`, as a rational, is the fraction `n / 1`. -/
theorem natCast_eq (n : Nat) : (n : ℚ) = ofInt n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [natCast_succ, ih]
    show ofInt n + ofInt 1 = _
    rw [← ofInt_add]; rfl

theorem ofInt_le {a b : Int} : ofInt a ≤ ofInt b ↔ a ≤ b := by
  show a * 1 ≤ b * 1 ↔ _; omega

/-- Every rational is `n / d` for integers `n`, `d > 0`. -/
theorem exists_rep (q : ℚ) : ∃ a : Frac, ofFrac a = q := Quotient.exists_rep q

/-- **Archimedean property of ℚ.** Every rational is below some natural number. -/
theorem exists_nat_gt (q : ℚ) : ∃ n : Nat, q < n := by
  obtain ⟨a, rfl⟩ := exists_rep q
  refine ⟨a.num.natAbs + 1, ?_⟩
  rw [natCast_eq]
  have hd := a.den_pos
  have h1 : 0 ≤ ((a.num.natAbs + 1 : Nat) : Int) * (a.den - 1) := Int.mul_nonneg (by omega) (by omega)
  have h2 : ((a.num.natAbs + 1 : Nat) : Int) * (a.den - 1)
      = ((a.num.natAbs + 1 : Nat) : Int) * a.den - ((a.num.natAbs + 1 : Nat) : Int) := by
    rw [Int.mul_sub, Int.mul_one]
  refine lt_iff_le_not_le.mpr ⟨?_, ?_⟩
  · show a.num * 1 ≤ ((a.num.natAbs + 1 : Nat) : Int) * a.den; omega
  · show ¬ (((a.num.natAbs + 1 : Nat) : Int) * a.den ≤ a.num * 1); omega

end Rat
end RealAnalysis
