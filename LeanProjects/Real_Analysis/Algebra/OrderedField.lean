/-
# Ordered fields, from scratch

We introduce our *own* notion of an ordered field (no Mathlib, no core algebraic
hierarchy) and derive the elementary algebra and order lemmas that the rest of the
library relies on.  Both `ℚ` (built from `Int`) and `ℝ` (built from Cauchy sequences
of `ℚ`) will be instances of this class, so every lemma here is proved once and used
twice.
-/

/-- Proof by contradiction (core Lean has no `by_contra`). -/
macro "by_contra " h:ident : tactic =>
  `(tactic| refine Classical.byContradiction (fun $h => ?_))

namespace RealAnalysis

/-- An ordered field: a field with a total order compatible with `+` and `*`.
Division by zero is a junk value (`0⁻¹ = 0`). -/
class OrderedField (α : Type) extends Add α, Mul α, Neg α, Inv α, LE α, LT α where
  zero : α
  one : α
  add_assoc : ∀ a b c : α, a + b + c = a + (b + c)
  add_comm : ∀ a b : α, a + b = b + a
  add_zero : ∀ a : α, a + zero = a
  add_neg : ∀ a : α, a + -a = zero
  mul_assoc : ∀ a b c : α, a * b * c = a * (b * c)
  mul_comm : ∀ a b : α, a * b = b * a
  mul_one : ∀ a : α, a * one = a
  mul_add : ∀ a b c : α, a * (b + c) = a * b + a * c
  mul_inv : ∀ a : α, a ≠ zero → a * a⁻¹ = one
  inv_zero : zero⁻¹ = zero
  zero_ne_one : zero ≠ one
  le_refl : ∀ a : α, a ≤ a
  le_trans : ∀ a b c : α, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ a b : α, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : α, a ≤ b ∨ b ≤ a
  lt_iff_le_not_le : ∀ a b : α, a < b ↔ a ≤ b ∧ ¬ b ≤ a
  add_le_add_left : ∀ a b c : α, a ≤ b → c + a ≤ c + b
  mul_nonneg : ∀ a b : α, zero ≤ a → zero ≤ b → zero ≤ a * b

namespace OrderedField
variable {α : Type} [OrderedField α]

/-- The canonical map `ℕ → α`. -/
def natCast : Nat → α
  | 0 => zero
  | 1 => one
  | n + 2 => natCast (n + 1) + one

instance : NatCast α := ⟨natCast⟩
instance instOfNat (n : Nat) : OfNat α n := ⟨natCast n⟩
instance : Sub α := ⟨fun a b => a + -b⟩
instance : Div α := ⟨fun a b => a * b⁻¹⟩

/-- Natural-number powers. -/
def npow (a : α) : Nat → α
  | 0 => 1
  | n + 1 => npow a n * a

instance : NatPow α := ⟨npow⟩

open Classical in
noncomputable instance : Max α := ⟨fun a b => if a ≤ b then b else a⟩
open Classical in
noncomputable instance : Min α := ⟨fun a b => if a ≤ b then a else b⟩

end OrderedField

open OrderedField

section Lemmas
variable {α : Type} [OrderedField α]

/-! ### The axioms, restated with numerals -/

theorem add_assoc (a b c : α) : a + b + c = a + (b + c) := OrderedField.add_assoc a b c
theorem add_comm (a b : α) : a + b = b + a := OrderedField.add_comm a b
@[simp] theorem add_zero (a : α) : a + 0 = a := OrderedField.add_zero a
@[simp] theorem add_neg (a : α) : a + -a = 0 := OrderedField.add_neg a
theorem mul_assoc (a b c : α) : a * b * c = a * (b * c) := OrderedField.mul_assoc a b c
theorem mul_comm (a b : α) : a * b = b * a := OrderedField.mul_comm a b
@[simp] theorem mul_one (a : α) : a * 1 = a := OrderedField.mul_one a
theorem mul_add (a b c : α) : a * (b + c) = a * b + a * c := OrderedField.mul_add a b c
theorem mul_inv {a : α} (h : a ≠ 0) : a * a⁻¹ = 1 := OrderedField.mul_inv a h
@[simp] theorem inv_zero : (0 : α)⁻¹ = 0 := OrderedField.inv_zero
theorem zero_ne_one : (0 : α) ≠ 1 := OrderedField.zero_ne_one
@[simp] theorem le_refl (a : α) : a ≤ a := OrderedField.le_refl a
theorem le_trans {a b c : α} (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c := OrderedField.le_trans a b c h₁ h₂
theorem le_antisymm {a b : α} (h₁ : a ≤ b) (h₂ : b ≤ a) : a = b := OrderedField.le_antisymm a b h₁ h₂
theorem le_total (a b : α) : a ≤ b ∨ b ≤ a := OrderedField.le_total a b
theorem lt_iff_le_not_le {a b : α} : a < b ↔ a ≤ b ∧ ¬ b ≤ a := OrderedField.lt_iff_le_not_le a b
theorem add_le_add_left {a b : α} (h : a ≤ b) (c : α) : c + a ≤ c + b := OrderedField.add_le_add_left a b c h
theorem mul_nonneg {a b : α} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := OrderedField.mul_nonneg a b ha hb

theorem sub_eq_add_neg (a b : α) : a - b = a + -b := rfl
theorem div_eq_mul_inv (a b : α) : a / b = a * b⁻¹ := rfl

/-! ### Additive group -/

@[simp] theorem zero_add (a : α) : 0 + a = a := by rw [add_comm, add_zero]
@[simp] theorem neg_add_cancel (a : α) : -a + a = 0 := by rw [add_comm, add_neg]

theorem add_left_comm (a b c : α) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]

theorem add_right_comm (a b c : α) : a + b + c = a + c + b := by
  rw [add_assoc, add_comm b c, ← add_assoc]

@[simp] theorem neg_add_cancel_left (a b : α) : -a + (a + b) = b := by
  rw [← add_assoc, neg_add_cancel, zero_add]

@[simp] theorem add_neg_cancel_left (a b : α) : a + (-a + b) = b := by
  rw [← add_assoc, add_neg, zero_add]

@[simp] theorem add_neg_cancel_right (a b : α) : a + b + -b = a := by
  rw [add_assoc, add_neg, add_zero]

@[simp] theorem neg_add_cancel_right (a b : α) : a + -b + b = a := by
  rw [add_assoc, neg_add_cancel, add_zero]

theorem add_left_cancel {a b c : α} (h : a + b = a + c) : b = c := by
  rw [← neg_add_cancel_left a b, h, neg_add_cancel_left]

theorem add_right_cancel {a b c : α} (h : a + c = b + c) : a = b := by
  rw [← add_neg_cancel_right a c, h, add_neg_cancel_right]

theorem add_left_cancel_iff {a b c : α} : a + b = a + c ↔ b = c :=
  ⟨add_left_cancel, fun h => by rw [h]⟩

theorem add_right_cancel_iff {a b c : α} : a + c = b + c ↔ a = b :=
  ⟨add_right_cancel, fun h => by rw [h]⟩

theorem eq_neg_of_add_eq_zero {a b : α} (h : a + b = 0) : a = -b := by
  apply add_right_cancel (c := b); rw [h, neg_add_cancel]

theorem neg_eq_of_add_eq_zero {a b : α} (h : a + b = 0) : -a = b := by
  apply add_left_cancel (a := a); rw [h, add_neg]

@[simp] theorem neg_neg (a : α) : -(-a) = a := neg_eq_of_add_eq_zero (neg_add_cancel a)

@[simp] theorem neg_zero : -(0 : α) = 0 := neg_eq_of_add_eq_zero (add_zero 0)

theorem neg_add (a b : α) : -(a + b) = -a + -b := by
  apply neg_eq_of_add_eq_zero
  rw [add_assoc, add_left_comm b, add_neg, add_zero, add_neg]

theorem neg_inj {a b : α} (h : -a = -b) : a = b := by
  rw [← neg_neg a, h, neg_neg]

@[simp] theorem neg_eq_zero {a : α} : -a = 0 ↔ a = 0 :=
  ⟨fun h => by rw [← neg_neg a, h, neg_zero], fun h => by rw [h, neg_zero]⟩

@[simp] theorem sub_self (a : α) : a - a = 0 := add_neg a
@[simp] theorem sub_zero (a : α) : a - 0 = a := by rw [sub_eq_add_neg, neg_zero, add_zero]
@[simp] theorem zero_sub (a : α) : 0 - a = -a := zero_add _
@[simp] theorem sub_add_cancel (a b : α) : a - b + b = a := neg_add_cancel_right a b
@[simp] theorem add_sub_cancel (a b : α) : a + b - b = a := add_neg_cancel_right a b
@[simp] theorem add_sub_cancel_left (a b : α) : a + b - a = b := by
  rw [add_comm, add_sub_cancel]
@[simp] theorem sub_add_cancel_left (a b : α) : a - (a + b) = -b := by
  rw [sub_eq_add_neg, neg_add, add_neg_cancel_left]

theorem neg_sub (a b : α) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, sub_eq_add_neg]

theorem sub_sub (a b c : α) : a - b - c = a - (b + c) := by
  simp only [sub_eq_add_neg, neg_add, add_assoc]

theorem sub_add (a b c : α) : a - b + c = a - (b - c) := by
  simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]

theorem add_sub_assoc (a b c : α) : a + b - c = a + (b - c) := add_assoc _ _ _

theorem sub_sub_cancel (a b : α) : a - (a - b) = b := by
  rw [← sub_add, sub_self, zero_add]

theorem sub_add_sub_cancel (a b c : α) : a - b + (b - c) = a - c := by
  rw [← add_sub_assoc, sub_add_cancel]

theorem sub_sub_sub_cancel_right (a b c : α) : a - c - (b - c) = a - b := by
  rw [sub_sub, ← add_sub_assoc, add_comm c b, add_sub_cancel]

theorem eq_of_sub_eq_zero {a b : α} (h : a - b = 0) : a = b := by
  rw [← sub_add_cancel a b, h, zero_add]

theorem sub_eq_zero {a b : α} : a - b = 0 ↔ a = b :=
  ⟨eq_of_sub_eq_zero, fun h => by rw [h, sub_self]⟩

theorem sub_eq_iff_eq_add {a b c : α} : a - b = c ↔ a = c + b :=
  ⟨fun h => by rw [← h, sub_add_cancel], fun h => by rw [h, add_sub_cancel]⟩

theorem eq_sub_iff_add_eq {a b c : α} : a = b - c ↔ a + c = b :=
  ⟨fun h => by rw [h, sub_add_cancel], fun h => by rw [← h, add_sub_cancel]⟩

theorem add_sub_add_right_eq_sub (a b c : α) : a + c - (b + c) = a - b := by
  rw [sub_eq_add_neg, neg_add, add_assoc, add_left_comm c, add_neg, add_zero, sub_eq_add_neg]

theorem add_sub_add_left_eq_sub (a b c : α) : c + a - (c + b) = a - b := by
  rw [add_comm c a, add_comm c b, add_sub_add_right_eq_sub]

theorem sub_right_comm (a b c : α) : a - b - c = a - c - b := add_right_comm _ _ _

theorem neg_add_eq_sub (a b : α) : -a + b = b - a := add_comm _ _

/-! ### Multiplication -/

@[simp] theorem one_mul (a : α) : 1 * a = a := by rw [mul_comm, mul_one]

theorem add_mul (a b c : α) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

@[simp] theorem mul_zero (a : α) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by rw [← mul_add, add_zero, add_zero]
  exact add_left_cancel h

@[simp] theorem zero_mul (a : α) : 0 * a = 0 := by rw [mul_comm, mul_zero]

theorem mul_left_comm (a b c : α) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

theorem mul_right_comm (a b c : α) : a * b * c = a * c * b := by
  rw [mul_assoc, mul_comm b c, ← mul_assoc]

theorem neg_mul (a b : α) : -a * b = -(a * b) := by
  apply eq_neg_of_add_eq_zero; rw [← add_mul, neg_add_cancel, zero_mul]

theorem mul_neg (a b : α) : a * -b = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_mul_neg (a b : α) : -a * -b = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem neg_one_mul (a : α) : -1 * a = -a := by rw [neg_mul, one_mul]

theorem mul_sub (a b c : α) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, mul_add, mul_neg]; rfl

theorem sub_mul (a b c : α) : (a - b) * c = a * c - b * c := by
  rw [mul_comm, mul_sub, mul_comm c a, mul_comm c b]

theorem mul_inv_cancel_right {a : α} (b : α) (h : a ≠ 0) : b * a * a⁻¹ = b := by
  rw [mul_assoc, mul_inv h, mul_one]

theorem inv_mul {a : α} (h : a ≠ 0) : a⁻¹ * a = 1 := by rw [mul_comm, mul_inv h]

theorem mul_eq_zero {a b : α} : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      rw [← one_mul b, ← inv_mul ha, mul_assoc, h, mul_zero]
  · rintro (h | h) <;> simp [h]

theorem mul_ne_zero {a b : α} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h; rcases mul_eq_zero.mp h with h | h <;> contradiction

theorem one_ne_zero : (1 : α) ≠ 0 := fun h => zero_ne_one h.symm

theorem inv_ne_zero {a : α} (h : a ≠ 0) : a⁻¹ ≠ 0 := by
  intro h'; apply @one_ne_zero α; rw [← mul_inv h, h', mul_zero]

theorem eq_inv_of_mul_eq_one {a b : α} (h : a * b = 1) : b = a⁻¹ := by
  have ha : a ≠ 0 := by intro h0; rw [h0, zero_mul] at h; exact zero_ne_one h
  rw [← one_mul b, ← inv_mul ha, mul_assoc, h, mul_one]

@[simp] theorem inv_inv (a : α) : a⁻¹⁻¹ = a := by
  by_cases h : a = 0
  · rw [h, inv_zero, inv_zero]
  · exact (eq_inv_of_mul_eq_one (inv_mul h)).symm

@[simp] theorem inv_one : (1 : α)⁻¹ = 1 := (eq_inv_of_mul_eq_one (mul_one 1)).symm

theorem mul_inv_rev (a b : α) : (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  by_cases ha : a = 0
  · rw [ha, zero_mul, inv_zero, zero_mul]
  by_cases hb : b = 0
  · rw [hb, mul_zero, inv_zero, mul_zero]
  symm; apply eq_inv_of_mul_eq_one
  rw [mul_assoc, mul_left_comm b, mul_inv hb, mul_one, mul_inv ha]

theorem neg_inv (a : α) : (-a)⁻¹ = -a⁻¹ := by
  by_cases ha : a = 0
  · rw [ha, neg_zero, inv_zero, neg_zero]
  symm; apply eq_inv_of_mul_eq_one; rw [neg_mul_neg, mul_inv ha]

@[simp] theorem div_one (a : α) : a / 1 = a := by rw [div_eq_mul_inv, inv_one, mul_one]
@[simp] theorem zero_div (a : α) : 0 / a = 0 := zero_mul _
@[simp] theorem div_zero (a : α) : a / 0 = 0 := by rw [div_eq_mul_inv, inv_zero, mul_zero]
theorem div_self {a : α} (h : a ≠ 0) : a / a = 1 := mul_inv h
theorem one_div (a : α) : 1 / a = a⁻¹ := one_mul _

theorem div_mul_cancel (a : α) {b : α} (h : b ≠ 0) : a / b * b = a := by
  rw [div_eq_mul_inv, mul_assoc, inv_mul h, mul_one]

theorem mul_div_cancel (a : α) {b : α} (h : b ≠ 0) : a * b / b = a := by
  rw [div_eq_mul_inv, mul_assoc, mul_inv h, mul_one]

theorem mul_div_cancel_left (a : α) {b : α} (h : b ≠ 0) : b * a / b = a := by
  rw [mul_comm, mul_div_cancel a h]

theorem mul_div_assoc (a b c : α) : a * b / c = a * (b / c) := mul_assoc _ _ _

theorem div_add_div_same (a b c : α) : a / c + b / c = (a + b) / c := by
  simp only [div_eq_mul_inv, add_mul]

theorem div_sub_div_same (a b c : α) : a / c - b / c = (a - b) / c := by
  simp only [div_eq_mul_inv, sub_mul]

theorem neg_div (a b : α) : -a / b = -(a / b) := neg_mul _ _

theorem div_div (a b c : α) : a / b / c = a / (b * c) := by
  simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]

theorem div_mul_eq_mul_div (a b c : α) : a / b * c = a * c / b := by
  simp only [div_eq_mul_inv, mul_assoc, mul_comm b⁻¹ c]

theorem eq_div_iff {a b c : α} (hc : c ≠ 0) : a = b / c ↔ a * c = b := by
  constructor
  · intro h; rw [h, div_mul_cancel _ hc]
  · intro h; rw [← h, mul_div_cancel _ hc]

theorem div_eq_iff {a b c : α} (hc : c ≠ 0) : b / c = a ↔ b = a * c := by
  constructor
  · intro h; rw [← h, div_mul_cancel _ hc]
  · intro h; rw [h, mul_div_cancel _ hc]

/-! ### Numerals -/

theorem natCast_zero : ((0 : Nat) : α) = 0 := rfl
theorem natCast_one : ((1 : Nat) : α) = 1 := rfl
theorem natCast_succ (n : Nat) : ((n + 1 : Nat) : α) = (n : α) + 1 := by
  cases n with
  | zero => show (1 : α) = 0 + 1; rw [zero_add]
  | succ n => rfl

theorem ofNat_eq_natCast (n : Nat) : (OfNat.ofNat n : α) = (n : α) := rfl

theorem natCast_add (m n : Nat) : ((m + n : Nat) : α) = m + n := by
  induction n with
  | zero => show ((m : Nat) : α) = m + 0; rw [add_zero]
  | succ n ih => rw [← Nat.add_assoc, natCast_succ, natCast_succ, ih, add_assoc]

theorem natCast_mul (m n : Nat) : ((m * n : Nat) : α) = m * n := by
  induction n with
  | zero => show ((0 : Nat) : α) = m * 0; rw [mul_zero]; rfl
  | succ n ih => rw [Nat.mul_succ, natCast_add, ih, natCast_succ, mul_add, mul_one]

theorem two_eq : (2 : α) = 1 + 1 := rfl
theorem three_eq : (3 : α) = 2 + 1 := rfl

theorem add_self_eq_two_mul (a : α) : a + a = 2 * a := by
  rw [two_eq, add_mul, one_mul]

/-! ### Order -/

theorem lt_irrefl (a : α) : ¬ a < a := fun h => (lt_iff_le_not_le.mp h).2 (le_refl a)

theorem le_of_lt {a b : α} (h : a < b) : a ≤ b := (lt_iff_le_not_le.mp h).1

theorem ne_of_lt {a b : α} (h : a < b) : a ≠ b := fun e => by rw [e] at h; exact lt_irrefl b h

theorem ne_of_gt {a b : α} (h : a < b) : b ≠ a := fun e => ne_of_lt h e.symm

theorem not_le {a b : α} : ¬ a ≤ b ↔ b < a := by
  constructor
  · intro h
    exact lt_iff_le_not_le.mpr ⟨(le_total a b).resolve_left h, h⟩
  · intro h h'; exact (lt_iff_le_not_le.mp h).2 h'

theorem not_lt {a b : α} : ¬ a < b ↔ b ≤ a := by
  constructor
  · intro h; by_contra h'; exact h (not_le.mp h')
  · intro h h'; exact (lt_iff_le_not_le.mp h').2 h

theorem lt_of_le_of_ne {a b : α} (h₁ : a ≤ b) (h₂ : a ≠ b) : a < b := by
  apply lt_iff_le_not_le.mpr ⟨h₁, fun h => h₂ (le_antisymm h₁ h)⟩

theorem lt_of_le_of_lt {a b c : α} (h₁ : a ≤ b) (h₂ : b < c) : a < c := by
  apply lt_iff_le_not_le.mpr ⟨le_trans h₁ (le_of_lt h₂), fun h => ?_⟩
  exact (lt_iff_le_not_le.mp h₂).2 (le_trans h h₁)

theorem lt_of_lt_of_le {a b c : α} (h₁ : a < b) (h₂ : b ≤ c) : a < c := by
  apply lt_iff_le_not_le.mpr ⟨le_trans (le_of_lt h₁) h₂, fun h => ?_⟩
  exact (lt_iff_le_not_le.mp h₁).2 (le_trans h₂ h)

theorem lt_trans {a b c : α} (h₁ : a < b) (h₂ : b < c) : a < c :=
  lt_of_lt_of_le h₁ (le_of_lt h₂)

theorem lt_asymm {a b : α} (h : a < b) : ¬ b < a := fun h' => lt_irrefl a (lt_trans h h')

theorem lt_or_le (a b : α) : a < b ∨ b ≤ a := by
  by_cases h : b ≤ a
  · exact Or.inr h
  · exact Or.inl (not_le.mp h)

theorem le_or_lt (a b : α) : a ≤ b ∨ b < a := by
  rcases lt_or_le b a with h | h
  · exact Or.inr h
  · exact Or.inl h

theorem lt_trichotomy (a b : α) : a < b ∨ a = b ∨ b < a := by
  rcases lt_or_le a b with h | h
  · exact Or.inl h
  · by_cases e : b = a
    · exact Or.inr (Or.inl e.symm)
    · exact Or.inr (Or.inr (lt_of_le_of_ne h e))

theorem eq_or_lt_of_le {a b : α} (h : a ≤ b) : a = b ∨ a < b := by
  by_cases e : a = b
  · exact Or.inl e
  · exact Or.inr (lt_of_le_of_ne h e)

instance : @Trans α α α LE.le LE.le LE.le := ⟨le_trans⟩
instance : @Trans α α α LE.le LT.lt LT.lt := ⟨lt_of_le_of_lt⟩
instance : @Trans α α α LT.lt LE.le LT.lt := ⟨lt_of_lt_of_le⟩
instance : @Trans α α α LT.lt LT.lt LT.lt := ⟨lt_trans⟩

theorem le_of_not_lt {a b : α} (h : ¬ a < b) : b ≤ a := not_lt.mp h
theorem lt_of_not_le {a b : α} (h : ¬ a ≤ b) : b < a := not_le.mp h

theorem le_of_eq {a b : α} (h : a = b) : a ≤ b := h ▸ le_refl a
theorem ge_of_eq {a b : α} (h : a = b) : b ≤ a := h ▸ le_refl a

theorem le_of_forall_lt {a b : α} (h : ∀ c, c < a → c < b) : a ≤ b := by
  by_contra h'; exact lt_irrefl _ (h _ (not_le.mp h'))

/-! ### Order and addition -/

theorem add_le_add_right {a b : α} (h : a ≤ b) (c : α) : a + c ≤ b + c := by
  rw [add_comm a, add_comm b]; exact add_le_add_left h c

theorem le_of_add_le_add_left {a b c : α} (h : c + a ≤ c + b) : a ≤ b := by
  have := add_le_add_left h (-c)
  rwa [neg_add_cancel_left, neg_add_cancel_left] at this

theorem le_of_add_le_add_right {a b c : α} (h : a + c ≤ b + c) : a ≤ b := by
  rw [add_comm a, add_comm b] at h; exact le_of_add_le_add_left h

theorem add_le_add_iff_left {a b c : α} : c + a ≤ c + b ↔ a ≤ b :=
  ⟨le_of_add_le_add_left, fun h => add_le_add_left h c⟩

theorem add_le_add_iff_right {a b c : α} : a + c ≤ b + c ↔ a ≤ b :=
  ⟨le_of_add_le_add_right, fun h => add_le_add_right h c⟩

theorem add_lt_add_left {a b : α} (h : a < b) (c : α) : c + a < c + b := by
  apply lt_iff_le_not_le.mpr ⟨add_le_add_left (le_of_lt h) c, fun h' => ?_⟩
  exact (lt_iff_le_not_le.mp h).2 (le_of_add_le_add_left h')

theorem add_lt_add_right {a b : α} (h : a < b) (c : α) : a + c < b + c := by
  rw [add_comm a, add_comm b]; exact add_lt_add_left h c

theorem lt_of_add_lt_add_left {a b c : α} (h : c + a < c + b) : a < b := by
  have := add_lt_add_left h (-c)
  rwa [neg_add_cancel_left, neg_add_cancel_left] at this

theorem lt_of_add_lt_add_right {a b c : α} (h : a + c < b + c) : a < b := by
  rw [add_comm a, add_comm b] at h; exact lt_of_add_lt_add_left h

theorem add_lt_add_iff_left {a b c : α} : c + a < c + b ↔ a < b :=
  ⟨lt_of_add_lt_add_left, fun h => add_lt_add_left h c⟩

theorem add_lt_add_iff_right {a b c : α} : a + c < b + c ↔ a < b :=
  ⟨lt_of_add_lt_add_right, fun h => add_lt_add_right h c⟩

theorem add_le_add {a b c d : α} (h₁ : a ≤ b) (h₂ : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h₁ c) (add_le_add_left h₂ b)

theorem add_lt_add {a b c d : α} (h₁ : a < b) (h₂ : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right h₁ c) (add_lt_add_left h₂ b)

theorem add_lt_add_of_lt_of_le {a b c d : α} (h₁ : a < b) (h₂ : c ≤ d) : a + c < b + d :=
  lt_of_lt_of_le (add_lt_add_right h₁ c) (add_le_add_left h₂ b)

theorem add_lt_add_of_le_of_lt {a b c d : α} (h₁ : a ≤ b) (h₂ : c < d) : a + c < b + d :=
  lt_of_le_of_lt (add_le_add_right h₁ c) (add_lt_add_left h₂ b)

theorem add_nonneg {a b : α} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have := add_le_add ha hb; rwa [add_zero] at this

theorem add_pos {a b : α} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have := add_lt_add ha hb; rwa [add_zero] at this

theorem add_pos_of_pos_of_nonneg {a b : α} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have := add_lt_add_of_lt_of_le ha hb; rwa [add_zero] at this

theorem add_pos_of_nonneg_of_pos {a b : α} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  have := add_lt_add_of_le_of_lt ha hb; rwa [add_zero] at this

theorem neg_le_neg {a b : α} (h : a ≤ b) : -b ≤ -a := by
  have := add_le_add_left (add_le_add_left h (-a)) (-b)
  rwa [neg_add_cancel, add_zero, add_left_comm, neg_add_cancel, add_zero] at this

theorem neg_lt_neg {a b : α} (h : a < b) : -b < -a := by
  have := add_lt_add_left (add_lt_add_left h (-a)) (-b)
  rwa [neg_add_cancel, add_zero, add_left_comm, neg_add_cancel, add_zero] at this

theorem neg_le_neg_iff {a b : α} : -a ≤ -b ↔ b ≤ a :=
  ⟨fun h => by have := neg_le_neg h; rwa [neg_neg, neg_neg] at this, neg_le_neg⟩

theorem neg_lt_neg_iff {a b : α} : -a < -b ↔ b < a :=
  ⟨fun h => by have := neg_lt_neg h; rwa [neg_neg, neg_neg] at this, neg_lt_neg⟩

theorem neg_nonneg {a : α} : 0 ≤ -a ↔ a ≤ 0 := by
  rw [← neg_zero, neg_le_neg_iff, neg_zero]
theorem neg_nonpos {a : α} : -a ≤ 0 ↔ 0 ≤ a := by
  rw [← neg_zero, neg_le_neg_iff, neg_zero]
theorem neg_pos {a : α} : 0 < -a ↔ a < 0 := by
  rw [← neg_zero, neg_lt_neg_iff, neg_zero]
theorem neg_neg_iff {a : α} : -a < 0 ↔ 0 < a := by
  rw [← neg_zero, neg_lt_neg_iff, neg_zero]

theorem neg_le {a b : α} : -a ≤ b ↔ -b ≤ a := by
  rw [← neg_le_neg_iff, neg_neg]
theorem le_neg {a b : α} : a ≤ -b ↔ b ≤ -a := by
  rw [← neg_le_neg_iff, neg_neg]
theorem neg_lt {a b : α} : -a < b ↔ -b < a := by
  rw [← neg_lt_neg_iff, neg_neg]
theorem lt_neg {a b : α} : a < -b ↔ b < -a := by
  rw [← neg_lt_neg_iff, neg_neg]

theorem sub_nonneg {a b : α} : 0 ≤ a - b ↔ b ≤ a := by
  rw [← add_le_add_iff_right (c := b), zero_add, sub_add_cancel]
theorem sub_pos {a b : α} : 0 < a - b ↔ b < a := by
  rw [← add_lt_add_iff_right (c := b), zero_add, sub_add_cancel]
theorem sub_nonpos {a b : α} : a - b ≤ 0 ↔ a ≤ b := by
  rw [← add_le_add_iff_right (c := b), zero_add, sub_add_cancel]
theorem sub_neg {a b : α} : a - b < 0 ↔ a < b := by
  rw [← add_lt_add_iff_right (c := b), zero_add, sub_add_cancel]

theorem sub_le_iff_le_add {a b c : α} : a - b ≤ c ↔ a ≤ c + b := by
  rw [← add_le_add_iff_right (c := b), sub_add_cancel]
theorem le_sub_iff_add_le {a b c : α} : a ≤ c - b ↔ a + b ≤ c := by
  rw [← add_le_add_iff_right (c := b), sub_add_cancel]
theorem sub_lt_iff_lt_add {a b c : α} : a - b < c ↔ a < c + b := by
  rw [← add_lt_add_iff_right (c := b), sub_add_cancel]
theorem lt_sub_iff_add_lt {a b c : α} : a < c - b ↔ a + b < c := by
  rw [← add_lt_add_iff_right (c := b), sub_add_cancel]

theorem sub_le_sub {a b c d : α} (h₁ : a ≤ b) (h₂ : c ≤ d) : a - d ≤ b - c :=
  add_le_add h₁ (neg_le_neg h₂)
theorem sub_lt_sub_right {a b : α} (h : a < b) (c : α) : a - c < b - c := add_lt_add_right h _
theorem sub_le_sub_right {a b : α} (h : a ≤ b) (c : α) : a - c ≤ b - c := add_le_add_right h _
theorem sub_lt_sub_left {a b : α} (h : a < b) (c : α) : c - b < c - a := add_lt_add_left (neg_lt_neg h) _
theorem sub_le_sub_left {a b : α} (h : a ≤ b) (c : α) : c - b ≤ c - a := add_le_add_left (neg_le_neg h) _

theorem sub_le_self {a b : α} (h : 0 ≤ b) : a - b ≤ a := by
  rw [sub_le_iff_le_add]; have := add_le_add_left h a; rwa [add_zero] at this
theorem sub_lt_self {a b : α} (h : 0 < b) : a - b < a := by
  rw [sub_lt_iff_lt_add]; have := add_lt_add_left h a; rwa [add_zero] at this
theorem lt_add_of_pos_right (a : α) {b : α} (h : 0 < b) : a < a + b := by
  have := add_lt_add_left h a; rwa [add_zero] at this
theorem le_add_of_nonneg_right (a : α) {b : α} (h : 0 ≤ b) : a ≤ a + b := by
  have := add_le_add_left h a; rwa [add_zero] at this
theorem lt_add_of_pos_left (a : α) {b : α} (h : 0 < b) : a < b + a := by
  rw [add_comm]; exact lt_add_of_pos_right a h
theorem le_add_of_nonneg_left (a : α) {b : α} (h : 0 ≤ b) : a ≤ b + a := by
  rw [add_comm]; exact le_add_of_nonneg_right a h

/-! ### Order and multiplication -/

theorem mul_le_mul_of_nonneg_left {a b c : α} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have := mul_nonneg hc (sub_nonneg.mpr h)
  rwa [mul_sub, sub_nonneg] at this

theorem mul_le_mul_of_nonneg_right {a b c : α} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a, mul_comm b]; exact mul_le_mul_of_nonneg_left h hc

theorem mul_pos {a b : α} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  lt_of_le_of_ne (mul_nonneg (le_of_lt ha) (le_of_lt hb))
    (fun h => mul_ne_zero (ne_of_gt ha) (ne_of_gt hb) h.symm)

theorem mul_lt_mul_of_pos_left {a b c : α} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  have := mul_pos hc (sub_pos.mpr h)
  rwa [mul_sub, sub_pos] at this

theorem mul_lt_mul_of_pos_right {a b c : α} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm a, mul_comm b]; exact mul_lt_mul_of_pos_left h hc

theorem mul_nonneg_of_nonpos_of_nonpos {a b : α} (ha : a ≤ 0) (hb : b ≤ 0) : 0 ≤ a * b := by
  rw [← neg_mul_neg]; exact mul_nonneg (neg_nonneg.mpr ha) (neg_nonneg.mpr hb)

theorem mul_pos_of_neg_of_neg {a b : α} (ha : a < 0) (hb : b < 0) : 0 < a * b := by
  rw [← neg_mul_neg]; exact mul_pos (neg_pos.mpr ha) (neg_pos.mpr hb)

theorem mul_nonpos_of_nonneg_of_nonpos {a b : α} (ha : 0 ≤ a) (hb : b ≤ 0) : a * b ≤ 0 := by
  rw [← neg_nonneg, ← mul_neg]; exact mul_nonneg ha (neg_nonneg.mpr hb)

theorem mul_neg_of_pos_of_neg {a b : α} (ha : 0 < a) (hb : b < 0) : a * b < 0 := by
  rw [← neg_pos, ← mul_neg]; exact mul_pos ha (neg_pos.mpr hb)

theorem mul_self_nonneg (a : α) : 0 ≤ a * a := by
  rcases le_total 0 a with h | h
  · exact mul_nonneg h h
  · exact mul_nonneg_of_nonpos_of_nonpos h h

theorem zero_lt_one : (0 : α) < 1 := by
  apply lt_of_le_of_ne _ zero_ne_one
  have := mul_self_nonneg (1 : α); rwa [mul_one] at this

theorem zero_le_one : (0 : α) ≤ 1 := le_of_lt zero_lt_one

theorem mul_le_mul {a b c d : α} (h₁ : a ≤ b) (h₂ : c ≤ d) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * d :=
  le_trans (mul_le_mul_of_nonneg_right h₁ hc) (mul_le_mul_of_nonneg_left h₂ hb)

theorem mul_lt_mul_of_le_of_lt {a b c d : α} (h₁ : a ≤ b) (h₂ : c < d) (hb : 0 < b) (hc : 0 ≤ c) :
    a * c < b * d :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_right h₁ hc) (mul_lt_mul_of_pos_left h₂ hb)

theorem le_of_mul_le_mul_left {a b c : α} (h : c * a ≤ c * b) (hc : 0 < c) : a ≤ b := by
  by_contra h'
  exact (lt_iff_le_not_le.mp (mul_lt_mul_of_pos_left (not_le.mp h') hc)).2 h

theorem le_of_mul_le_mul_right {a b c : α} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b := by
  rw [mul_comm a, mul_comm b] at h; exact le_of_mul_le_mul_left h hc

theorem lt_of_mul_lt_mul_left {a b c : α} (h : c * a < c * b) (hc : 0 ≤ c) : a < b := by
  by_contra h'
  exact (lt_iff_le_not_le.mp h).2 (mul_le_mul_of_nonneg_left (not_lt.mp h') hc)

theorem lt_of_mul_lt_mul_right {a b c : α} (h : a * c < b * c) (hc : 0 ≤ c) : a < b := by
  rw [mul_comm a, mul_comm b] at h; exact lt_of_mul_lt_mul_left h hc

theorem pos_of_mul_pos_left {a b : α} (h : 0 < a * b) (ha : 0 ≤ a) : 0 < b := by
  rcases lt_or_le 0 b with hb | hb
  · exact hb
  · exfalso; exact (lt_iff_le_not_le.mp h).2 (mul_nonpos_of_nonneg_of_nonpos ha hb)

theorem inv_pos {a : α} (h : 0 < a) : 0 < a⁻¹ := by
  apply pos_of_mul_pos_left _ (le_of_lt h)
  rw [mul_inv (ne_of_gt h)]; exact zero_lt_one

theorem inv_nonneg {a : α} (h : 0 ≤ a) : 0 ≤ a⁻¹ := by
  rcases eq_or_lt_of_le h with e | h
  · rw [← e, inv_zero]; exact le_refl 0
  · exact le_of_lt (inv_pos h)

theorem div_pos {a b : α} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := mul_pos ha (inv_pos hb)

theorem div_nonneg {a b : α} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b := mul_nonneg ha (inv_nonneg hb)

theorem lt_div_iff {a b c : α} (hc : 0 < c) : a < b / c ↔ a * c < b := by
  constructor
  · intro h; have := mul_lt_mul_of_pos_right h hc; rwa [div_mul_cancel _ (ne_of_gt hc)] at this
  · intro h; have := mul_lt_mul_of_pos_right h (inv_pos hc)
    rwa [mul_inv_cancel_right _ (ne_of_gt hc)] at this

theorem div_lt_iff {a b c : α} (hc : 0 < c) : a / c < b ↔ a < b * c := by
  constructor
  · intro h; have := mul_lt_mul_of_pos_right h hc; rwa [div_mul_cancel _ (ne_of_gt hc)] at this
  · intro h; have := mul_lt_mul_of_pos_right h (inv_pos hc)
    rwa [mul_inv_cancel_right _ (ne_of_gt hc)] at this

theorem le_div_iff {a b c : α} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  rw [← not_lt, ← not_lt, div_lt_iff hc]

theorem div_le_iff {a b c : α} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  rw [← not_lt, ← not_lt, lt_div_iff hc]

theorem div_le_div_of_le {a b c : α} (h : a ≤ b) (hc : 0 ≤ c) : a / c ≤ b / c :=
  mul_le_mul_of_nonneg_right h (inv_nonneg hc)

theorem div_lt_div_of_lt {a b c : α} (h : a < b) (hc : 0 < c) : a / c < b / c :=
  mul_lt_mul_of_pos_right h (inv_pos hc)

theorem inv_lt_inv_of_lt {a b : α} (ha : 0 < a) (h : a < b) : b⁻¹ < a⁻¹ := by
  have hb : 0 < b := lt_trans ha h
  have e1 : b⁻¹ = a * (a⁻¹ * b⁻¹) := by rw [← mul_assoc, mul_inv (ne_of_gt ha), one_mul]
  have e2 : a⁻¹ = b * (a⁻¹ * b⁻¹) := by
    rw [mul_left_comm, mul_inv (ne_of_gt hb), mul_one]
  calc b⁻¹ = a * (a⁻¹ * b⁻¹) := e1
    _ < b * (a⁻¹ * b⁻¹) := mul_lt_mul_of_pos_right h (mul_pos (inv_pos ha) (inv_pos hb))
    _ = a⁻¹ := e2.symm

theorem inv_le_inv_of_le {a b : α} (ha : 0 < a) (h : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  rcases eq_or_lt_of_le h with e | h
  · rw [e]; exact le_refl _
  · exact le_of_lt (inv_lt_inv_of_lt ha h)

theorem one_lt_two : (1 : α) < 2 := by
  rw [two_eq]; exact lt_add_of_pos_right 1 zero_lt_one

theorem two_pos : (0 : α) < 2 := lt_trans zero_lt_one one_lt_two
theorem two_ne_zero : (2 : α) ≠ 0 := ne_of_gt two_pos
theorem three_pos : (0 : α) < 3 := by
  rw [three_eq]; exact add_pos two_pos zero_lt_one

theorem add_halves (a : α) : a / 2 + a / 2 = a := by
  rw [div_add_div_same, add_self_eq_two_mul, mul_div_cancel_left _ two_ne_zero]

theorem half_pos {a : α} (h : 0 < a) : 0 < a / 2 := div_pos h two_pos

theorem half_lt_self {a : α} (h : 0 < a) : a / 2 < a := by
  have := lt_add_of_pos_right (a / 2) (half_pos h)
  rwa [add_halves] at this

theorem half_le_self {a : α} (h : 0 ≤ a) : a / 2 ≤ a := by
  rcases eq_or_lt_of_le h with e | h
  · rw [← e, zero_div]; exact le_refl 0
  · exact le_of_lt (half_lt_self h)

theorem add_thirds (a : α) : a / 3 + a / 3 + a / 3 = a := by
  rw [div_add_div_same, div_add_div_same]
  have : a + a + a = 3 * a := by rw [three_eq, two_eq, add_mul, add_mul, one_mul]
  rw [this, mul_div_cancel_left _ (ne_of_gt three_pos)]

theorem third_pos {a : α} (h : 0 < a) : 0 < a / 3 := div_pos h three_pos

theorem sq_nonneg (a : α) : 0 ≤ a * a := mul_self_nonneg a

/-- Midpoint lies strictly between. -/
theorem lt_midpoint {a b : α} (h : a < b) : a < (a + b) / 2 := by
  rw [lt_div_iff two_pos, mul_comm, ← add_self_eq_two_mul]
  exact add_lt_add_left h a

theorem midpoint_lt {a b : α} (h : a < b) : (a + b) / 2 < b := by
  rw [div_lt_iff two_pos, mul_comm, ← add_self_eq_two_mul]
  exact add_lt_add_right h b

theorem exists_between {a b : α} (h : a < b) : ∃ c, a < c ∧ c < b :=
  ⟨(a + b) / 2, lt_midpoint h, midpoint_lt h⟩

/-- `a ≤ b` whenever `a < b + ε` for every positive `ε`. -/
theorem le_of_forall_pos_lt_add {a b : α} (h : ∀ ε, 0 < ε → a < b + ε) : a ≤ b := by
  by_contra h'
  have hlt := not_le.mp h'
  have := h (a - b) (sub_pos.mpr hlt)
  rw [add_comm, sub_add_cancel] at this
  exact lt_irrefl a this

theorem le_of_forall_pos_le_add {a b : α} (h : ∀ ε, 0 < ε → a ≤ b + ε) : a ≤ b := by
  apply le_of_forall_pos_lt_add
  intro ε hε
  exact lt_of_le_of_lt (h (ε / 2) (half_pos hε)) (add_lt_add_left (half_lt_self hε) b)

/-! ### The natural numbers inside `α` -/

theorem natCast_nonneg (n : Nat) : (0 : α) ≤ n := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih => rw [natCast_succ]; exact add_nonneg ih zero_le_one

theorem natCast_succ_pos (n : Nat) : (0 : α) < ((n + 1 : Nat) : α) := by
  rw [natCast_succ]; exact add_pos_of_nonneg_of_pos (natCast_nonneg n) zero_lt_one

theorem natCast_pos {n : Nat} (h : 0 < n) : (0 : α) < n := by
  cases n with
  | zero => exact absurd h (Nat.lt_irrefl 0)
  | succ n => exact natCast_succ_pos n

theorem natCast_le_natCast {m n : Nat} (h : m ≤ n) : (m : α) ≤ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [natCast_add]; exact le_add_of_nonneg_right _ (natCast_nonneg k)

theorem natCast_lt_natCast {m n : Nat} (h : m < n) : (m : α) < n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [Nat.add_assoc, natCast_add]
  exact lt_add_of_pos_right _ (natCast_succ_pos k)

theorem natCast_le_iff {m n : Nat} : (m : α) ≤ n ↔ m ≤ n := by
  constructor
  · intro h; by_contra h'
    exact (lt_iff_le_not_le.mp (natCast_lt_natCast (α := α) (Nat.lt_of_not_le h'))).2 h
  · exact natCast_le_natCast

theorem natCast_lt_iff {m n : Nat} : (m : α) < n ↔ m < n := by
  constructor
  · intro h; by_contra h'
    exact (lt_iff_le_not_le.mp h).2 (natCast_le_natCast (Nat.le_of_not_lt h'))
  · exact natCast_lt_natCast

theorem natCast_inj {m n : Nat} : (m : α) = n ↔ m = n := by
  constructor
  · intro h
    exact Nat.le_antisymm (natCast_le_iff.mp (le_of_eq h)) (natCast_le_iff.mp (ge_of_eq h))
  · intro h; rw [h]

theorem natCast_ne_zero {n : Nat} (h : n ≠ 0) : (n : α) ≠ 0 :=
  ne_of_gt (natCast_pos (Nat.pos_of_ne_zero h))

theorem natCast_sub {m n : Nat} (h : n ≤ m) : ((m - n : Nat) : α) = m - n := by
  rw [eq_sub_iff_add_eq, ← natCast_add, Nat.sub_add_cancel h]

/-! ### Absolute value -/

open Classical in
/-- Absolute value. -/
noncomputable def abs (a : α) : α := if 0 ≤ a then a else -a

/-- `|a|` for the absolute value (no whitespace allowed inside the bars, so that
`match` alternatives `| p => …` still parse). -/
macro:max atomic("|" noWs) a:term noWs "|" : term => `(abs $a)

theorem abs_of_nonneg {a : α} (h : 0 ≤ a) : |a| = a := if_pos h
theorem abs_of_neg {a : α} (h : a < 0) : |a| = -a := if_neg (not_le.mpr h)
theorem abs_of_pos {a : α} (h : 0 < a) : |a| = a := abs_of_nonneg (le_of_lt h)
theorem abs_of_nonpos {a : α} (h : a ≤ 0) : |a| = -a := by
  rcases eq_or_lt_of_le h with e | h
  · rw [e, neg_zero, abs_of_nonneg (le_refl 0)]
  · exact abs_of_neg h

theorem abs_nonneg (a : α) : 0 ≤ |a| := by
  rcases le_or_lt 0 a with h | h
  · rw [abs_of_nonneg h]; exact h
  · rw [abs_of_neg h]; exact le_of_lt (neg_pos.mpr h)

@[simp] theorem abs_zero : |(0 : α)| = 0 := abs_of_nonneg (le_refl 0)

theorem abs_neg (a : α) : |-a| = |a| := by
  rcases lt_trichotomy a 0 with h | h | h
  · rw [abs_of_neg h, abs_of_nonneg (le_of_lt (neg_pos.mpr h))]
  · rw [h, neg_zero]
  · rw [abs_of_nonneg (le_of_lt h), abs_of_neg (neg_neg_iff.mpr h), neg_neg]

theorem le_abs_self (a : α) : a ≤ |a| := by
  rcases le_or_lt 0 a with h | h
  · rw [abs_of_nonneg h]; exact le_refl a
  · rw [abs_of_neg h]; exact le_of_lt (lt_trans h (neg_pos.mpr h))

theorem neg_abs_le (a : α) : -|a| ≤ a := by
  have := le_abs_self (-a); rw [abs_neg] at this; exact neg_le.mp this

theorem neg_le_abs (a : α) : -a ≤ |a| := by
  have := le_abs_self (-a); rwa [abs_neg] at this

theorem abs_le {a b : α} : |a| ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    exact ⟨le_trans (neg_le_neg h) (neg_abs_le a), le_trans (le_abs_self a) h⟩
  · rintro ⟨h₁, h₂⟩
    rcases le_or_lt 0 a with h | h
    · rw [abs_of_nonneg h]; exact h₂
    · rw [abs_of_neg h]; exact neg_le.mp h₁

theorem abs_lt {a b : α} : |a| < b ↔ -b < a ∧ a < b := by
  constructor
  · intro h
    exact ⟨lt_of_lt_of_le (neg_lt_neg h) (neg_abs_le a), lt_of_le_of_lt (le_abs_self a) h⟩
  · rintro ⟨h₁, h₂⟩
    rcases le_or_lt 0 a with h | h
    · rw [abs_of_nonneg h]; exact h₂
    · rw [abs_of_neg h]; exact neg_lt.mp h₁

theorem abs_le_of {a b : α} (h₁ : a ≤ b) (h₂ : -a ≤ b) : |a| ≤ b :=
  abs_le.mpr ⟨neg_le.mp h₂, h₁⟩

theorem abs_lt_of {a b : α} (h₁ : a < b) (h₂ : -a < b) : |a| < b :=
  abs_lt.mpr ⟨neg_lt.mp h₂, h₁⟩

theorem abs_sub_comm (a b : α) : |a - b| = |b - a| := by rw [← neg_sub, abs_neg]

theorem abs_add (a b : α) : |a + b| ≤ |a| + |b| := by
  apply abs_le.mpr
  constructor
  · rw [neg_add]; exact add_le_add (neg_abs_le a) (neg_abs_le b)
  · exact add_le_add (le_abs_self a) (le_abs_self b)

theorem abs_sub (a b : α) : |a - b| ≤ |a| + |b| := by
  have := abs_add a (-b); rwa [abs_neg] at this

theorem abs_sub_le (a b c : α) : |a - c| ≤ |a - b| + |b - c| := by
  have := abs_add (a - b) (b - c); rwa [sub_add_sub_cancel] at this

theorem abs_sub_lt_of {a b c ε₁ ε₂ : α} (h₁ : |a - b| < ε₁) (h₂ : |b - c| < ε₂) :
    |a - c| < ε₁ + ε₂ :=
  lt_of_le_of_lt (abs_sub_le a b c) (add_lt_add h₁ h₂)

theorem abs_abs_sub_abs_le (a b : α) : |(|a| - |b|)| ≤ |a - b| := by
  apply abs_le.mpr; constructor
  · have := abs_sub_le b a 0
    rw [sub_zero, sub_zero, abs_sub_comm] at this
    rw [neg_le, neg_sub, sub_le_iff_le_add]; exact this
  · have := abs_sub_le a b 0
    rw [sub_zero, sub_zero] at this
    rw [sub_le_iff_le_add]; exact this

theorem abs_mul (a b : α) : |a * b| = |a| * |b| := by
  rcases le_or_lt 0 a with ha | ha <;> rcases le_or_lt 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (mul_nonneg ha hb)]
  · rw [abs_of_nonneg ha, abs_of_neg hb, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (le_of_lt hb)),
      mul_neg]
  · rw [abs_of_neg ha, abs_of_nonneg hb, mul_comm, mul_comm (-a),
      abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hb (le_of_lt ha)), mul_neg]
  · rw [abs_of_neg ha, abs_of_neg hb, abs_of_nonneg (le_of_lt (mul_pos_of_neg_of_neg ha hb)),
      neg_mul_neg]

theorem abs_abs (a : α) : |(|a|)| = |a| := abs_of_nonneg (abs_nonneg a)

theorem abs_eq_zero {a : α} : |a| = 0 ↔ a = 0 := by
  constructor
  · intro h
    rcases le_or_lt 0 a with ha | ha
    · rwa [abs_of_nonneg ha] at h
    · rw [abs_of_neg ha] at h; exact neg_eq_zero.mp h
  · intro h; rw [h, abs_zero]

theorem abs_pos {a : α} (h : a ≠ 0) : 0 < |a| :=
  lt_of_le_of_ne (abs_nonneg a) (fun e => h (abs_eq_zero.mp e.symm))

theorem abs_pos_iff {a : α} : 0 < |a| ↔ a ≠ 0 :=
  ⟨fun h e => by rw [e, abs_zero] at h; exact lt_irrefl 0 h, abs_pos⟩

theorem abs_inv (a : α) : |a⁻¹| = |a|⁻¹ := by
  rcases lt_trichotomy a 0 with h | h | h
  · rw [abs_of_neg h, abs_of_neg (by
        have := inv_pos (neg_pos.mpr h); rw [neg_inv] at this; exact neg_pos.mp this), neg_inv]
  · rw [h, inv_zero, abs_zero, inv_zero]
  · rw [abs_of_nonneg (le_of_lt h), abs_of_nonneg (le_of_lt (inv_pos h))]

theorem abs_div (a b : α) : |a / b| = |a| / |b| := by
  rw [div_eq_mul_inv, abs_mul, abs_inv]; rfl

theorem abs_one : |(1 : α)| = 1 := abs_of_nonneg zero_le_one

theorem abs_natCast (n : Nat) : |(n : α)| = n := abs_of_nonneg (natCast_nonneg n)

theorem abs_sub_lt_iff {a b c : α} : |a - b| < c ↔ b - c < a ∧ a < b + c := by
  rw [abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, add_comm (-c), add_comm c]; exact Iff.rfl

theorem abs_sub_le_iff {a b c : α} : |a - b| ≤ c ↔ b - c ≤ a ∧ a ≤ b + c := by
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, add_comm (-c), add_comm c]; exact Iff.rfl

theorem abs_le_abs_of {a b : α} (h₁ : a ≤ b) (h₂ : -b ≤ a) : |a| ≤ |b| :=
  abs_le.mpr ⟨le_trans (neg_le_neg (le_abs_self b)) h₂, le_trans h₁ (le_abs_self b)⟩

/-! ### Max and min -/

open Classical in
theorem max_def (a b : α) : max a b = if a ≤ b then b else a := rfl
open Classical in
theorem min_def (a b : α) : min a b = if a ≤ b then a else b := rfl

theorem le_max_left (a b : α) : a ≤ max a b := by
  rw [max_def]; split
  · assumption
  · exact le_refl a

theorem le_max_right (a b : α) : b ≤ max a b := by
  rw [max_def]; split
  · exact le_refl b
  · next h => exact le_of_lt (not_le.mp h)

theorem max_le {a b c : α} (h₁ : a ≤ c) (h₂ : b ≤ c) : max a b ≤ c := by
  rw [max_def]; split <;> assumption

theorem max_lt {a b c : α} (h₁ : a < c) (h₂ : b < c) : max a b < c := by
  rw [max_def]; split <;> assumption

theorem min_le_left (a b : α) : min a b ≤ a := by
  rw [min_def]; split
  · exact le_refl a
  · next h => exact le_of_lt (not_le.mp h)

theorem min_le_right (a b : α) : min a b ≤ b := by
  rw [min_def]; split
  · assumption
  · exact le_refl b

theorem le_min {a b c : α} (h₁ : c ≤ a) (h₂ : c ≤ b) : c ≤ min a b := by
  rw [min_def]; split <;> assumption

theorem lt_min {a b c : α} (h₁ : c < a) (h₂ : c < b) : c < min a b := by
  rw [min_def]; split <;> assumption

theorem max_comm (a b : α) : max a b = max b a := by
  apply le_antisymm
  · exact max_le (le_max_right b a) (le_max_left b a)
  · exact max_le (le_max_right a b) (le_max_left a b)

theorem min_comm (a b : α) : min a b = min b a := by
  apply le_antisymm
  · exact le_min (min_le_right a b) (min_le_left a b)
  · exact le_min (min_le_right b a) (min_le_left b a)

theorem max_eq_left_or_right (a b : α) : max a b = a ∨ max a b = b := by
  rw [max_def]; split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem min_eq_left_or_right (a b : α) : min a b = a ∨ min a b = b := by
  rw [min_def]; split
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ### Powers -/

@[simp] theorem pow_zero (a : α) : a ^ 0 = 1 := rfl
theorem pow_succ (a : α) (n : Nat) : a ^ (n + 1) = a ^ n * a := rfl
@[simp] theorem pow_one (a : α) : a ^ 1 = a := by rw [pow_succ, pow_zero, one_mul]
theorem pow_two (a : α) : a ^ 2 = a * a := by rw [pow_succ, pow_one]

theorem pow_add (a : α) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, pow_zero, mul_one]
  | succ n ih => rw [← Nat.add_assoc, pow_succ, ih, pow_succ, mul_assoc]

theorem pow_succ' (a : α) (n : Nat) : a ^ (n + 1) = a * a ^ n := by
  rw [pow_succ, mul_comm]

theorem mul_pow (a b : α) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero, mul_one]
  | succ n ih =>
    rw [pow_succ, ih, pow_succ, pow_succ, mul_assoc, mul_assoc, mul_left_comm (b ^ n)]

theorem pow_mul (a : α) (m n : Nat) : a ^ (m * n) = (a ^ m) ^ n := by
  induction n with
  | zero => rw [Nat.mul_zero, pow_zero, pow_zero]
  | succ n ih => rw [Nat.mul_succ, pow_add, ih, pow_succ]

theorem one_pow (n : Nat) : (1 : α) ^ n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih, mul_one]

theorem zero_pow {n : Nat} (h : 0 < n) : (0 : α) ^ n = 0 := by
  cases n with
  | zero => exact absurd h (Nat.lt_irrefl 0)
  | succ n => rw [pow_succ, mul_zero]

theorem pow_nonneg {a : α} (h : 0 ≤ a) (n : Nat) : 0 ≤ a ^ n := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih => rw [pow_succ]; exact mul_nonneg ih h

theorem pow_pos {a : α} (h : 0 < a) (n : Nat) : 0 < a ^ n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih => rw [pow_succ]; exact mul_pos ih h

theorem pow_ne_zero {a : α} (h : a ≠ 0) (n : Nat) : a ^ n ≠ 0 := by
  induction n with
  | zero => exact one_ne_zero
  | succ n ih => rw [pow_succ]; exact mul_ne_zero ih h

theorem pow_le_pow_left {a b : α} (ha : 0 ≤ a) (hab : a ≤ b) (n : Nat) : a ^ n ≤ b ^ n := by
  induction n with
  | zero => exact le_refl 1
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact mul_le_mul ih hab (pow_nonneg (le_trans ha hab) n) ha

theorem abs_pow (a : α) (n : Nat) : |a ^ n| = |a| ^ n := by
  induction n with
  | zero => exact abs_one
  | succ n ih => rw [pow_succ, abs_mul, ih, pow_succ]

theorem neg_pow_two (a : α) : (-a) ^ 2 = a ^ 2 := by
  rw [pow_two, pow_two, neg_mul_neg]

theorem natCast_pow (m n : Nat) : ((m ^ n : Nat) : α) = (m : α) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.pow_succ, natCast_mul, ih, pow_succ]

/-- Bernoulli's inequality. -/
theorem one_add_mul_le_pow {x : α} (hx : 0 ≤ x) (n : Nat) : 1 + n * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => rw [natCast_zero, zero_mul, add_zero, pow_zero]; exact le_refl 1
  | succ n ih =>
    rw [pow_succ, natCast_succ]
    have h1 : 0 ≤ 1 + x := add_nonneg zero_le_one hx
    calc 1 + (n + 1) * x = (1 + n * x) + x := by rw [add_mul, one_mul, add_assoc]
      _ ≤ (1 + n * x) + x + n * x * x := le_add_of_nonneg_right _ (mul_nonneg (mul_nonneg (natCast_nonneg n) hx) hx)
      _ = (1 + n * x) * (1 + x) := by simp only [mul_add, mul_one, add_mul, one_mul, add_assoc]
      _ ≤ (1 + x) ^ n * (1 + x) := mul_le_mul_of_nonneg_right ih h1

theorem natCast_lt_two_pow (n : Nat) : (n : α) < 2 ^ n := by
  have := one_add_mul_le_pow (zero_le_one (α := α)) n
  rw [mul_one, ← two_eq] at this
  exact lt_of_lt_of_le (lt_add_of_pos_left _ zero_lt_one) this

/-! ### Finite sums `∑_{i < n} f i` -/

/-- `sumRange f n = f 0 + f 1 + ⋯ + f (n-1)`. -/
def sumRange (f : Nat → α) : Nat → α
  | 0 => 0
  | n + 1 => sumRange f n + f n

@[simp] theorem sumRange_zero (f : Nat → α) : sumRange f 0 = 0 := rfl
theorem sumRange_succ (f : Nat → α) (n : Nat) : sumRange f (n + 1) = sumRange f n + f n := rfl

theorem sumRange_add (f g : Nat → α) (n : Nat) :
    sumRange (fun i => f i + g i) n = sumRange f n + sumRange g n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sumRange_succ, sumRange_succ, sumRange_succ, ih, add_assoc, add_assoc,
      add_left_comm (f n)]

theorem sumRange_neg (f : Nat → α) (n : Nat) :
    sumRange (fun i => -f i) n = -sumRange f n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sumRange_succ, sumRange_succ, ih, neg_add]

theorem sumRange_sub (f g : Nat → α) (n : Nat) :
    sumRange (fun i => f i - g i) n = sumRange f n - sumRange g n := by
  rw [sub_eq_add_neg, ← sumRange_neg, ← sumRange_add]; rfl

theorem mul_sumRange (c : α) (f : Nat → α) (n : Nat) :
    c * sumRange f n = sumRange (fun i => c * f i) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sumRange_succ, sumRange_succ, mul_add, ih]

theorem sumRange_congr {f g : Nat → α} {n : Nat} (h : ∀ i, i < n → f i = g i) :
    sumRange f n = sumRange g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumRange_succ, sumRange_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),
      h n (Nat.lt_succ_self n)]

theorem sumRange_le_sumRange {f g : Nat → α} {n : Nat} (h : ∀ i, i < n → f i ≤ g i) :
    sumRange f n ≤ sumRange g n := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih =>
    exact add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem abs_sumRange_le (f : Nat → α) (n : Nat) :
    |sumRange f n| ≤ sumRange (fun i => |f i|) n := by
  induction n with
  | zero => rw [sumRange_zero, sumRange_zero, abs_zero]; exact le_refl 0
  | succ n ih =>
    rw [sumRange_succ, sumRange_succ]
    exact le_trans (abs_add _ _) (add_le_add_right ih _)

theorem sumRange_const (c : α) (n : Nat) : sumRange (fun _ => c) n = n * c := by
  induction n with
  | zero => rw [sumRange_zero, natCast_zero, zero_mul]
  | succ n ih => rw [sumRange_succ, ih, natCast_succ, add_mul, one_mul]

/-- Telescoping sums. -/
theorem sumRange_telescope (f : Nat → α) (n : Nat) :
    sumRange (fun i => f (i + 1) - f i) n = f n - f 0 := by
  induction n with
  | zero => rw [sumRange_zero, sub_self]
  | succ n ih => rw [sumRange_succ, ih, add_comm, sub_add_sub_cancel]

theorem sumRange_succ' (f : Nat → α) (n : Nat) :
    sumRange f (n + 1) = f 0 + sumRange (fun i => f (i + 1)) n := by
  induction n with
  | zero => rw [sumRange_succ, sumRange_zero, sumRange_zero, zero_add, add_zero]
  | succ n ih => rw [sumRange_succ, ih, sumRange_succ, add_assoc]

theorem sumRange_nonneg {f : Nat → α} (h : ∀ i, 0 ≤ f i) (n : Nat) : 0 ≤ sumRange f n := by
  induction n with
  | zero => exact le_refl 0
  | succ n ih => rw [sumRange_succ]; exact add_nonneg ih (h n)

theorem le_sumRange_of_nonneg {f : Nat → α} (h : ∀ i, 0 ≤ f i) {i n : Nat} (hi : i < n) :
    f i ≤ sumRange f n := by
  induction n with
  | zero => exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    rw [sumRange_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact le_trans (ih hi) (le_add_of_nonneg_right _ (h n))
    · exact le_add_of_nonneg_left _ (sumRange_nonneg h _)

end Lemmas

/-! ### Factorials (on `Nat`) -/

/-- `n!` -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n, 0 < fact n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

theorem fact_succ (n : Nat) : fact (n + 1) = (n + 1) * fact n := rfl

end RealAnalysis
