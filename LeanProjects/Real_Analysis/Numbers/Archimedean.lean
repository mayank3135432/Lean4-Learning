import LeanProjects.Real_Analysis.Numbers.Real

/-
# The Archimedean property and the density of ℚ in ℝ

* `Real.archimedean`: for every real `x` there is a natural number `n > x`
  (ℕ is not bounded above in ℝ);
* `Real.exists_nat_one_div_lt`: for every `ε > 0` there is `n` with `1/(n+1) < ε`;
* `Real.exists_rat_between`: between any two reals there is a rational (density of ℚ).

Consequences valid in any Archimedean ordered field are proved generically.
-/

namespace RealAnalysis

section Generic
variable {α : Type} [OrderedField α]

/-- In an Archimedean ordered field, `1/(n+1)` gets below any positive `ε`. -/
theorem exists_nat_one_div_lt (harch : ∀ x : α, ∃ n : Nat, x < n) {ε : α} (hε : 0 < ε) :
    ∃ n : Nat, 1 / ((n : α) + 1) < ε := by
  obtain ⟨n, hn⟩ := harch (1 / ε)
  refine ⟨n, ?_⟩
  have hn1 : (0 : α) < (n : α) + 1 := add_pos_of_nonneg_of_pos (natCast_nonneg n) zero_lt_one
  rw [div_lt_iff hn1]
  rw [div_lt_iff hε] at hn
  have := mul_lt_mul_of_pos_left (lt_add_of_pos_right (n : α) zero_lt_one) hε
  olinarith

/-- In an Archimedean ordered field, `D / 2ⁿ` gets below any positive `ε`. -/
theorem exists_div_two_pow_lt (harch : ∀ x : α, ∃ n : Nat, x < n) (D : α) {ε : α} (hε : 0 < ε) :
    ∃ n : Nat, D / 2 ^ n < ε := by
  obtain ⟨n, hn⟩ := harch (D / ε)
  refine ⟨n, ?_⟩
  have h2 : (0 : α) < 2 ^ n := pow_pos two_pos n
  rw [div_lt_iff h2]
  rw [div_lt_iff hε] at hn
  have := mul_lt_mul_of_pos_right (natCast_lt_two_pow (α := α) n) hε
  olinarith

/-- `D / 2ⁿ` decreases in `n` (for `D ≥ 0`). -/
theorem div_two_pow_le_div_two_pow {D : α} (hD : 0 ≤ D) {m n : Nat} (h : m ≤ n) :
    D / 2 ^ n ≤ D / 2 ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  have h1 : (1 : α) ≤ 2 ^ k := by
    have := one_add_mul_le_pow (zero_le_one (α := α)) k
    rw [← two_eq] at this
    have := natCast_nonneg (α := α) k
    olinarith
  have hm : (0 : α) < 2 ^ m := pow_pos two_pos m
  apply mul_le_mul_of_nonneg_left _ hD
  apply inv_le_inv_of_le hm
  have := mul_le_mul_of_nonneg_left h1 (le_of_lt hm)
  rwa [mul_one] at this

end Generic

namespace Real

/-- **Archimedean property.** The natural numbers are unbounded in `ℝ`. -/
theorem archimedean (x : ℝ) : ∃ n : Nat, x < n := by
  obtain ⟨q, hq⟩ := exists_rat_gt x
  obtain ⟨n, hn⟩ := Rat.exists_nat_gt q
  refine ⟨n, lt_trans hq ?_⟩
  rw [← ofRat_natCast]
  exact ofRat_lt.mpr hn

/-- **Archimedean property**, second form: `1/(n+1) < ε` for some `n`. -/
theorem exists_nat_one_div_lt {ε : ℝ} (hε : 0 < ε) : ∃ n : Nat, 1 / ((n : ℝ) + 1) < ε :=
  RealAnalysis.exists_nat_one_div_lt archimedean hε

/-- For `a > 0`, some multiple `n a` exceeds any given `b`. -/
theorem exists_nat_mul_gt {a : ℝ} (ha : 0 < a) (b : ℝ) : ∃ n : Nat, b < n * a := by
  obtain ⟨n, hn⟩ := archimedean (b / a)
  exact ⟨n, (div_lt_iff ha).mp hn⟩

theorem exists_div_two_pow_lt (D : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ n : Nat, D / 2 ^ n < ε :=
  RealAnalysis.exists_div_two_pow_lt archimedean D hε

/-- **Density of ℚ in ℝ.** Between two distinct reals lies a rational. -/
theorem exists_rat_between {x y : ℝ} (h : x < y) : ∃ q : ℚ, x < ofRat q ∧ ofRat q < y := by
  obtain ⟨f, rfl⟩ := exists_rep x
  obtain ⟨δ, hδ, hδy⟩ := exists_pos_rat_lt (sub_pos.mpr h)
  obtain ⟨n, hn⟩ := (approx f (third_pos hδ)).exists
  refine ⟨f.seq n + δ / 2, ?_, ?_⟩
  all_goals
    have r1 : δ / 3 < δ / 2 := by olinarith
    have r2 : δ / 3 + δ / 2 < δ := by olinarith
    have t1 := ofRat_lt.mpr r1
    have t2 := ofRat_lt.mpr r2
    rw [ofRat_add] at t2
    have a := abs_le.mp hn
    rw [ofRat_add]
    olinarith

/-- Density, stated with an arbitrary gap: there are rationals within `ε` of any real. -/
theorem exists_rat_near (x : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ q : ℚ, |x - ofRat q| < ε := by
  obtain ⟨q, h₁, h₂⟩ := exists_rat_between (lt_add_of_pos_right x hε)
  refine ⟨q, abs_lt.mpr ⟨?_, ?_⟩⟩ <;> olinarith

end Real
end RealAnalysis
