import LeanProjects.Real_Analysis.Analysis.Differentiation

/-
# Taylor's theorem (Lagrange form of the remainder)

Let `F 0 = f, F 1 = f', F 2 = f'', …` be successive derivatives on `[a, b]`:
`HasDerivAt (F k) (F (k+1) t) t` for `k ≤ n` and `t ∈ [a, b]`.  Then for some `c ∈ (a, b)`

  `f b = ∑_{k=0}^{n} F k a / k! · (b - a)^k  +  F (n+1) c / (n+1)! · (b - a)^(n+1)`.

*Proof.*  Put `P t = ∑_{k ≤ n} F k t / k! · (b - t)^k` and
`g t = f b - P t - M (b - t)^(n+1)` with `M` chosen so that `g a = 0`.  Also `g b = 0`.
The derivative of `P` telescopes to `F (n+1) t / n! · (b - t)^n`; Rolle's theorem gives
`g' c = 0`, which pins down `M = F (n+1) c / (n+1)!`.
-/

namespace RealAnalysis
open Set

/-- `1 / k!` as a real number. -/
noncomputable def invFact (k : Nat) : ℝ := ((fact k : Nat) : ℝ)⁻¹

theorem invFact_zero : invFact 0 = 1 := by
  show ((1 : Nat) : ℝ)⁻¹ = 1; rw [natCast_one, inv_one]

theorem invFact_succ (k : Nat) : ((k : ℝ) + 1) * invFact (k + 1) = invFact k := by
  unfold invFact
  have hk : (k : ℝ) + 1 ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos (natCast_nonneg k) zero_lt_one)
  rw [fact_succ, natCast_mul, natCast_succ, mul_inv_rev, ← mul_assoc, mul_inv hk, one_mul]

theorem mul_right_cancel' {a b c : ℝ} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  rw [← mul_inv_cancel_right a hc, h, mul_inv_cancel_right b hc]

/-- Derivative of a finite sum. -/
theorem HasDerivAt.sumRange {T T' : Nat → ℝ → ℝ} {t : ℝ} :
    ∀ {m : Nat}, (∀ k, k < m → HasDerivAt (T k) (T' k t) t) →
      HasDerivAt (fun s => RealAnalysis.sumRange (fun k => T k s) m)
        (RealAnalysis.sumRange (fun k => T' k t) m) t
  | 0, _ => HasDerivAt.const 0 t
  | m + 1, h =>
    ((HasDerivAt.sumRange fun k hk => h k (Nat.lt_succ_of_lt hk)).add (h m (Nat.lt_succ_self m)))

/-- `d/dt (b - t)^(k+1) = -(k+1) (b - t)^k`. -/
theorem hasDerivAt_sub_pow (b : ℝ) (k : Nat) (t : ℝ) :
    HasDerivAt (fun s => (b - s) ^ (k + 1)) (-(((k : ℝ) + 1) * (b - t) ^ k)) t :=
  ((HasDerivAt.pow k (b - t)).comp ((HasDerivAt.const b t).sub (HasDerivAt.id t))).congr_deriv
    (by oring)

section Taylor
variable (F : Nat → ℝ → ℝ) (b : ℝ)

/-- The `k`-th Taylor term about `t`, evaluated at `b`. -/
noncomputable def taylorTerm (k : Nat) (t : ℝ) : ℝ := F k t * invFact k * (b - t) ^ k

/-- The Taylor polynomial of order `n` about `t`, evaluated at `b`. -/
noncomputable def taylorPoly (n : Nat) (t : ℝ) : ℝ := sumRange (fun k => taylorTerm F b k t) (n + 1)

/-- The quantity `F (k+1) t / k! · (b - t)^k` to which the derivatives telescope. -/
noncomputable def taylorA (k : Nat) (t : ℝ) : ℝ := F (k + 1) t * invFact k * (b - t) ^ k

/-- Derivatives of the Taylor terms. -/
noncomputable def taylorD : Nat → ℝ → ℝ
  | 0, t => taylorA F b 0 t
  | k + 1, t => taylorA F b (k + 1) t - taylorA F b k t

theorem sum_taylorD (t : ℝ) : ∀ m, sumRange (fun k => taylorD F b k t) (m + 1) = taylorA F b m t
  | 0 => by rw [sumRange_succ, sumRange_zero, zero_add]; rfl
  | m + 1 => by
    rw [sumRange_succ, sum_taylorD t m]
    show taylorA F b m t + (taylorA F b (m + 1) t - taylorA F b m t) = _
    oring

theorem taylorPoly_self (n : Nat) : taylorPoly F b n b = F 0 b := by
  unfold taylorPoly
  rw [sumRange_succ']
  have : sumRange (fun k => taylorTerm F b (k + 1) b) n = 0 := by
    rw [sumRange_congr (g := fun _ => (0 : ℝ)) fun k _ => by
      unfold taylorTerm; rw [sub_self, zero_pow (Nat.succ_pos k), mul_zero], sumRange_const, mul_zero]
  rw [this, add_zero]
  unfold taylorTerm; rw [invFact_zero, pow_zero, mul_one, mul_one]

variable {F b}

theorem hasDerivAt_taylorTerm {a : ℝ} {n : Nat}
    (hF : ∀ k, k ≤ n → ∀ t, a ≤ t → t ≤ b → HasDerivAt (F k) (F (k + 1) t) t)
    {t : ℝ} (ht₁ : a ≤ t) (ht₂ : t ≤ b) :
    ∀ k, k < n + 1 → HasDerivAt (taylorTerm F b k) (taylorD F b k t) t
  | 0, _ => by
    have h := ((hF 0 (Nat.zero_le n) t ht₁ ht₂).mul (HasDerivAt.const (invFact 0) t)).mul
      (HasDerivAt.const ((b - t) ^ 0) t)
    refine HasDerivAt.congr_fun (h.congr_deriv ?_) fun s => ?_
    · show _ = F (0 + 1) t * invFact 0 * (b - t) ^ 0; oring
    · show F 0 s * invFact 0 * (b - t) ^ 0 = F 0 s * invFact 0 * (b - s) ^ 0; rfl
  | k + 1, hk => by
    have h := ((hF (k + 1) (by omega) t ht₁ ht₂).mul (HasDerivAt.const (invFact (k + 1)) t)).mul
      (hasDerivAt_sub_pow b k t)
    refine h.congr_deriv ?_
    show _ = F (k + 1 + 1) t * invFact (k + 1) * (b - t) ^ (k + 1) - F (k + 1) t * invFact k * (b - t) ^ k
    rw [← invFact_succ k, RealAnalysis.pow_succ (b - t) k]
    oring

/-- **Taylor's theorem** with the Lagrange form of the remainder. -/
theorem taylor {a : ℝ} (n : Nat) (hab : a < b)
    (hF : ∀ k, k ≤ n → ∀ t, a ≤ t → t ≤ b → HasDerivAt (F k) (F (k + 1) t) t) :
    ∃ c, a < c ∧ c < b ∧
      F 0 b = taylorPoly F b n a + F (n + 1) c * invFact (n + 1) * (b - a) ^ (n + 1) := by
  have hba : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  have hpow : (b - a) ^ (n + 1) ≠ 0 := pow_ne_zero hba (n + 1)
  let M := (F 0 b - taylorPoly F b n a) / (b - a) ^ (n + 1)
  let g : ℝ → ℝ := fun t => F 0 b - taylorPoly F b n t - M * (b - t) ^ (n + 1)
  let g' : ℝ → ℝ := fun t => -taylorA F b n t + M * (((n : ℝ) + 1) * (b - t) ^ n)
  -- derivative of `g`
  have hg : ∀ t, a ≤ t → t ≤ b → HasDerivAt g (g' t) t := by
    intro t ht₁ ht₂
    have hP := HasDerivAt.sumRange (T := taylorTerm F b) (T' := taylorD F b) (m := n + 1)
      (hasDerivAt_taylorTerm hF ht₁ ht₂)
    have h := ((HasDerivAt.const (F 0 b) t).sub hP).sub ((hasDerivAt_sub_pow b n t).const_mul M)
    refine h.congr_deriv ?_
    rw [sum_taylorD]; oring
  have hcont : ContinuousOn g (Icc a b) := fun t ⟨h₁, h₂⟩ => (hg t h₁ h₂).continuousAt_of
  have hga : g a = 0 := by
    show F 0 b - taylorPoly F b n a - M * (b - a) ^ (n + 1) = 0
    rw [show M * (b - a) ^ (n + 1) = F 0 b - taylorPoly F b n a from div_mul_cancel _ hpow]
    oring
  have hgb : g b = 0 := by
    show F 0 b - taylorPoly F b n b - M * (b - b) ^ (n + 1) = 0
    rw [taylorPoly_self, sub_self b, zero_pow (n := n + 1) (Nat.succ_pos n)]; oring
  obtain ⟨c, hc₁, hc₂, hc⟩ := rolle hab hcont (fun t h₁ h₂ => hg t (le_of_lt h₁) (le_of_lt h₂))
    (by rw [hga, hgb])
  -- solve `g' c = 0` for `M`
  have hbc : (b - c) ^ n ≠ 0 := pow_ne_zero (ne_of_gt (sub_pos.mpr hc₂)) n
  have hn1 : (n : ℝ) + 1 ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos (natCast_nonneg n) zero_lt_one)
  have hM : M = F (n + 1) c * invFact (n + 1) := by
    have e : M * ((n : ℝ) + 1) * (b - c) ^ n
        = F (n + 1) c * invFact (n + 1) * ((n : ℝ) + 1) * (b - c) ^ n := by
      have := hc
      change -(F (n + 1) c * invFact n * (b - c) ^ n) + M * (((n : ℝ) + 1) * (b - c) ^ n) = 0 at this
      rw [← invFact_succ n] at this
      olinarith
    exact mul_right_cancel' hn1 (mul_right_cancel' hbc e)
  refine ⟨c, hc₁, hc₂, ?_⟩
  rw [← hM]
  have := hga
  change F 0 b - taylorPoly F b n a - M * (b - a) ^ (n + 1) = 0 at this
  olinarith

end Taylor
end RealAnalysis
