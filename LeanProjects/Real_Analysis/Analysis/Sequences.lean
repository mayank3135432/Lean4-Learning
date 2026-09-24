import LeanProjects.Real_Analysis.Numbers.Completeness

/-
# Sequences and their limits

* `ConvergesTo a L`: `∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - L| < ε`;
* uniqueness of limits, convergent sequences are bounded;
* the **algebraic limit theorem** (sums, products, quotients) and the
  **order limit theorem**, the squeeze theorem;
* the **Monotone Convergence Theorem**;
* subsequences, the **monotone subsequence lemma**, **Bolzano–Weierstrass**;
* Cauchy sequences and the **Cauchy criterion** (completeness in sequential form).
-/

namespace RealAnalysis

/-- The sequence `a` converges to `L`. -/
def ConvergesTo (a : Nat → ℝ) (L : ℝ) : Prop := ∀ ε, 0 < ε → ∃ N, ∀ n, N ≤ n → |a n - L| < ε

/-- The sequence `a` converges. -/
def Convergent (a : Nat → ℝ) : Prop := ∃ L, ConvergesTo a L

/-- The sequence `a` is bounded. -/
def BoundedSeq (a : Nat → ℝ) : Prop := ∃ M, ∀ n, |a n| ≤ M

namespace ConvergesTo
variable {a b c : Nat → ℝ} {L M : ℝ}

/-- **Uniqueness of limits.** -/
theorem unique (ha : ConvergesTo a L) (hb : ConvergesTo a M) : L = M := by
  by_contra hne
  have hpos : 0 < |L - M| := abs_pos (fun e => hne (eq_of_sub_eq_zero e))
  obtain ⟨N₁, h₁⟩ := ha (|L - M| / 2) (half_pos hpos)
  obtain ⟨N₂, h₂⟩ := hb (|L - M| / 2) (half_pos hpos)
  have := abs_sub_lt_of (by rw [abs_sub_comm]; exact h₁ (max N₁ N₂) (by omega)) (h₂ (max N₁ N₂) (by omega))
  rw [add_halves] at this
  exact lt_irrefl _ this

theorem const (c : ℝ) : ConvergesTo (fun _ => c) c := fun _ hε =>
  ⟨0, fun _ _ => by rw [sub_self, abs_zero]; exact hε⟩

/-- Convergent sequences are bounded. -/
theorem bounded (ha : ConvergesTo a L) : BoundedSeq a := by
  obtain ⟨N, hN⟩ := ha 1 zero_lt_one
  refine ⟨sumRange (fun i => |a i|) N + |L| + 1, fun n => ?_⟩
  have hs := sumRange_nonneg (fun i => abs_nonneg (a i)) N
  rcases Nat.lt_or_ge n N with h | h
  · have := le_sumRange_of_nonneg (fun i => abs_nonneg (a i)) h
    have := abs_nonneg L
    olinarith [zero_lt_one (α := ℝ)]
  · have h1 := hN n h
    have h2 := abs_sub_le (a n) L 0
    rw [sub_zero, sub_zero] at h2
    olinarith

theorem add (ha : ConvergesTo a L) (hb : ConvergesTo b M) :
    ConvergesTo (fun n => a n + b n) (L + M) := by
  intro ε hε
  obtain ⟨N₁, h₁⟩ := ha (ε / 2) (half_pos hε)
  obtain ⟨N₂, h₂⟩ := hb (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have e : a n + b n - (L + M) = (a n - L) + (b n - M) := by oring
  rw [e]
  have := lt_of_le_of_lt (abs_add _ _) (add_lt_add (h₁ n (by omega)) (h₂ n (by omega)))
  rwa [add_halves] at this

theorem neg (ha : ConvergesTo a L) : ConvergesTo (fun n => -a n) (-L) := by
  intro ε hε
  obtain ⟨N, h⟩ := ha ε hε
  refine ⟨N, fun n hn => ?_⟩
  have e : -a n - -L = -(a n - L) := by oring
  rw [e, abs_neg]; exact h n hn

theorem sub (ha : ConvergesTo a L) (hb : ConvergesTo b M) :
    ConvergesTo (fun n => a n - b n) (L - M) := ha.add hb.neg

theorem mul (ha : ConvergesTo a L) (hb : ConvergesTo b M) :
    ConvergesTo (fun n => a n * b n) (L * M) := by
  intro ε hε
  obtain ⟨A₀, hA₀⟩ := ha.bounded
  have hA : 0 < |A₀| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  have hD : 0 < |M| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  obtain ⟨N₁, h₁⟩ := hb (ε / 2 * (|A₀| + 1)⁻¹) (mul_pos (half_pos hε) (inv_pos hA))
  obtain ⟨N₂, h₂⟩ := ha (ε / 2 * (|M| + 1)⁻¹) (mul_pos (half_pos hε) (inv_pos hD))
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  refine abs_mul_sub_mul_lt hA hD ?_ ?_ (h₁ n (by omega)) (h₂ n (by omega))
  · have := hA₀ n; have := le_abs_self A₀; olinarith
  · olinarith

theorem const_mul (c : ℝ) (ha : ConvergesTo a L) : ConvergesTo (fun n => c * a n) (c * L) :=
  (const c).mul ha

theorem inv (ha : ConvergesTo a L) (hL : L ≠ 0) : ConvergesTo (fun n => (a n)⁻¹) L⁻¹ := by
  intro ε hε
  have hL' : 0 < |L| := abs_pos hL
  obtain ⟨N₁, h₁⟩ := ha (|L| / 2) (half_pos hL')
  obtain ⟨N₂, h₂⟩ := ha (ε * (|L| / 2) * |L|) (mul_pos (mul_pos hε (half_pos hL')) hL')
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hfar : |L| / 2 ≤ |a n| := by
    have := h₁ n (by omega)
    have := abs_sub_le L (a n) 0
    rw [sub_zero, sub_zero, abs_sub_comm] at this
    olinarith
  exact abs_inv_sub_inv_lt (half_pos hL') hL' hfar (le_refl _) (h₂ n (by omega))

theorem div (ha : ConvergesTo a L) (hb : ConvergesTo b M) (hM : M ≠ 0) :
    ConvergesTo (fun n => a n / b n) (L / M) := ha.mul (hb.inv hM)

/-- Changing finitely many terms (shifting) does not affect the limit. -/
theorem of_eventually_eq (ha : ConvergesTo a L) (h : ∃ N, ∀ n, N ≤ n → a n = b n) :
    ConvergesTo b L := by
  obtain ⟨N₀, h₀⟩ := h
  intro ε hε
  obtain ⟨N, hN⟩ := ha ε hε
  exact ⟨max N N₀, fun n hn => by rw [← h₀ n (by omega)]; exact hN n (by omega)⟩

/-- **Order limit theorem.** -/
theorem le_of_le (ha : ConvergesTo a L) (hb : ConvergesTo b M) (h : ∀ n, a n ≤ b n) : L ≤ M := by
  by_contra hlt
  have hpos : 0 < (L - M) / 2 := half_pos (sub_pos.mpr (not_le.mp hlt))
  obtain ⟨N₁, h₁⟩ := ha _ hpos
  obtain ⟨N₂, h₂⟩ := hb _ hpos
  have a1 := (abs_lt.mp (h₁ (max N₁ N₂) (by omega))).1
  have b1 := (abs_lt.mp (h₂ (max N₁ N₂) (by omega))).2
  have := h (max N₁ N₂)
  olinarith

theorem le_of_forall_le (ha : ConvergesTo a L) {c : ℝ} (h : ∀ n, a n ≤ c) : L ≤ c :=
  le_of_le ha (const c) h

theorem ge_of_forall_ge (ha : ConvergesTo a L) {c : ℝ} (h : ∀ n, c ≤ a n) : c ≤ L :=
  le_of_le (const c) ha h

/-- **Squeeze theorem.** -/
theorem squeeze (ha : ConvergesTo a L) (hc : ConvergesTo c L) (h₁ : ∀ n, a n ≤ b n)
    (h₂ : ∀ n, b n ≤ c n) : ConvergesTo b L := by
  intro ε hε
  obtain ⟨N₁, k₁⟩ := ha ε hε
  obtain ⟨N₂, k₂⟩ := hc ε hε
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have a1 := abs_lt.mp (k₁ n (by omega))
  have c1 := abs_lt.mp (k₂ n (by omega))
  have := h₁ n
  have := h₂ n
  apply abs_lt_of <;> olinarith

end ConvergesTo

/-- `1/(n+1) → 0`. -/
theorem converges_one_div : ConvergesTo (fun n => 1 / ((n : ℝ) + 1)) 0 := by
  intro ε hε
  obtain ⟨N, hN⟩ := Real.exists_nat_one_div_lt hε
  refine ⟨N, fun n hn => ?_⟩
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := add_pos_of_nonneg_of_pos (natCast_nonneg n) zero_lt_one
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := add_pos_of_nonneg_of_pos (natCast_nonneg N) zero_lt_one
  rw [sub_zero, abs_of_nonneg (div_nonneg zero_le_one (le_of_lt hpos))]
  refine lt_of_le_of_lt ?_ hN
  rw [div_le_iff hpos]
  have : (N : ℝ) ≤ n := natCast_le_natCast hn
  rw [div_mul_eq_mul_div, one_mul, le_div_iff hN1]
  olinarith

/-! ### Monotone sequences -/

def Increasing (a : Nat → ℝ) : Prop := ∀ n, a n ≤ a (n + 1)
def Decreasing (a : Nat → ℝ) : Prop := ∀ n, a (n + 1) ≤ a n

theorem Increasing.le {a : Nat → ℝ} (h : Increasing a) {m n : Nat} (hmn : m ≤ n) : a m ≤ a n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => exact le_refl _
  | succ k ih => exact le_trans (ih (Nat.le_add_right _ _)) (h (m + k))

theorem Decreasing.le {a : Nat → ℝ} (h : Decreasing a) {m n : Nat} (hmn : m ≤ n) : a n ≤ a m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => exact le_refl _
  | succ k ih => exact le_trans (h (m + k)) (ih (Nat.le_add_right _ _))

/-- **Monotone Convergence Theorem** (increasing case): a bounded-above increasing
sequence converges, to the supremum of its values. -/
theorem monotone_convergence {a : Nat → ℝ} (hinc : Increasing a) (hbdd : ∃ M, ∀ n, a n ≤ M) :
    ConvergesTo a (sSup fun x => ∃ n, x = a n) := by
  let S : Set ℝ := fun x => ∃ n, x = a n
  have hne : Set.Nonempty S := ⟨a 0, 0, rfl⟩
  obtain ⟨M, hM⟩ := hbdd
  have hB : BddAbove S := ⟨M, fun x ⟨n, hn⟩ => hn ▸ hM n⟩
  intro ε hε
  obtain ⟨_, ⟨N, rfl⟩, hN⟩ := exists_gt_of_lt_sSup hne hB (sub_lt_self (a := sSup S) hε)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hinc.le hn
  have h2 : a n ≤ sSup S := le_sSup hB ⟨n, rfl⟩
  apply abs_lt_of <;> olinarith

/-- **Monotone Convergence Theorem** (decreasing case). -/
theorem monotone_convergence_dec {a : Nat → ℝ} (hdec : Decreasing a) (hbdd : ∃ M, ∀ n, M ≤ a n) :
    Convergent a := by
  obtain ⟨M, hM⟩ := hbdd
  have h := monotone_convergence (a := fun n => -a n) (fun n => neg_le_neg (hdec n))
    ⟨-M, fun n => neg_le_neg (hM n)⟩
  have := h.neg
  simp only [neg_neg] at this
  exact ⟨_, this⟩

/-! ### Subsequences -/

/-- `φ` is a strictly increasing map `ℕ → ℕ` (a choice of subsequence indices). -/
def StrictMonoNat (φ : Nat → Nat) : Prop := ∀ n, φ n < φ (n + 1)

theorem StrictMonoNat.lt {φ : Nat → Nat} (h : StrictMonoNat φ) {m n : Nat} (hmn : m < n) :
    φ m < φ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  induction k with
  | zero => exact h m
  | succ k ih => exact Nat.lt_trans (ih (by omega)) (h _)

theorem StrictMonoNat.le_apply {φ : Nat → Nat} (h : StrictMonoNat φ) (n : Nat) : n ≤ φ n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (h n))

/-- A subsequence of a convergent sequence converges to the same limit. -/
theorem ConvergesTo.subseq {a : Nat → ℝ} {L : ℝ} (ha : ConvergesTo a L) {φ : Nat → Nat}
    (hφ : StrictMonoNat φ) : ConvergesTo (fun n => a (φ n)) L := by
  intro ε hε
  obtain ⟨N, hN⟩ := ha ε hε
  exact ⟨N, fun n hn => hN (φ n) (Nat.le_trans hn (hφ.le_apply n))⟩

/-- **Monotone subsequence lemma.** Every sequence has a monotone subsequence. -/
theorem exists_monotone_subseq (a : Nat → ℝ) :
    ∃ φ : Nat → Nat, StrictMonoNat φ ∧
      ((∀ n, a (φ n) ≤ a (φ (n + 1))) ∨ (∀ n, a (φ (n + 1)) ≤ a (φ n))) := by
  -- `n` is a *peak* if no later term exceeds `a n`.
  let Peak : Nat → Prop := fun n => ∀ m, n < m → a m ≤ a n
  by_cases hinf : ∀ N, ∃ n, N ≤ n ∧ Peak n
  · -- infinitely many peaks: they give a decreasing subsequence
    let g : Nat → Nat := fun n => Classical.choose (hinf (n + 1))
    have hg : ∀ n, n + 1 ≤ g n ∧ Peak (g n) := fun n => Classical.choose_spec (hinf (n + 1))
    let φ : Nat → Nat := fun k => Nat.rec (g 0) (fun _ p => g p) k
    have hφ : ∀ k, φ (k + 1) = g (φ k) := fun _ => rfl
    have hpk : ∀ k, Peak (φ k) := by
      intro k; cases k with
      | zero => exact (hg 0).2
      | succ k => rw [hφ]; exact (hg _).2
    refine ⟨φ, fun k => by rw [hφ]; have := (hg (φ k)).1; omega, Or.inr fun k => ?_⟩
    exact hpk k _ (by rw [hφ]; have := (hg (φ k)).1; omega)
  · -- finitely many peaks: beyond the last one we can always climb
    have : ∃ N, ∀ n, N ≤ n → ∃ m, n < m ∧ a n < a m := by
      refine Classical.byContradiction fun hno => hinf fun N => ?_
      refine Classical.byContradiction fun hno' => hno ⟨N, fun n hn => ?_⟩
      refine Classical.byContradiction fun hno'' => hno' ⟨n, hn, fun m hm => ?_⟩
      exact not_lt.mp fun h => hno'' ⟨m, hm, h⟩
    obtain ⟨N, hN⟩ := this
    let g : Nat → Nat := fun n => if h : N ≤ n then Classical.choose (hN n h) else n
    have hg : ∀ n, N ≤ n → n < g n ∧ a n < a (g n) := fun n h => by
      simp only [g, dif_pos h]; exact Classical.choose_spec (hN n h)
    let φ : Nat → Nat := fun k => Nat.rec N (fun _ p => g p) k
    have hφ : ∀ k, φ (k + 1) = g (φ k) := fun _ => rfl
    have hge : ∀ k, N ≤ φ k := by
      intro k; induction k with
      | zero => exact Nat.le_refl N
      | succ k ih => rw [hφ]; exact Nat.le_of_lt (Nat.lt_of_le_of_lt ih (hg _ ih).1)
    refine ⟨φ, fun k => by rw [hφ]; exact (hg _ (hge k)).1, Or.inl fun k => ?_⟩
    rw [hφ]; exact le_of_lt (hg _ (hge k)).2

/-- **Bolzano–Weierstrass theorem.** Every bounded sequence has a convergent subsequence. -/
theorem bolzano_weierstrass {a : Nat → ℝ} (hb : BoundedSeq a) :
    ∃ φ : Nat → Nat, StrictMonoNat φ ∧ Convergent (fun n => a (φ n)) := by
  obtain ⟨M, hM⟩ := hb
  obtain ⟨φ, hφ, hmono | hmono⟩ := exists_monotone_subseq a
  · refine ⟨φ, hφ, _, monotone_convergence hmono ⟨M, fun n => ?_⟩⟩
    exact le_trans (le_abs_self _) (hM _)
  · refine ⟨φ, hφ, monotone_convergence_dec hmono ⟨-M, fun n => ?_⟩⟩
    exact le_trans (neg_le_neg (hM _)) (neg_abs_le _)

/-! ### Cauchy sequences -/

/-- A Cauchy sequence of reals. -/
def CauchySeq (a : Nat → ℝ) : Prop := ∀ ε, 0 < ε → ∃ N, ∀ m, N ≤ m → ∀ n, N ≤ n → |a m - a n| < ε

/-- Convergent sequences are Cauchy. -/
theorem ConvergesTo.cauchy {a : Nat → ℝ} {L : ℝ} (ha : ConvergesTo a L) : CauchySeq a := by
  intro ε hε
  obtain ⟨N, hN⟩ := ha (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm n hn => ?_⟩
  have := abs_sub_lt_of (hN m hm) (by rw [abs_sub_comm]; exact hN n hn)
  rwa [add_halves] at this

/-- Cauchy sequences are bounded. -/
theorem CauchySeq.bounded {a : Nat → ℝ} (ha : CauchySeq a) : BoundedSeq a := by
  obtain ⟨N, hN⟩ := ha 1 zero_lt_one
  refine ⟨sumRange (fun i => |a i|) N + |a N| + 1, fun n => ?_⟩
  have hs := sumRange_nonneg (fun i => abs_nonneg (a i)) N
  rcases Nat.lt_or_ge n N with h | h
  · have := le_sumRange_of_nonneg (fun i => abs_nonneg (a i)) h
    have := abs_nonneg (a N)
    olinarith [zero_lt_one (α := ℝ)]
  · have h1 := hN n h N (Nat.le_refl N)
    have h2 := abs_sub_le (a n) (a N) 0
    rw [sub_zero, sub_zero] at h2
    olinarith

/-- **Cauchy criterion.** A sequence of reals converges iff it is Cauchy. -/
theorem cauchy_iff_convergent {a : Nat → ℝ} : CauchySeq a ↔ Convergent a := by
  constructor
  · intro ha
    obtain ⟨φ, hφ, L, hL⟩ := bolzano_weierstrass ha.bounded
    refine ⟨L, fun ε hε => ?_⟩
    obtain ⟨N₁, h₁⟩ := ha (ε / 2) (half_pos hε)
    obtain ⟨N₂, h₂⟩ := hL (ε / 2) (half_pos hε)
    refine ⟨N₁, fun n hn => ?_⟩
    let k := max N₁ N₂
    have hk : N₁ ≤ φ k := Nat.le_trans (by omega) (hφ.le_apply k)
    have := abs_sub_lt_of (h₁ n hn (φ k) hk) (h₂ k (by omega))
    rwa [add_halves] at this
  · rintro ⟨L, hL⟩; exact hL.cauchy

end RealAnalysis
