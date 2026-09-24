import LeanProjects.Real_Analysis.Analysis.Topology

/-
# Functional limits

`FunLimit f A c L` means `lim_{x → c, x ∈ A} f x = L`:

  `∀ ε > 0, ∃ δ > 0, ∀ x ∈ A, 0 < |x - c| < δ → |f x - L| < ε`.

* the **sequential criterion** for functional limits;
* uniqueness of limits at limit points of the domain;
* the **algebraic limit theorem** for functional limits;
* the divergence criterion.
-/

namespace RealAnalysis

/-- `lim_{x → c} f x = L`, for `x` ranging over `A`. -/
def FunLimit (f : ℝ → ℝ) (A : Set ℝ) (c L : ℝ) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ x, x ∈ A → 0 < |x - c| → |x - c| < δ → |f x - L| < ε

/-- A sequence with `|x n - c| < 1/(n+1)` converges to `c`. -/
theorem converges_of_abs_lt_inv {x : Nat → ℝ} {c : ℝ} (h : ∀ n, |x n - c| < 1 / ((n : ℝ) + 1)) :
    ConvergesTo x c := by
  have hlo : ConvergesTo (fun n => c - 1 / ((n : ℝ) + 1)) c := by
    have := (ConvergesTo.const c).sub converges_one_div; rwa [sub_zero] at this
  have hhi : ConvergesTo (fun n => c + 1 / ((n : ℝ) + 1)) c := by
    have := (ConvergesTo.const c).add converges_one_div; rwa [add_zero] at this
  refine ConvergesTo.squeeze hlo hhi (fun n => ?_) (fun n => ?_) <;>
    have := abs_lt.mp (h n) <;> olinarith

theorem one_div_succ_pos (n : Nat) : (0 : ℝ) < 1 / ((n : ℝ) + 1) :=
  div_pos zero_lt_one (add_pos_of_nonneg_of_pos (natCast_nonneg n) zero_lt_one)

/-- **Sequential criterion for functional limits.** -/
theorem funLimit_iff_seq {f : ℝ → ℝ} {A : Set ℝ} {c L : ℝ} :
    FunLimit f A c L ↔ ∀ x : Nat → ℝ, (∀ n, x n ∈ A ∧ x n ≠ c) → ConvergesTo x c →
      ConvergesTo (fun n => f (x n)) L := by
  constructor
  · intro h x hx hconv ε hε
    obtain ⟨δ, hδ, hf⟩ := h ε hε
    obtain ⟨N, hN⟩ := hconv δ hδ
    exact ⟨N, fun n hn => hf (x n) (hx n).1
      (abs_pos fun e => (hx n).2 (eq_of_sub_eq_zero e)) (hN n hn)⟩
  · intro h
    refine Classical.byContradiction fun hno => ?_
    have : ∃ ε, 0 < ε ∧ ∀ δ, 0 < δ → ∃ x, x ∈ A ∧ 0 < |x - c| ∧ |x - c| < δ ∧ ε ≤ |f x - L| := by
      refine Classical.byContradiction fun hno' => hno fun ε hε => ?_
      refine Classical.byContradiction fun hno'' => hno' ⟨ε, hε, fun δ hδ => ?_⟩
      refine Classical.byContradiction fun h3 => hno'' ⟨δ, hδ, fun x hx h1 h2 => ?_⟩
      exact not_le.mp fun h4 => h3 ⟨x, hx, h1, h2, h4⟩
    obtain ⟨ε, hε, hbad⟩ := this
    let x : Nat → ℝ := fun n => Classical.choose (hbad _ (one_div_succ_pos n))
    have hx : ∀ n, x n ∈ A ∧ 0 < |x n - c| ∧ |x n - c| < 1 / ((n : ℝ) + 1) ∧ ε ≤ |f (x n) - L| :=
      fun n => Classical.choose_spec (hbad _ (one_div_succ_pos n))
    have hconv := h x (fun n => ⟨(hx n).1, fun e => by
      have := (hx n).2.1; rw [e, sub_self, abs_zero] at this; exact lt_irrefl 0 this⟩)
      (converges_of_abs_lt_inv fun n => (hx n).2.2.1)
    obtain ⟨N, hN⟩ := hconv ε hε
    exact lt_irrefl _ (lt_of_le_of_lt (hx N).2.2.2 (hN N (Nat.le_refl N)))

/-- **Uniqueness** of functional limits at a limit point of the domain. -/
theorem FunLimit.unique {f : ℝ → ℝ} {A : Set ℝ} {c L M : ℝ} (hc : LimitPoint A c)
    (hL : FunLimit f A c L) (hM : FunLimit f A c M) : L = M := by
  obtain ⟨x, hx, hconv⟩ := limitPoint_iff_seq.mp hc
  exact (funLimit_iff_seq.mp hL x hx hconv).unique (funLimit_iff_seq.mp hM x hx hconv)

/-- **Divergence criterion.** -/
theorem not_funLimit_of_seq {f : ℝ → ℝ} {A : Set ℝ} {c L : ℝ} (x : Nat → ℝ)
    (hx : ∀ n, x n ∈ A ∧ x n ≠ c) (hconv : ConvergesTo x c)
    (hbad : ¬ ConvergesTo (fun n => f (x n)) L) : ¬ FunLimit f A c L :=
  fun h => hbad (funLimit_iff_seq.mp h x hx hconv)

namespace FunLimit
variable {f g : ℝ → ℝ} {A : Set ℝ} {c L M : ℝ}

theorem const (A : Set ℝ) (c k : ℝ) : FunLimit (fun _ => k) A c k := fun _ hε =>
  ⟨1, zero_lt_one, fun _ _ _ _ => by rw [sub_self, abs_zero]; exact hε⟩

theorem id (A : Set ℝ) (c : ℝ) : FunLimit (fun x => x) A c c := fun ε hε =>
  ⟨ε, hε, fun _ _ _ h => h⟩

/-- **Algebraic limit theorem** for functional limits: sums. -/
theorem add (hf : FunLimit f A c L) (hg : FunLimit g A c M) :
    FunLimit (fun x => f x + g x) A c (L + M) :=
  funLimit_iff_seq.mpr fun x hx hconv =>
    (funLimit_iff_seq.mp hf x hx hconv).add (funLimit_iff_seq.mp hg x hx hconv)

theorem neg (hf : FunLimit f A c L) : FunLimit (fun x => -f x) A c (-L) :=
  funLimit_iff_seq.mpr fun x hx hconv => (funLimit_iff_seq.mp hf x hx hconv).neg

theorem sub (hf : FunLimit f A c L) (hg : FunLimit g A c M) :
    FunLimit (fun x => f x - g x) A c (L - M) :=
  funLimit_iff_seq.mpr fun x hx hconv =>
    (funLimit_iff_seq.mp hf x hx hconv).sub (funLimit_iff_seq.mp hg x hx hconv)

/-- **Algebraic limit theorem** for functional limits: products. -/
theorem mul (hf : FunLimit f A c L) (hg : FunLimit g A c M) :
    FunLimit (fun x => f x * g x) A c (L * M) :=
  funLimit_iff_seq.mpr fun x hx hconv =>
    (funLimit_iff_seq.mp hf x hx hconv).mul (funLimit_iff_seq.mp hg x hx hconv)

/-- **Algebraic limit theorem** for functional limits: quotients. -/
theorem div (hf : FunLimit f A c L) (hg : FunLimit g A c M) (hM : M ≠ 0) :
    FunLimit (fun x => f x / g x) A c (L / M) :=
  funLimit_iff_seq.mpr fun x hx hconv =>
    (funLimit_iff_seq.mp hf x hx hconv).div (funLimit_iff_seq.mp hg x hx hconv) hM

/-- Limits of functions respect `≤`. -/
theorem le_of_le (hc : LimitPoint A c) (hf : FunLimit f A c L) (hg : FunLimit g A c M)
    (h : ∀ x, x ∈ A → f x ≤ g x) : L ≤ M := by
  obtain ⟨x, hx, hconv⟩ := limitPoint_iff_seq.mp hc
  exact (funLimit_iff_seq.mp hf x hx hconv).le_of_le (funLimit_iff_seq.mp hg x hx hconv)
    fun n => h (x n) (hx n).1

end FunLimit
end RealAnalysis
