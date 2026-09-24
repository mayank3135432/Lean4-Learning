import LeanProjects.Real_Analysis.Analysis.Continuity

/-
# Differentiation

* `HasDerivAt f d c`: `lim_{x → c} (f x - f c)/(x - c) = d`;
* **Carathéodory's characterisation**: `f x - f c = φ x · (x - c)` with `φ` continuous at
  `c`, `φ c = d` — this makes the product and chain rules one-liners;
* differentiable ⇒ continuous; derivative rules (constants, `x`, sums, products,
  scalar multiples, powers, chain rule);
* **interior extremum theorem** (Fermat), **Rolle's theorem**, the **Mean Value
  Theorem** and **Cauchy's generalised Mean Value Theorem**, with corollaries.
-/

namespace RealAnalysis
open Set

/-- `f` has derivative `d` at `c`. -/
def HasDerivAt (f : ℝ → ℝ) (d c : ℝ) : Prop :=
  FunLimit (fun x => (f x - f c) / (x - c)) univ c d

/-- `f` is differentiable at `c`. -/
def DifferentiableAt (f : ℝ → ℝ) (c : ℝ) : Prop := ∃ d, HasDerivAt f d c

theorem limitPoint_univ (c : ℝ) : LimitPoint univ c := fun ε hε =>
  ⟨c + ε / 2, trivial, fun e => by
    have : ε / 2 = 0 := by rw [← add_sub_cancel_left c (ε / 2), e, sub_self]
    exact ne_of_gt (half_pos hε) this, by
    rw [add_sub_cancel_left, abs_of_nonneg (le_of_lt (half_pos hε))]; exact half_lt_self hε⟩

/-- Derivatives are unique. -/
theorem HasDerivAt.unique {f : ℝ → ℝ} {d e c : ℝ} (hd : HasDerivAt f d c) (he : HasDerivAt f e c) :
    d = e := FunLimit.unique (limitPoint_univ c) hd he

theorem HasDerivAt.congr_deriv {f : ℝ → ℝ} {d e c : ℝ} (h : HasDerivAt f d c) (hde : d = e) :
    HasDerivAt f e c := hde ▸ h

theorem ContinuousAt.congr {f g : ℝ → ℝ} {A : Set ℝ} {c : ℝ} (hf : ContinuousAt f A c)
    (h : ∀ x, f x = g x) : ContinuousAt g A c := by
  have : f = g := funext h
  exact this ▸ hf

open Classical in
/-- The difference quotient, extended by `d` at `c`. -/
noncomputable def slopeExt (f : ℝ → ℝ) (d c : ℝ) : ℝ → ℝ :=
  fun x => if x = c then d else (f x - f c) / (x - c)

theorem slopeExt_self (f : ℝ → ℝ) (d c : ℝ) : slopeExt f d c c = d := if_pos rfl

theorem slopeExt_of_ne {f : ℝ → ℝ} {d c x : ℝ} (h : x ≠ c) :
    slopeExt f d c x = (f x - f c) / (x - c) := if_neg h

/-- **Carathéodory's characterisation of the derivative.** -/
theorem hasDerivAt_iff {f : ℝ → ℝ} {d c : ℝ} :
    HasDerivAt f d c ↔ ∃ φ : ℝ → ℝ, ContinuousAt φ univ c ∧ φ c = d ∧
      ∀ x, f x - f c = φ x * (x - c) := by
  constructor
  · intro h
    refine ⟨slopeExt f d c, ?_, slopeExt_self f d c, fun x => ?_⟩
    · intro ε hε
      obtain ⟨δ, hδ, hf⟩ := h ε hε
      refine ⟨δ, hδ, fun x _ hx => ?_⟩
      rw [slopeExt_self]
      by_cases e : x = c
      · rw [e, slopeExt_self, sub_self, abs_zero]; exact hε
      · rw [slopeExt_of_ne e]
        exact hf x trivial (abs_pos fun e' => e (eq_of_sub_eq_zero e')) hx
    · by_cases e : x = c
      · rw [e, slopeExt_self, sub_self, sub_self, mul_zero]
      · rw [slopeExt_of_ne e, div_mul_cancel _ (fun e' => e (eq_of_sub_eq_zero e'))]
  · rintro ⟨φ, hφ, hφc, hfφ⟩ ε hε
    obtain ⟨δ, hδ, h⟩ := hφ ε hε
    refine ⟨δ, hδ, fun x _ hx hxδ => ?_⟩
    have hne : x - c ≠ 0 := fun e => by rw [e, abs_zero] at hx; exact lt_irrefl 0 hx
    show |(f x - f c) / (x - c) - d| < ε
    rw [hfφ x, mul_div_cancel _ hne, ← hφc]
    exact h x trivial hxδ

/-- Differentiable functions are continuous. -/
theorem HasDerivAt.continuousAt {f : ℝ → ℝ} {d c : ℝ} (h : HasDerivAt f d c) :
    ContinuousAt f univ c := by
  obtain ⟨φ, hφ, _, hfφ⟩ := hasDerivAt_iff.mp h
  have : ContinuousAt (fun x => f c + φ x * (x - c)) univ c :=
    (ContinuousAt.const _ _ _).add (hφ.mul ((ContinuousAt.id _ _).sub (ContinuousAt.const _ _ _)))
  exact this.congr fun x => by rw [← hfφ x]; oring

theorem HasDerivAt.continuousAt_of {f : ℝ → ℝ} {d c : ℝ} {A : Set ℝ} (h : HasDerivAt f d c) :
    ContinuousAt f A c := h.continuousAt.mono (subset_univ A)

/-! ### Rules of differentiation -/

namespace HasDerivAt
variable {f g : ℝ → ℝ} {d e c : ℝ}

theorem const (k c : ℝ) : HasDerivAt (fun _ => k) 0 c :=
  hasDerivAt_iff.mpr ⟨fun _ => 0, ContinuousAt.const _ _ _, rfl, fun x => by oring⟩

theorem id (c : ℝ) : HasDerivAt (fun x => x) 1 c :=
  hasDerivAt_iff.mpr ⟨fun _ => 1, ContinuousAt.const _ _ _, rfl, fun x => by oring⟩

theorem add (hf : HasDerivAt f d c) (hg : HasDerivAt g e c) :
    HasDerivAt (fun x => f x + g x) (d + e) c := by
  obtain ⟨φ, hφ, hφc, hfφ⟩ := hasDerivAt_iff.mp hf
  obtain ⟨ψ, hψ, hψc, hgψ⟩ := hasDerivAt_iff.mp hg
  refine hasDerivAt_iff.mpr ⟨fun x => φ x + ψ x, hφ.add hψ, by show φ c + ψ c = _; rw [hφc, hψc], fun x => ?_⟩
  have h1 := hfφ x; have h2 := hgψ x
  show f x + g x - (f c + g c) = (φ x + ψ x) * (x - c)
  rw [add_mul, ← h1, ← h2]; oring

theorem neg (hf : HasDerivAt f d c) : HasDerivAt (fun x => -f x) (-d) c := by
  obtain ⟨φ, hφ, hφc, hfφ⟩ := hasDerivAt_iff.mp hf
  refine hasDerivAt_iff.mpr ⟨fun x => -φ x, hφ.neg, by show -φ c = _; rw [hφc], fun x => ?_⟩
  show -f x - -f c = -φ x * (x - c)
  rw [neg_mul, ← hfφ x]; oring

theorem sub (hf : HasDerivAt f d c) (hg : HasDerivAt g e c) :
    HasDerivAt (fun x => f x - g x) (d - e) c := hf.add hg.neg

/-- **Product rule.** -/
theorem mul (hf : HasDerivAt f d c) (hg : HasDerivAt g e c) :
    HasDerivAt (fun x => f x * g x) (d * g c + f c * e) c := by
  obtain ⟨φ, hφ, hφc, hfφ⟩ := hasDerivAt_iff.mp hf
  obtain ⟨ψ, hψ, hψc, hgψ⟩ := hasDerivAt_iff.mp hg
  refine hasDerivAt_iff.mpr ⟨fun x => φ x * g c + f x * ψ x,
    (hφ.mul (ContinuousAt.const _ _ _)).add (hf.continuousAt.mul hψ),
    by show φ c * g c + f c * ψ c = _; rw [hφc, hψc], fun x => ?_⟩
  show f x * g x - f c * g c = (φ x * g c + f x * ψ x) * (x - c)
  have e1 : (φ x * g c + f x * ψ x) * (x - c) = g c * (φ x * (x - c)) + f x * (ψ x * (x - c)) := by
    oring
  rw [e1, ← hfφ x, ← hgψ x]; oring

theorem const_mul (k : ℝ) (hf : HasDerivAt f d c) : HasDerivAt (fun x => k * f x) (k * d) c :=
  ((const k c).mul hf).congr_deriv (by oring)

/-- **Chain rule.** -/
theorem comp (hg : HasDerivAt g e (f c)) (hf : HasDerivAt f d c) :
    HasDerivAt (fun x => g (f x)) (e * d) c := by
  obtain ⟨φ, hφ, hφc, hfφ⟩ := hasDerivAt_iff.mp hf
  obtain ⟨ψ, hψ, hψc, hgψ⟩ := hasDerivAt_iff.mp hg
  refine hasDerivAt_iff.mpr ⟨fun x => ψ (f x) * φ x,
    (hψ.comp hf.continuousAt (fun _ _ => trivial)).mul hφ, by show ψ (f c) * φ c = _; rw [hφc, hψc],
    fun x => ?_⟩
  show g (f x) - g (f c) = ψ (f x) * φ x * (x - c)
  rw [hgψ (f x), hfφ x]; oring

/-- Replace the function by a pointwise equal one. -/
theorem congr_fun {f g : ℝ → ℝ} {d c : ℝ} (h : HasDerivAt f d c) (e : ∀ x, f x = g x) :
    HasDerivAt g d c := by
  have : f = g := funext e
  exact this ▸ h

/-- `d/dx xⁿ⁺¹ = (n+1) xⁿ`. -/
theorem pow (n : Nat) (c : ℝ) : HasDerivAt (fun x => x ^ (n + 1)) (((n : ℝ) + 1) * c ^ n) c := by
  induction n with
  | zero =>
    refine congr_fun (congr_deriv (id c) ?_) fun x => ?_
    · rw [natCast_zero, zero_add, pow_zero, mul_one]
    · show x = x ^ 1; rw [pow_one]
  | succ n ih =>
    refine congr_fun (congr_deriv (ih.mul (id c)) ?_) fun x => ?_
    · rw [natCast_succ, RealAnalysis.pow_succ c n]; oring
    · show x ^ (n + 1) * x = x ^ (n + 1 + 1); rfl

end HasDerivAt

/-! ### The interior extremum theorem and Rolle -/

/-- **Interior extremum theorem (Fermat).** At an interior maximum the derivative vanishes. -/
theorem deriv_eq_zero_of_max {f : ℝ → ℝ} {a b c d : ℝ} (hac : a < c) (hcb : c < b)
    (hmax : ∀ x, a < x → x < b → f x ≤ f c) (hd : HasDerivAt f d c) : d = 0 := by
  rcases lt_trichotomy d 0 with hneg | hzero | hpos
  · exfalso
    obtain ⟨δ, hδ, h⟩ := hd (-d) (neg_pos.mpr hneg)
    let x := c - min δ (c - a) / 2
    have hm := lt_min hδ (sub_pos.mpr hac)
    have h1 := min_le_left δ (c - a)
    have h2 := min_le_right δ (c - a)
    have hxc : x - c < 0 := by olinarith
    have hq := abs_lt.mp (h x trivial (by rw [abs_of_neg hxc]; olinarith)
      (by rw [abs_of_neg hxc]; olinarith))
    have hxne : x - c ≠ 0 := ne_of_lt hxc
    have key : f x - f c = (f x - f c) / (x - c) * (x - c) := (div_mul_cancel _ hxne).symm
    have : 0 < (f x - f c) / (x - c) * (x - c) := mul_pos_of_neg_of_neg (by olinarith) hxc
    have := hmax x (by olinarith) (by olinarith)
    olinarith
  · exact hzero
  · exfalso
    obtain ⟨δ, hδ, h⟩ := hd d hpos
    let x := c + min δ (b - c) / 2
    have hm := lt_min hδ (sub_pos.mpr hcb)
    have h1 := min_le_left δ (b - c)
    have h2 := min_le_right δ (b - c)
    have hxc : 0 < x - c := by olinarith
    have hq := abs_lt.mp (h x trivial (by rw [abs_of_pos hxc]; exact hxc)
      (by rw [abs_of_pos hxc]; olinarith))
    have key : f x - f c = (f x - f c) / (x - c) * (x - c) := (div_mul_cancel _ (ne_of_gt hxc)).symm
    have : 0 < (f x - f c) / (x - c) * (x - c) := mul_pos (by olinarith) hxc
    have := hmax x (by olinarith) (by olinarith)
    olinarith

/-- At an interior minimum the derivative vanishes. -/
theorem deriv_eq_zero_of_min {f : ℝ → ℝ} {a b c d : ℝ} (hac : a < c) (hcb : c < b)
    (hmin : ∀ x, a < x → x < b → f c ≤ f x) (hd : HasDerivAt f d c) : d = 0 := by
  have := deriv_eq_zero_of_max (f := fun x => -f x) hac hcb
    (fun x h₁ h₂ => neg_le_neg (hmin x h₁ h₂)) hd.neg
  exact neg_eq_zero.mp this

/-- **Rolle's theorem.** -/
theorem rolle {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ x, a < x → x < b → HasDerivAt f (f' x) x) (hfab : f a = f b) :
    ∃ c, a < c ∧ c < b ∧ f' c = 0 := by
  obtain ⟨⟨c₁, ⟨hc₁a, hc₁b⟩, hmax⟩, ⟨c₂, ⟨hc₂a, hc₂b⟩, hmin⟩⟩ := extreme_value_Icc (le_of_lt hab) hcont
  by_cases h₁ : a < c₁ ∧ c₁ < b
  · exact ⟨c₁, h₁.1, h₁.2, deriv_eq_zero_of_max h₁.1 h₁.2
      (fun x hx₁ hx₂ => hmax x ⟨le_of_lt hx₁, le_of_lt hx₂⟩) (hderiv c₁ h₁.1 h₁.2)⟩
  by_cases h₂ : a < c₂ ∧ c₂ < b
  · exact ⟨c₂, h₂.1, h₂.2, deriv_eq_zero_of_min h₂.1 h₂.2
      (fun x hx₁ hx₂ => hmin x ⟨le_of_lt hx₁, le_of_lt hx₂⟩) (hderiv c₂ h₂.1 h₂.2)⟩
  -- both extrema are at the endpoints, so `f` is constant
  have e₁ : f c₁ = f a := by
    rcases eq_or_lt_of_le hc₁a with e | e
    · rw [e]
    · have : c₁ = b := le_antisymm hc₁b (not_lt.mp fun h => h₁ ⟨e, h⟩)
      rw [this, hfab]
  have e₂ : f c₂ = f a := by
    rcases eq_or_lt_of_le hc₂a with e | e
    · rw [e]
    · have : c₂ = b := le_antisymm hc₂b (not_lt.mp fun h => h₂ ⟨e, h⟩)
      rw [this, hfab]
  let m := (a + b) / 2
  have hm₁ : a < m := lt_midpoint hab
  have hm₂ : m < b := midpoint_lt hab
  refine ⟨m, hm₁, hm₂, deriv_eq_zero_of_max hm₁ hm₂ (fun x hx₁ hx₂ => ?_) (hderiv m hm₁ hm₂)⟩
  have := hmax x ⟨le_of_lt hx₁, le_of_lt hx₂⟩
  have := hmin m ⟨le_of_lt hm₁, le_of_lt hm₂⟩
  olinarith

/-! ### Mean value theorems -/

/-- **Mean Value Theorem.** -/
theorem mean_value {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ x, a < x → x < b → HasDerivAt f (f' x) x) :
    ∃ c, a < c ∧ c < b ∧ f' c = (f b - f a) / (b - a) := by
  let s := (f b - f a) / (b - a)
  have hba : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  let h : ℝ → ℝ := fun x => f x - s * (x - a)
  have hcont' : ContinuousOn h (Icc a b) :=
    hcont.sub fun c _ => (ContinuousAt.const _ _ s).mul ((ContinuousAt.id _ _).sub (ContinuousAt.const _ _ _))
  have hderiv' : ∀ x, a < x → x < b → HasDerivAt h (f' x - s) x := fun x h₁ h₂ =>
    ((hderiv x h₁ h₂).sub (((HasDerivAt.id x).sub (HasDerivAt.const a x)).const_mul s)).congr_deriv
      (by oring)
  have hha : h a = h b := by
    show f a - s * (a - a) = f b - s * (b - a)
    rw [show s * (b - a) = f b - f a from div_mul_cancel _ hba]; oring
  obtain ⟨c, h₁, h₂, hc⟩ := rolle hab hcont' hderiv' hha
  exact ⟨c, h₁, h₂, eq_of_sub_eq_zero hc⟩

/-- **Cauchy's generalised Mean Value Theorem.** -/
theorem cauchy_mean_value {f f' g g' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hf' : ∀ x, a < x → x < b → HasDerivAt f (f' x) x)
    (hg' : ∀ x, a < x → x < b → HasDerivAt g (g' x) x) :
    ∃ c, a < c ∧ c < b ∧ (f b - f a) * g' c = (g b - g a) * f' c := by
  let h : ℝ → ℝ := fun x => (f b - f a) * g x - (g b - g a) * f x
  have hcont : ContinuousOn h (Icc a b) := fun c hc =>
    ((ContinuousAt.const _ _ _).mul (hg c hc)).sub ((ContinuousAt.const _ _ _).mul (hf c hc))
  have hderiv : ∀ x, a < x → x < b → HasDerivAt h ((f b - f a) * g' x - (g b - g a) * f' x) x :=
    fun x h₁ h₂ => ((hg' x h₁ h₂).const_mul _).sub ((hf' x h₁ h₂).const_mul _)
  have hha : h a = h b := by show (f b - f a) * g a - (g b - g a) * f a = _ - _; oring
  obtain ⟨c, h₁, h₂, hc⟩ := rolle hab hcont hderiv hha
  exact ⟨c, h₁, h₂, eq_of_sub_eq_zero hc⟩

/-- A function with zero derivative on `(a, b)`, continuous on `[a, b]`, is constant. -/
theorem eq_of_deriv_zero {f : ℝ → ℝ} {a b : ℝ} (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ x, a < x → x < b → HasDerivAt f 0 x) : ∀ x, x ∈ Icc a b → f x = f a := by
  rintro x ⟨hx₁, hx₂⟩
  rcases eq_or_lt_of_le hx₁ with e | hax
  · rw [e]
  obtain ⟨c, h₁, h₂, hc⟩ := mean_value (f' := fun _ => 0) hax
    (hcont.mono fun y ⟨hy₁, hy₂⟩ => ⟨hy₁, le_trans hy₂ hx₂⟩)
    (fun y hy₁ hy₂ => hderiv y hy₁ (lt_of_lt_of_le hy₂ hx₂))
  have hne : x - a ≠ 0 := ne_of_gt (sub_pos.mpr hax)
  have := (eq_div_iff hne).mp hc
  rw [zero_mul] at this
  exact (eq_of_sub_eq_zero this.symm)

/-- A function with positive derivative is strictly increasing. -/
theorem strictMono_of_deriv_pos {f f' : ℝ → ℝ} {a b : ℝ} (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ x, a < x → x < b → HasDerivAt f (f' x) x) (hpos : ∀ x, a < x → x < b → 0 < f' x) :
    ∀ x y, x ∈ Icc a b → y ∈ Icc a b → x < y → f x < f y := by
  rintro x y ⟨hx₁, hx₂⟩ ⟨hy₁, hy₂⟩ hxy
  obtain ⟨c, h₁, h₂, hc⟩ := mean_value hxy
    (hcont.mono fun z ⟨hz₁, hz₂⟩ => ⟨le_trans hx₁ hz₁, le_trans hz₂ hy₂⟩)
    (fun z hz₁ hz₂ => hderiv z (lt_of_le_of_lt hx₁ hz₁) (lt_of_lt_of_le hz₂ hy₂))
  have hp := hpos c (lt_of_le_of_lt hx₁ h₁) (lt_of_lt_of_le h₂ hy₂)
  rw [hc] at hp
  have := (lt_div_iff (sub_pos.mpr hxy)).mp hp
  rw [zero_mul] at this
  exact sub_pos.mp this

end RealAnalysis
