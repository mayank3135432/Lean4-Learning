import LeanProjects.Real_Analysis.Analysis.FunctionalLimits

/-
# Continuous functions

* `ContinuousAt f A c` (ε–δ) and its **sequential characterisation**;
* continuity at a limit point ↔ `lim_{x→c} f x = f c`;
* sums, products, quotients and compositions of continuous functions;
* continuous images of compact sets are compact;
* **Extreme Value Theorem**, **Intermediate Value Theorem**;
* uniform continuity, and **continuous on compact ⇒ uniformly continuous**.
-/

namespace RealAnalysis
open Set

/-- `f` is continuous at `c`, relative to the domain `A`. -/
def ContinuousAt (f : ℝ → ℝ) (A : Set ℝ) (c : ℝ) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ x, x ∈ A → |x - c| < δ → |f x - f c| < ε

/-- `f` is continuous on `A`. -/
def ContinuousOn (f : ℝ → ℝ) (A : Set ℝ) : Prop := ∀ c, c ∈ A → ContinuousAt f A c

/-- `f` is uniformly continuous on `A`. -/
def UniformlyContinuousOn (f : ℝ → ℝ) (A : Set ℝ) : Prop :=
  ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ x, x ∈ A → ∀ y, y ∈ A → |x - y| < δ → |f x - f y| < ε

/-- **Sequential characterisation of continuity.** -/
theorem continuousAt_iff_seq {f : ℝ → ℝ} {A : Set ℝ} {c : ℝ} :
    ContinuousAt f A c ↔ ∀ x : Nat → ℝ, (∀ n, x n ∈ A) → ConvergesTo x c →
      ConvergesTo (fun n => f (x n)) (f c) := by
  constructor
  · intro h x hx hconv ε hε
    obtain ⟨δ, hδ, hf⟩ := h ε hε
    obtain ⟨N, hN⟩ := hconv δ hδ
    exact ⟨N, fun n hn => hf (x n) (hx n) (hN n hn)⟩
  · intro h
    refine Classical.byContradiction fun hno => ?_
    have : ∃ ε, 0 < ε ∧ ∀ δ, 0 < δ → ∃ x, x ∈ A ∧ |x - c| < δ ∧ ε ≤ |f x - f c| := by
      refine Classical.byContradiction fun hno' => hno fun ε hε => ?_
      refine Classical.byContradiction fun hno'' => hno' ⟨ε, hε, fun δ hδ => ?_⟩
      refine Classical.byContradiction fun h3 => hno'' ⟨δ, hδ, fun x hx h1 => ?_⟩
      exact not_le.mp fun h4 => h3 ⟨x, hx, h1, h4⟩
    obtain ⟨ε, hε, hbad⟩ := this
    let x : Nat → ℝ := fun n => Classical.choose (hbad _ (one_div_succ_pos n))
    have hx : ∀ n, x n ∈ A ∧ |x n - c| < 1 / ((n : ℝ) + 1) ∧ ε ≤ |f (x n) - f c| :=
      fun n => Classical.choose_spec (hbad _ (one_div_succ_pos n))
    obtain ⟨N, hN⟩ := h x (fun n => (hx n).1) (converges_of_abs_lt_inv fun n => (hx n).2.1) ε hε
    exact lt_irrefl _ (lt_of_le_of_lt (hx N).2.2 (hN N (Nat.le_refl N)))

/-- At a limit point of the domain, continuity means `lim_{x→c} f x = f c`. -/
theorem continuousAt_iff_funLimit {f : ℝ → ℝ} {A : Set ℝ} {c : ℝ} :
    ContinuousAt f A c ↔ FunLimit f A c (f c) := by
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hf⟩ := h ε hε
    exact ⟨δ, hδ, fun x hx _ h2 => hf x hx h2⟩
  · intro h ε hε
    obtain ⟨δ, hδ, hf⟩ := h ε hε
    refine ⟨δ, hδ, fun x hx hxc => ?_⟩
    by_cases e : x = c
    · rw [e, sub_self, abs_zero]; exact hε
    · exact hf x hx (abs_pos fun e' => e (eq_of_sub_eq_zero e')) hxc

namespace ContinuousAt
variable {f g : ℝ → ℝ} {A : Set ℝ} {c : ℝ}

theorem const (A : Set ℝ) (c k : ℝ) : ContinuousAt (fun _ => k) A c := fun _ hε =>
  ⟨1, zero_lt_one, fun _ _ _ => by rw [sub_self, abs_zero]; exact hε⟩

theorem id (A : Set ℝ) (c : ℝ) : ContinuousAt (fun x => x) A c := fun ε hε =>
  ⟨ε, hε, fun _ _ h => h⟩

theorem add (hf : ContinuousAt f A c) (hg : ContinuousAt g A c) :
    ContinuousAt (fun x => f x + g x) A c :=
  continuousAt_iff_seq.mpr fun x hx hconv =>
    (continuousAt_iff_seq.mp hf x hx hconv).add (continuousAt_iff_seq.mp hg x hx hconv)

theorem neg (hf : ContinuousAt f A c) : ContinuousAt (fun x => -f x) A c :=
  continuousAt_iff_seq.mpr fun x hx hconv => (continuousAt_iff_seq.mp hf x hx hconv).neg

theorem sub (hf : ContinuousAt f A c) (hg : ContinuousAt g A c) :
    ContinuousAt (fun x => f x - g x) A c :=
  continuousAt_iff_seq.mpr fun x hx hconv =>
    (continuousAt_iff_seq.mp hf x hx hconv).sub (continuousAt_iff_seq.mp hg x hx hconv)

theorem mul (hf : ContinuousAt f A c) (hg : ContinuousAt g A c) :
    ContinuousAt (fun x => f x * g x) A c :=
  continuousAt_iff_seq.mpr fun x hx hconv =>
    (continuousAt_iff_seq.mp hf x hx hconv).mul (continuousAt_iff_seq.mp hg x hx hconv)

theorem div (hf : ContinuousAt f A c) (hg : ContinuousAt g A c) (hgc : g c ≠ 0) :
    ContinuousAt (fun x => f x / g x) A c :=
  continuousAt_iff_seq.mpr fun x hx hconv =>
    (continuousAt_iff_seq.mp hf x hx hconv).div (continuousAt_iff_seq.mp hg x hx hconv) hgc

/-- Composition of continuous functions. -/
theorem comp {B : Set ℝ} (hg : ContinuousAt g B (f c)) (hf : ContinuousAt f A c)
    (hmap : ∀ x, x ∈ A → f x ∈ B) : ContinuousAt (fun x => g (f x)) A c :=
  continuousAt_iff_seq.mpr fun x hx hconv =>
    continuousAt_iff_seq.mp hg (fun n => f (x n)) (fun n => hmap _ (hx n))
      (continuousAt_iff_seq.mp hf x hx hconv)

theorem pow (hf : ContinuousAt f A c) (n : Nat) : ContinuousAt (fun x => f x ^ n) A c := by
  induction n with
  | zero => exact const A c 1
  | succ n ih => exact ih.mul hf

/-- Continuity on a larger domain gives continuity on a smaller one. -/
theorem mono {B : Set ℝ} (hf : ContinuousAt f A c) (hBA : B ⊆ A) : ContinuousAt f B c :=
  fun ε hε => by
    obtain ⟨δ, hδ, h⟩ := hf ε hε
    exact ⟨δ, hδ, fun x hx => h x (hBA x hx)⟩

end ContinuousAt

theorem ContinuousOn.mono {f : ℝ → ℝ} {A B : Set ℝ} (hf : ContinuousOn f A) (hBA : B ⊆ A) :
    ContinuousOn f B := fun c hc => (hf c (hBA c hc)).mono hBA

theorem ContinuousOn.add {f g : ℝ → ℝ} {A : Set ℝ} (hf : ContinuousOn f A) (hg : ContinuousOn g A) :
    ContinuousOn (fun x => f x + g x) A := fun c hc => (hf c hc).add (hg c hc)

theorem ContinuousOn.sub {f g : ℝ → ℝ} {A : Set ℝ} (hf : ContinuousOn f A) (hg : ContinuousOn g A) :
    ContinuousOn (fun x => f x - g x) A := fun c hc => (hf c hc).sub (hg c hc)

theorem ContinuousOn.mul {f g : ℝ → ℝ} {A : Set ℝ} (hf : ContinuousOn f A) (hg : ContinuousOn g A) :
    ContinuousOn (fun x => f x * g x) A := fun c hc => (hf c hc).mul (hg c hc)

theorem ContinuousOn.neg {f : ℝ → ℝ} {A : Set ℝ} (hf : ContinuousOn f A) :
    ContinuousOn (fun x => -f x) A := fun c hc => (hf c hc).neg

theorem continuousOn_const (A : Set ℝ) (k : ℝ) : ContinuousOn (fun _ => k) A :=
  fun c _ => ContinuousAt.const A c k

theorem continuousOn_id (A : Set ℝ) : ContinuousOn (fun x => x) A :=
  fun c _ => ContinuousAt.id A c

/-! ### Compactness and the Extreme Value Theorem -/

/-- The continuous image of a (sequentially) compact set is (sequentially) compact. -/
theorem SeqCompact.image {f : ℝ → ℝ} {K : Set ℝ} (hK : SeqCompact K) (hf : ContinuousOn f K) :
    SeqCompact (image f K) := by
  intro y hy
  let x : Nat → ℝ := fun n => Classical.choose (hy n)
  have hx : ∀ n, x n ∈ K ∧ f (x n) = y n := fun n => Classical.choose_spec (hy n)
  obtain ⟨φ, hφ, L, hLK, hL⟩ := hK x (fun n => (hx n).1)
  refine ⟨φ, hφ, f L, ⟨L, hLK, rfl⟩, ?_⟩
  have := continuousAt_iff_seq.mp (hf L hLK) (fun n => x (φ n)) (fun n => (hx _).1) hL
  intro ε hε
  obtain ⟨N, hN⟩ := this ε hε
  exact ⟨N, fun n hn => by
    show |y (φ n) - f L| < ε
    rw [← (hx (φ n)).2]; exact hN n hn⟩

theorem IsCompact.image {f : ℝ → ℝ} {K : Set ℝ} (hK : IsCompact K) (hf : ContinuousOn f K) :
    IsCompact (image f K) :=
  isCompact_iff_seqCompact.mpr ((isCompact_iff_seqCompact.mp hK).image hf)

/-- **Extreme Value Theorem.** A continuous function on a nonempty compact set attains
its maximum and its minimum. -/
theorem extreme_value {f : ℝ → ℝ} {K : Set ℝ} (hK : IsCompact K) (hne : Set.Nonempty K)
    (hf : ContinuousOn f K) :
    (∃ c, c ∈ K ∧ ∀ x, x ∈ K → f x ≤ f c) ∧ (∃ d, d ∈ K ∧ ∀ x, x ∈ K → f d ≤ f x) := by
  have hI := hK.image hf
  obtain ⟨M, hM⟩ := hI.bounded
  obtain ⟨x₀, hx₀⟩ := hne
  have hIne : Set.Nonempty (image f K) := ⟨f x₀, x₀, hx₀, rfl⟩
  have hup : BddAbove (image f K) := ⟨M, fun y hy => le_trans (le_abs_self y) (hM y hy)⟩
  have hlo : BddBelow (image f K) := ⟨-M, fun y hy => le_trans (neg_le_neg (hM y hy)) (neg_abs_le y)⟩
  have hcl := hI.isClosed
  -- the supremum and infimum of `f(K)` belong to the closed set `f(K)`
  have hsup : sSup (image f K) ∈ image f K := by
    refine Classical.byContradiction fun hno => hno (hcl _ fun ε hε => ?_)
    obtain ⟨y, hy, hlt⟩ := exists_gt_of_lt_sSup hIne hup (sub_lt_self (a := sSup (image f K)) hε)
    have := le_sSup hup hy
    refine ⟨y, hy, fun e => hno (e ▸ hy), ?_⟩
    apply abs_lt_of <;> olinarith
  have hinf : sInf (image f K) ∈ image f K := by
    refine Classical.byContradiction fun hno => hno (hcl _ fun ε hε => ?_)
    obtain ⟨y, hy, hlt⟩ := exists_lt_of_sInf_lt hIne hlo (lt_add_of_pos_right (sInf (image f K)) hε)
    have := sInf_le hlo hy
    refine ⟨y, hy, fun e => hno (e ▸ hy), ?_⟩
    apply abs_lt_of <;> olinarith
  obtain ⟨c, hc, hfc⟩ := hsup
  obtain ⟨d, hd, hfd⟩ := hinf
  exact ⟨⟨c, hc, fun x hx => hfc ▸ le_sSup hup ⟨x, hx, rfl⟩⟩,
    ⟨d, hd, fun x hx => hfd ▸ sInf_le hlo ⟨x, hx, rfl⟩⟩⟩

/-- **Extreme Value Theorem** on a closed interval. -/
theorem extreme_value_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    (∃ c, c ∈ Icc a b ∧ ∀ x, x ∈ Icc a b → f x ≤ f c) ∧
      (∃ d, d ∈ Icc a b ∧ ∀ x, x ∈ Icc a b → f d ≤ f x) :=
  extreme_value (Icc_isCompact a b) ⟨a, le_refl a, hab⟩ hf

/-- A continuous function on `[a, b]` is bounded. -/
theorem ContinuousOn.bounded_Icc {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    ∃ M, ∀ x, x ∈ Icc a b → |f x| ≤ M := by
  by_cases hab : a ≤ b
  · obtain ⟨⟨c, _, hc⟩, ⟨d, _, hd⟩⟩ := extreme_value_Icc hab hf
    refine ⟨|f c| + |f d|, fun x hx => abs_le_of ?_ ?_⟩
    · have := hc x hx; have := le_abs_self (f c); have := abs_nonneg (f d); olinarith
    · have := hd x hx; have := neg_le_abs (f d); have := abs_nonneg (f c); olinarith
  · exact ⟨0, fun x ⟨h₁, h₂⟩ => absurd (le_trans h₁ h₂) hab⟩

/-! ### The Intermediate Value Theorem -/

/-- **Intermediate Value Theorem.** If `f` is continuous on `[a, b]` and
`f a < y < f b`, then `f c = y` for some `c ∈ (a, b)`. -/
theorem intermediate_value {f : ℝ → ℝ} {a b y : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (ha : f a < y) (hb : y < f b) : ∃ c, a < c ∧ c < b ∧ f c = y := by
  let S : Set ℝ := fun x => a ≤ x ∧ x ≤ b ∧ f x < y
  have haS : a ∈ S := ⟨le_refl a, hab, ha⟩
  have hbdd : BddAbove S := ⟨b, fun x hx => hx.2.1⟩
  let c := sSup S
  have hac : a ≤ c := le_sSup hbdd haS
  have hcb : c ≤ b := sSup_le ⟨a, haS⟩ fun x hx => hx.2.1
  have hcI : c ∈ Icc a b := ⟨hac, hcb⟩
  have key : f c = y := by
    rcases lt_trichotomy (f c) y with hlt | heq | hgt
    · -- if `f c < y`, then `f < y` a bit to the right of `c`
      exfalso
      have hcb' : c < b := lt_of_le_of_ne hcb fun e => by rw [e] at hlt; exact lt_asymm hlt hb
      obtain ⟨δ, hδ, hδf⟩ := hf c hcI (y - f c) (sub_pos.mpr hlt)
      let x := min (c + δ / 2) b
      have hx₁ : c < x := lt_min (lt_add_of_pos_right c (half_pos hδ)) hcb'
      have hx₂ : x ≤ b := min_le_right _ _
      have hxc : |x - c| < δ := by
        have := min_le_left (c + δ / 2) b
        apply abs_lt_of <;> olinarith
      have hfx := abs_lt.mp (hδf x ⟨by olinarith, hx₂⟩ hxc)
      have : x ∈ S := ⟨by olinarith, hx₂, by olinarith⟩
      have := le_sSup hbdd this
      olinarith
    · exact heq
    · -- if `f c > y`, then `f > y` on a neighbourhood of `c`, contradicting `c = sup S`
      exfalso
      have hac' : a < c := lt_of_le_of_ne hac fun e => by rw [← e] at hgt; exact lt_asymm hgt ha
      obtain ⟨δ, hδ, hδf⟩ := hf c hcI (f c - y) (sub_pos.mpr hgt)
      obtain ⟨s, ⟨hs₁, hs₂, hs₃⟩, hs⟩ := exists_gt_of_lt_sSup ⟨a, haS⟩ hbdd (sub_lt_self (a := c) hδ)
      have hsc : s ≤ c := le_sSup hbdd ⟨hs₁, hs₂, hs₃⟩
      have hsd : |s - c| < δ := by apply abs_lt_of <;> olinarith
      have := abs_lt.mp (hδf s ⟨hs₁, hs₂⟩ hsd)
      olinarith
  refine ⟨c, ?_, ?_, key⟩
  · exact lt_of_le_of_ne hac fun e => by rw [← e] at key; rw [key] at ha; exact lt_irrefl y ha
  · exact lt_of_le_of_ne hcb fun e => by rw [e] at key; rw [key] at hb; exact lt_irrefl y hb

/-- **Intermediate Value Theorem** for decreasing crossings. -/
theorem intermediate_value' {f : ℝ → ℝ} {a b y : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (ha : y < f a) (hb : f b < y) : ∃ c, a < c ∧ c < b ∧ f c = y := by
  obtain ⟨c, h₁, h₂, h₃⟩ := intermediate_value (f := fun x => -f x) (y := -y) hab hf.neg
    (neg_lt_neg ha) (neg_lt_neg hb)
  exact ⟨c, h₁, h₂, neg_inj h₃⟩

/-! ### Uniform continuity -/

theorem UniformlyContinuousOn.continuousOn {f : ℝ → ℝ} {A : Set ℝ}
    (h : UniformlyContinuousOn f A) : ContinuousOn f A := fun c hc ε hε => by
  obtain ⟨δ, hδ, hf⟩ := h ε hε
  exact ⟨δ, hδ, fun x hx hxc => hf x hx c hc hxc⟩

/-- **A continuous function on a compact set is uniformly continuous.** -/
theorem IsCompact.uniformlyContinuousOn {f : ℝ → ℝ} {K : Set ℝ} (hK : IsCompact K)
    (hf : ContinuousOn f K) : UniformlyContinuousOn f K := by
  refine Classical.byContradiction fun hno => ?_
  have : ∃ ε, 0 < ε ∧ ∀ δ, 0 < δ → ∃ x y, x ∈ K ∧ y ∈ K ∧ |x - y| < δ ∧ ε ≤ |f x - f y| := by
    refine Classical.byContradiction fun hno' => hno fun ε hε => ?_
    refine Classical.byContradiction fun hno'' => hno' ⟨ε, hε, fun δ hδ => ?_⟩
    refine Classical.byContradiction fun h3 => hno'' ⟨δ, hδ, fun x hx y hy h1 => ?_⟩
    exact not_le.mp fun h4 => h3 ⟨x, y, hx, hy, h1, h4⟩
  obtain ⟨ε, hε, hbad⟩ := this
  let p : Nat → ℝ × ℝ := fun n => let h := hbad _ (one_div_succ_pos n)
    (Classical.choose h, Classical.choose (Classical.choose_spec h))
  have hp : ∀ n, (p n).1 ∈ K ∧ (p n).2 ∈ K ∧ |(p n).1 - (p n).2| < 1 / ((n : ℝ) + 1) ∧
      ε ≤ |f (p n).1 - f (p n).2| := fun n =>
    Classical.choose_spec (Classical.choose_spec (hbad _ (one_div_succ_pos n)))
  obtain ⟨φ, hφ, L, hLK, hL⟩ := (isCompact_iff_seqCompact.mp hK) (fun n => (p n).1) (fun n => (hp n).1)
  -- the second coordinates converge to the same limit
  have hL' : ConvergesTo (fun n => (p (φ n)).2) L := by
    have hd : ConvergesTo (fun n => (p (φ n)).1 - (p (φ n)).2) 0 := by
      refine ConvergesTo.squeeze (a := fun n => -(1 / ((n : ℝ) + 1))) (c := fun n => 1 / ((n : ℝ) + 1))
        (by have := converges_one_div.neg; rwa [neg_zero] at this) converges_one_div
        (fun n => ?_) (fun n => ?_)
      all_goals
        have h1 := abs_lt.mp (hp (φ n)).2.2.1
        have h2 : (n : ℝ) ≤ φ n := natCast_le_natCast (hφ.le_apply n)
        have h3 : 1 / ((φ n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
          rw [one_div, one_div]
          exact inv_le_inv_of_le (add_pos_of_nonneg_of_pos (natCast_nonneg n) zero_lt_one) (by olinarith)
        olinarith
    have := hL.sub hd
    rw [sub_zero] at this
    refine ConvergesTo.of_eventually_eq this ⟨0, fun n _ => ?_⟩
    show (p (φ n)).1 - ((p (φ n)).1 - (p (φ n)).2) = (p (φ n)).2
    oring
  have h1 := continuousAt_iff_seq.mp (hf L hLK) _ (fun n => (hp (φ n)).1) hL
  have h2 := continuousAt_iff_seq.mp (hf L hLK) _ (fun n => (hp (φ n)).2.1) hL'
  obtain ⟨N, hN⟩ := h1.sub h2 ε hε
  have := hN N (Nat.le_refl N)
  rw [sub_self, sub_zero] at this
  exact lt_irrefl _ (lt_of_le_of_lt (hp (φ N)).2.2.2 this)

/-- Continuous functions on `[a, b]` are uniformly continuous. -/
theorem ContinuousOn.uniformlyContinuousOn_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) : UniformlyContinuousOn f (Icc a b) :=
  (Icc_isCompact a b).uniformlyContinuousOn hf

end RealAnalysis
