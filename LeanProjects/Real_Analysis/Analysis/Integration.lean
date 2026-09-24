import LeanProjects.Real_Analysis.Analysis.Taylor

/-
# The Riemann (Darboux) integral

* **Partitions** of `[a, b]` are lists `[x₁, …, xₙ]` with `a ≤ x₁ ≤ ⋯ ≤ xₙ = b`.
* **Lower / upper sums** `L(f, P)`, `U(f, P)` use `inf` / `sup` of `f` on each piece;
  **Riemann sums** `R(f, P, t)` evaluate `f` at tags `t u v ∈ [u, v]`; `L ≤ R ≤ U`.
* **Refinement.** Inserting points (in sorted order) raises lower sums and lowers upper
  sums.  Insertion commutes, so inserting the points of `P` into `Q` gives the same list
  as inserting those of `Q` into `P`: a *common refinement*.  Hence `L(f,P) ≤ U(f,Q)`.
* The **lower / upper integrals** and **integrability**; **Riemann's criterion**:
  `f` is integrable iff `U(f,P) - L(f,P) < ε` for some `P`, for every `ε > 0`.
* **Continuous functions are integrable** (via uniform continuity); Riemann sums over
  uniform partitions converge to the integral.
* **Additivity** `∫ₐᶜ = ∫ₐᵇ + ∫ᵦᶜ`, bounds `m (b-a) ≤ ∫ₐᵇ f ≤ M (b-a)`.
* **Fundamental Theorem of Calculus**, both parts.
-/

namespace RealAnalysis
open Set

/-! ### Partitions -/

/-- `l = [x₁, …, xₙ]` is a partition of `[a, b]`: `a ≤ x₁ ≤ ⋯ ≤ xₙ = b` (`a = b` if `l = []`). -/
def IsPartition : ℝ → ℝ → List ℝ → Prop
  | a, b, [] => a = b
  | a, b, x :: l => a ≤ x ∧ IsPartition x b l

theorem IsPartition.le : ∀ {a b : ℝ} {l : List ℝ}, IsPartition a b l → a ≤ b
  | _, _, [], h => le_of_eq h
  | _, _, _ :: _, ⟨h₁, h₂⟩ => le_trans h₁ h₂.le

theorem IsPartition.bounds : ∀ {a b : ℝ} {l : List ℝ}, IsPartition a b l →
    ∀ x, x ∈ l → a ≤ x ∧ x ≤ b
  | _, _, [], _, _, hx => absurd hx List.not_mem_nil
  | _, _, y :: l, ⟨h₁, h₂⟩, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨h₁, h₂.le⟩
    · have := h₂.bounds x hx; exact ⟨le_trans h₁ this.1, this.2⟩

theorem IsPartition.append : ∀ {a b c : ℝ} {l₁ l₂ : List ℝ}, IsPartition a b l₁ →
    IsPartition b c l₂ → IsPartition a c (l₁ ++ l₂)
  | _, _, _, [], _, h₁, h₂ => by rw [List.nil_append]; exact (show _ = _ from h₁) ▸ h₂
  | _, _, _, _ :: _, _, ⟨h, h₁⟩, h₂ => ⟨h, h₁.append h₂⟩

/-- The trivial partition `{a, b}`. -/
theorem isPartition_single {a b : ℝ} (h : a ≤ b) : IsPartition a b [b] := ⟨h, rfl⟩

/-- Split a partition at one of its points. -/
theorem IsPartition.split : ∀ {a c : ℝ} {l : List ℝ}, IsPartition a c l → ∀ {b : ℝ}, b ∈ l →
    ∃ l₁ l₂, l = l₁ ++ l₂ ∧ IsPartition a b l₁ ∧ IsPartition b c l₂
  | _, _, [], _, _, hb => absurd hb List.not_mem_nil
  | a, c, x :: l, ⟨h₁, h₂⟩, b, hb => by
    by_cases e : x = b
    · subst e; exact ⟨[x], l, rfl, ⟨h₁, rfl⟩, h₂⟩
    · have hb' : b ∈ l := by
        rcases List.mem_cons.mp hb with h | h
        · exact absurd h.symm e
        · exact h
      obtain ⟨l₁, l₂, rfl, p₁, p₂⟩ := h₂.split hb'
      exact ⟨x :: l₁, l₂, rfl, ⟨h₁, p₁⟩, p₂⟩

/-! ### Sorted insertion -/

open Classical in
/-- Insert a point into a sorted list. -/
noncomputable def ins (y : ℝ) : List ℝ → List ℝ
  | [] => [y]
  | x :: l => if y ≤ x then y :: x :: l else x :: ins y l

theorem ins_nil (y : ℝ) : ins y [] = [y] := rfl
theorem ins_cons_of_le {x y : ℝ} {l : List ℝ} (h : y ≤ x) : ins y (x :: l) = y :: x :: l := if_pos h
theorem ins_cons_of_lt {x y : ℝ} {l : List ℝ} (h : x < y) : ins y (x :: l) = x :: ins y l :=
  if_neg (not_le.mpr h)

theorem mem_ins {x y : ℝ} : ∀ {l : List ℝ}, x ∈ ins y l ↔ x = y ∨ x ∈ l
  | [] => by rw [ins_nil, List.mem_singleton]; exact ⟨Or.inl, fun h => h.elim id (absurd · List.not_mem_nil)⟩
  | z :: l => by
    rcases le_or_lt y z with h | h
    · rw [ins_cons_of_le h, List.mem_cons]
    · rw [ins_cons_of_lt h, List.mem_cons, List.mem_cons, mem_ins]
      constructor
      · rintro (h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)

theorem IsPartition.ins : ∀ {a b : ℝ} {l : List ℝ}, IsPartition a b l → ∀ {y : ℝ}, a ≤ y → y ≤ b →
    IsPartition a b (ins y l)
  | a, b, [], h, y, hy₁, hy₂ => by
    have : a = b := h
    subst this
    exact ⟨hy₁, le_antisymm hy₂ hy₁⟩
  | a, b, x :: l, ⟨h₁, h₂⟩, y, hy₁, hy₂ => by
    rcases le_or_lt y x with h | h
    · rw [ins_cons_of_le h]; exact ⟨hy₁, h, h₂⟩
    · rw [ins_cons_of_lt h]; exact ⟨h₁, h₂.ins (le_of_lt h) hy₂⟩

/-- Sorted insertion commutes. -/
theorem ins_comm (x y : ℝ) : ∀ l : List ℝ, ins x (ins y l) = ins y (ins x l)
  | [] => by
    rcases le_total x y with h | h
    · rw [ins_nil, ins_nil, ins_cons_of_le h]
      rcases eq_or_lt_of_le h with e | e
      · rw [e, ins_cons_of_le (le_refl y)]
      · rw [ins_cons_of_lt e]; rfl
    · rw [ins_nil, ins_nil, ins_cons_of_le h]
      rcases eq_or_lt_of_le h with e | e
      · rw [e, ins_cons_of_le (le_refl x)]
      · rw [ins_cons_of_lt e]; rfl
  | z :: l => by
    rcases le_or_lt x z with hx | hx <;> rcases le_or_lt y z with hy | hy
    · rw [ins_cons_of_le hy, ins_cons_of_le hx]
      rcases lt_trichotomy x y with h | h | h
      · rw [ins_cons_of_le (le_of_lt h), ins_cons_of_lt h, ins_cons_of_le hy]
      · rw [h]
      · rw [ins_cons_of_lt h, ins_cons_of_le hx, ins_cons_of_le (le_of_lt h)]
    · rw [ins_cons_of_lt hy, ins_cons_of_le hx, ins_cons_of_le hx,
        ins_cons_of_lt (lt_of_le_of_lt hx hy), ins_cons_of_lt hy]
    · rw [ins_cons_of_lt hx, ins_cons_of_le hy, ins_cons_of_le hy,
        ins_cons_of_lt (lt_of_le_of_lt hy hx), ins_cons_of_lt hx]
    · rw [ins_cons_of_lt hy, ins_cons_of_lt hx, ins_cons_of_lt hx, ins_cons_of_lt hy, ins_comm x y l]

/-- Insert a list of points. -/
noncomputable def insAll (ps l : List ℝ) : List ℝ := ps.foldr ins l

theorem insAll_cons (p : ℝ) (ps l : List ℝ) : insAll (p :: ps) l = ins p (insAll ps l) := rfl
theorem insAll_nil (l : List ℝ) : insAll [] l = l := rfl

theorem ins_insAll (x : ℝ) : ∀ ps l, ins x (insAll ps l) = insAll ps (ins x l)
  | [], _ => rfl
  | p :: ps, l => by rw [insAll_cons, ins_comm, ins_insAll x ps l, insAll_cons]

theorem insAll_comm : ∀ ps qs l, insAll ps (insAll qs l) = insAll qs (insAll ps l)
  | [], _, _ => rfl
  | p :: ps, qs, l => by rw [insAll_cons, insAll_comm ps qs l, ins_insAll, insAll_cons]

/-- Inserting the points of a sorted list into `[]` gives the list back. -/
theorem insAll_self : ∀ {a b : ℝ} {l : List ℝ}, IsPartition a b l → insAll l [] = l
  | _, _, [], _ => rfl
  | _, _, [x], _ => rfl
  | a, b, x :: y :: l, ⟨_, h₂⟩ => by
    rw [insAll_cons, insAll_self h₂, ins_cons_of_le h₂.1]

theorem IsPartition.insAll {a b : ℝ} {l : List ℝ} (hl : IsPartition a b l) :
    ∀ {ps : List ℝ}, (∀ p, p ∈ ps → a ≤ p ∧ p ≤ b) → IsPartition a b (RealAnalysis.insAll ps l)
  | [], _ => hl
  | p :: ps, h => by
    rw [insAll_cons]
    have := (h p List.mem_cons_self)
    exact (IsPartition.insAll hl fun q hq => h q (List.mem_cons_of_mem p hq)).ins this.1 this.2

/-- The common refinement is symmetric. -/
theorem insAll_swap {a b : ℝ} {P Q : List ℝ} (hP : IsPartition a b P) (hQ : IsPartition a b Q) :
    insAll P Q = insAll Q P := by
  conv => lhs; rw [← insAll_self hQ]
  rw [insAll_comm, insAll_self hP]

/-! ### Bounded functions, infima and suprema on intervals -/

/-- `f` is bounded on `[a, b]`. -/
def BddOn (f : ℝ → ℝ) (a b : ℝ) : Prop := ∃ M, ∀ x, a ≤ x → x ≤ b → |f x| ≤ M

theorem BddOn.mono {f : ℝ → ℝ} {a b u v : ℝ} (h : BddOn f a b) (hu : a ≤ u) (hv : v ≤ b) :
    BddOn f u v := by
  obtain ⟨M, hM⟩ := h
  exact ⟨M, fun x h₁ h₂ => hM x (le_trans hu h₁) (le_trans h₂ hv)⟩

/-- `inf_{[u,v]} f`. -/
noncomputable def infOn (f : ℝ → ℝ) (u v : ℝ) : ℝ := sInf (image f (Icc u v))
/-- `sup_{[u,v]} f`. -/
noncomputable def supOn (f : ℝ → ℝ) (u v : ℝ) : ℝ := sSup (image f (Icc u v))

section InfSup
variable {f : ℝ → ℝ} {u v : ℝ}

theorem BddOn.bddBelow (h : BddOn f u v) : BddBelow (image f (Icc u v)) := by
  obtain ⟨M, hM⟩ := h
  refine ⟨-M, fun y hy => ?_⟩
  obtain ⟨x, ⟨h₁, h₂⟩, e⟩ := hy
  exact e ▸ le_trans (neg_le_neg (hM x h₁ h₂)) (neg_abs_le _)

theorem BddOn.bddAbove (h : BddOn f u v) : BddAbove (image f (Icc u v)) := by
  obtain ⟨M, hM⟩ := h
  refine ⟨M, fun y hy => ?_⟩
  obtain ⟨x, ⟨h₁, h₂⟩, e⟩ := hy
  exact e ▸ le_trans (le_abs_self _) (hM x h₁ h₂)

theorem infOn_le (h : BddOn f u v) {x : ℝ} (h₁ : u ≤ x) (h₂ : x ≤ v) : infOn f u v ≤ f x :=
  sInf_le h.bddBelow ⟨x, ⟨h₁, h₂⟩, rfl⟩

theorem le_supOn (h : BddOn f u v) {x : ℝ} (h₁ : u ≤ x) (h₂ : x ≤ v) : f x ≤ supOn f u v :=
  le_sSup h.bddAbove ⟨x, ⟨h₁, h₂⟩, rfl⟩

theorem le_infOn (huv : u ≤ v) {m : ℝ} (h : ∀ x, u ≤ x → x ≤ v → m ≤ f x) : m ≤ infOn f u v :=
  le_sInf (S := image f (Icc u v)) ⟨f u, u, ⟨le_refl u, huv⟩, rfl⟩ fun _ hy => by
    obtain ⟨x, ⟨h₁, h₂⟩, e⟩ := hy; exact e ▸ h x h₁ h₂

theorem supOn_le (huv : u ≤ v) {M : ℝ} (h : ∀ x, u ≤ x → x ≤ v → f x ≤ M) : supOn f u v ≤ M :=
  sSup_le (S := image f (Icc u v)) ⟨f u, u, ⟨le_refl u, huv⟩, rfl⟩ fun _ hy => by
    obtain ⟨x, ⟨h₁, h₂⟩, e⟩ := hy; exact e ▸ h x h₁ h₂

theorem infOn_le_supOn (h : BddOn f u v) (huv : u ≤ v) : infOn f u v ≤ supOn f u v :=
  le_trans (infOn_le h (le_refl u) huv) (le_supOn h (le_refl u) huv)

/-- Shrinking the interval raises the infimum. -/
theorem infOn_mono {u' v' : ℝ} (h : BddOn f u v) (hu : u ≤ u') (hv : v' ≤ v) (huv' : u' ≤ v') :
    infOn f u v ≤ infOn f u' v' :=
  le_infOn huv' fun _ h₁ h₂ => infOn_le h (le_trans hu h₁) (le_trans h₂ hv)

/-- Shrinking the interval lowers the supremum. -/
theorem supOn_mono {u' v' : ℝ} (h : BddOn f u v) (hu : u ≤ u') (hv : v' ≤ v) (huv' : u' ≤ v') :
    supOn f u' v' ≤ supOn f u v :=
  supOn_le huv' fun _ h₁ h₂ => le_supOn h (le_trans hu h₁) (le_trans h₂ hv)

/-- If `f` varies by at most `ε` on `[u, v]`, then `sup - inf ≤ ε`. -/
theorem supOn_sub_infOn_le (huv : u ≤ v) {ε : ℝ}
    (h : ∀ x y, u ≤ x → x ≤ v → u ≤ y → y ≤ v → |f x - f y| ≤ ε) :
    supOn f u v - infOn f u v ≤ ε := by
  have : supOn f u v ≤ infOn f u v + ε := supOn_le huv fun x hx₁ hx₂ => by
    have : f x - ε ≤ infOn f u v := le_infOn huv fun y hy₁ hy₂ => by
      have := (abs_le.mp (h x y hx₁ hx₂ hy₁ hy₂)).2; olinarith
    olinarith
  olinarith

end InfSup

/-! ### Darboux sums and Riemann sums -/

/-- Lower Darboux sum `L(f, P)` of a partition starting at `a`. -/
noncomputable def lowerSum (f : ℝ → ℝ) : ℝ → List ℝ → ℝ
  | _, [] => 0
  | a, x :: l => infOn f a x * (x - a) + lowerSum f x l

/-- Upper Darboux sum `U(f, P)`. -/
noncomputable def upperSum (f : ℝ → ℝ) : ℝ → List ℝ → ℝ
  | _, [] => 0
  | a, x :: l => supOn f a x * (x - a) + upperSum f x l

/-- A tag function: `tag u v ∈ [u, v]` whenever `u ≤ v`. -/
def IsTag (tag : ℝ → ℝ → ℝ) : Prop := ∀ u v, u ≤ v → u ≤ tag u v ∧ tag u v ≤ v

/-- Riemann sum `R(f, P, tag) = ∑ f(tagᵢ) (xᵢ - xᵢ₋₁)`. -/
noncomputable def riemannSum (f : ℝ → ℝ) (tag : ℝ → ℝ → ℝ) : ℝ → List ℝ → ℝ
  | _, [] => 0
  | a, x :: l => f (tag a x) * (x - a) + riemannSum f tag x l

section Sums
variable {f : ℝ → ℝ}

theorem lowerSum_le_riemannSum {tag : ℝ → ℝ → ℝ} (htag : IsTag tag) :
    ∀ {a b : ℝ} {l : List ℝ}, IsPartition a b l → BddOn f a b →
      lowerSum f a l ≤ riemannSum f tag a l
  | _, _, [], _, _ => le_refl 0
  | a, b, x :: l, ⟨h₁, h₂⟩, hf => by
    have ht := htag a x h₁
    have e := mul_le_mul_of_nonneg_right (infOn_le (hf.mono (le_refl a) h₂.le) ht.1 ht.2)
      (sub_nonneg.mpr h₁)
    have := lowerSum_le_riemannSum htag h₂ (hf.mono h₁ (le_refl b))
    exact add_le_add e this

theorem riemannSum_le_upperSum {tag : ℝ → ℝ → ℝ} (htag : IsTag tag) :
    ∀ {a b : ℝ} {l : List ℝ}, IsPartition a b l → BddOn f a b →
      riemannSum f tag a l ≤ upperSum f a l
  | _, _, [], _, _ => le_refl 0
  | a, b, x :: l, ⟨h₁, h₂⟩, hf => by
    have ht := htag a x h₁
    have e := mul_le_mul_of_nonneg_right (le_supOn (hf.mono (le_refl a) h₂.le) ht.1 ht.2)
      (sub_nonneg.mpr h₁)
    have := riemannSum_le_upperSum htag h₂ (hf.mono h₁ (le_refl b))
    exact add_le_add e this

/-- The left-endpoint tag. -/
theorem isTag_left : IsTag fun u _ => u := fun _ _ h => ⟨le_refl _, h⟩

theorem lowerSum_le_upperSum {a b : ℝ} {l : List ℝ} (hl : IsPartition a b l) (hf : BddOn f a b) :
    lowerSum f a l ≤ upperSum f a l :=
  le_trans (lowerSum_le_riemannSum isTag_left hl hf) (riemannSum_le_upperSum isTag_left hl hf)

/-- Inserting a point raises the lower sum. -/
theorem lowerSum_le_ins : ∀ {a b : ℝ} {l : List ℝ}, IsPartition a b l → BddOn f a b →
    ∀ {y : ℝ}, a ≤ y → y ≤ b → lowerSum f a l ≤ lowerSum f a (ins y l)
  | a, b, [], h, _, y, hy₁, hy₂ => by
    have : a = b := h
    subst this
    have : y = a := le_antisymm hy₂ hy₁
    subst this
    rw [ins_nil]; show (0 : ℝ) ≤ infOn f y y * (y - y) + 0; rw [sub_self, mul_zero, add_zero]; exact le_refl 0
  | a, b, x :: l, ⟨h₁, h₂⟩, hf, y, hy₁, hy₂ => by
    rcases le_or_lt y x with h | h
    · rw [ins_cons_of_le h]
      show infOn f a x * (x - a) + lowerSum f x l ≤
        infOn f a y * (y - a) + (infOn f y x * (x - y) + lowerSum f x l)
      have hf' := hf.mono (le_refl a) h₂.le
      have e₁ := mul_le_mul_of_nonneg_right (infOn_mono hf' (le_refl a) h hy₁) (sub_nonneg.mpr hy₁)
      have e₂ := mul_le_mul_of_nonneg_right (infOn_mono hf' hy₁ (le_refl x) h) (sub_nonneg.mpr h)
      olinarith
    · rw [ins_cons_of_lt h]
      show infOn f a x * (x - a) + lowerSum f x l ≤ infOn f a x * (x - a) + lowerSum f x (ins y l)
      have := lowerSum_le_ins h₂ (hf.mono h₁ (le_refl b)) (le_of_lt h) hy₂
      olinarith

/-- Inserting a point lowers the upper sum. -/
theorem upperSum_ins_le : ∀ {a b : ℝ} {l : List ℝ}, IsPartition a b l → BddOn f a b →
    ∀ {y : ℝ}, a ≤ y → y ≤ b → upperSum f a (ins y l) ≤ upperSum f a l
  | a, b, [], h, _, y, hy₁, hy₂ => by
    have : a = b := h
    subst this
    have : y = a := le_antisymm hy₂ hy₁
    subst this
    rw [ins_nil]; show supOn f y y * (y - y) + 0 ≤ (0 : ℝ); rw [sub_self, mul_zero, add_zero]; exact le_refl 0
  | a, b, x :: l, ⟨h₁, h₂⟩, hf, y, hy₁, hy₂ => by
    rcases le_or_lt y x with h | h
    · rw [ins_cons_of_le h]
      show supOn f a y * (y - a) + (supOn f y x * (x - y) + upperSum f x l) ≤
        supOn f a x * (x - a) + upperSum f x l
      have hf' := hf.mono (le_refl a) h₂.le
      have e₁ := mul_le_mul_of_nonneg_right (supOn_mono hf' (le_refl a) h hy₁) (sub_nonneg.mpr hy₁)
      have e₂ := mul_le_mul_of_nonneg_right (supOn_mono hf' hy₁ (le_refl x) h) (sub_nonneg.mpr h)
      olinarith
    · rw [ins_cons_of_lt h]
      show supOn f a x * (x - a) + upperSum f x (ins y l) ≤ supOn f a x * (x - a) + upperSum f x l
      have := upperSum_ins_le h₂ (hf.mono h₁ (le_refl b)) (le_of_lt h) hy₂
      olinarith

theorem lowerSum_le_insAll {a b : ℝ} {l : List ℝ} (hl : IsPartition a b l) (hf : BddOn f a b) :
    ∀ {ps : List ℝ}, (∀ p, p ∈ ps → a ≤ p ∧ p ≤ b) → lowerSum f a l ≤ lowerSum f a (insAll ps l)
  | [], _ => le_refl _
  | p :: ps, h => by
    have hps : ∀ q, q ∈ ps → a ≤ q ∧ q ≤ b := fun q hq => h q (List.mem_cons_of_mem p hq)
    have hp := h p List.mem_cons_self
    rw [insAll_cons]
    exact le_trans (lowerSum_le_insAll hl hf hps) (lowerSum_le_ins (hl.insAll hps) hf hp.1 hp.2)

theorem upperSum_insAll_le {a b : ℝ} {l : List ℝ} (hl : IsPartition a b l) (hf : BddOn f a b) :
    ∀ {ps : List ℝ}, (∀ p, p ∈ ps → a ≤ p ∧ p ≤ b) → upperSum f a (insAll ps l) ≤ upperSum f a l
  | [], _ => le_refl _
  | p :: ps, h => by
    have hps : ∀ q, q ∈ ps → a ≤ q ∧ q ≤ b := fun q hq => h q (List.mem_cons_of_mem p hq)
    have hp := h p List.mem_cons_self
    rw [insAll_cons]
    exact le_trans (upperSum_ins_le (hl.insAll hps) hf hp.1 hp.2) (upperSum_insAll_le hl hf hps)

/-- **Every lower sum is below every upper sum** (via the common refinement). -/
theorem lowerSum_le_upperSum' {a b : ℝ} {P Q : List ℝ} (hP : IsPartition a b P)
    (hQ : IsPartition a b Q) (hf : BddOn f a b) : lowerSum f a P ≤ upperSum f a Q := by
  have hR : IsPartition a b (insAll Q P) := hP.insAll hQ.bounds
  calc lowerSum f a P ≤ lowerSum f a (insAll Q P) := lowerSum_le_insAll hP hf hQ.bounds
    _ ≤ upperSum f a (insAll Q P) := lowerSum_le_upperSum hR hf
    _ = upperSum f a (insAll P Q) := by rw [insAll_swap hP hQ]
    _ ≤ upperSum f a Q := upperSum_insAll_le hQ hf hP.bounds

theorem lowerSum_append : ∀ {a b : ℝ} {l₁ : List ℝ} (l₂ : List ℝ), IsPartition a b l₁ →
    lowerSum f a (l₁ ++ l₂) = lowerSum f a l₁ + lowerSum f b l₂
  | _, _, [], l₂, h => by
    have e : _ = _ := h
    rw [List.nil_append, e]; show _ = 0 + _; rw [zero_add]
  | a, b, x :: l₁, l₂, ⟨_, h⟩ => by
    show infOn f a x * (x - a) + lowerSum f x (l₁ ++ l₂) =
      infOn f a x * (x - a) + lowerSum f x l₁ + lowerSum f b l₂
    rw [lowerSum_append l₂ h, add_assoc]

theorem upperSum_append : ∀ {a b : ℝ} {l₁ : List ℝ} (l₂ : List ℝ), IsPartition a b l₁ →
    upperSum f a (l₁ ++ l₂) = upperSum f a l₁ + upperSum f b l₂
  | _, _, [], l₂, h => by
    have e : _ = _ := h
    rw [List.nil_append, e]; show _ = 0 + _; rw [zero_add]
  | a, b, x :: l₁, l₂, ⟨_, h⟩ => by
    show supOn f a x * (x - a) + upperSum f x (l₁ ++ l₂) =
      supOn f a x * (x - a) + upperSum f x l₁ + upperSum f b l₂
    rw [upperSum_append l₂ h, add_assoc]

end Sums

/-! ### Lower and upper integrals -/

/-- The set of lower sums over partitions of `[a, b]`. -/
def lowerSums (f : ℝ → ℝ) (a b : ℝ) : Set ℝ := fun s => ∃ P, IsPartition a b P ∧ s = lowerSum f a P
/-- The set of upper sums over partitions of `[a, b]`. -/
def upperSums (f : ℝ → ℝ) (a b : ℝ) : Set ℝ := fun s => ∃ P, IsPartition a b P ∧ s = upperSum f a P

/-- The lower integral `sup_P L(f, P)`. -/
noncomputable def lowerIntegral (f : ℝ → ℝ) (a b : ℝ) : ℝ := sSup (lowerSums f a b)
/-- The upper integral `inf_P U(f, P)`. -/
noncomputable def upperIntegral (f : ℝ → ℝ) (a b : ℝ) : ℝ := sInf (upperSums f a b)

/-- `f` is (Riemann) integrable on `[a, b]`. -/
def IntegrableOn (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  a ≤ b ∧ BddOn f a b ∧ lowerIntegral f a b = upperIntegral f a b

/-- The integral `∫ₐᵇ f`. -/
noncomputable def integral (f : ℝ → ℝ) (a b : ℝ) : ℝ := upperIntegral f a b

section Integrals
variable {f : ℝ → ℝ} {a b : ℝ}

theorem lowerSums_bdd (hab : a ≤ b) (hf : BddOn f a b) : BddAbove (lowerSums f a b) :=
  ⟨upperSum f a [b], fun _ hs => by
    obtain ⟨P, hP, e⟩ := hs; exact e ▸ lowerSum_le_upperSum' hP (isPartition_single hab) hf⟩

theorem upperSums_bdd (hab : a ≤ b) (hf : BddOn f a b) : BddBelow (upperSums f a b) :=
  ⟨lowerSum f a [b], fun _ hs => by
    obtain ⟨P, hP, e⟩ := hs; exact e ▸ lowerSum_le_upperSum' (isPartition_single hab) hP hf⟩

theorem lowerSum_le_lowerIntegral (hf : BddOn f a b) {P : List ℝ} (hP : IsPartition a b P) :
    lowerSum f a P ≤ lowerIntegral f a b :=
  le_sSup (lowerSums_bdd hP.le hf) ⟨P, hP, rfl⟩

theorem upperIntegral_le_upperSum (hf : BddOn f a b) {P : List ℝ} (hP : IsPartition a b P) :
    upperIntegral f a b ≤ upperSum f a P :=
  sInf_le (upperSums_bdd hP.le hf) ⟨P, hP, rfl⟩

theorem lowerIntegral_le_upperSum (hab : a ≤ b) (hf : BddOn f a b) {Q : List ℝ}
    (hQ : IsPartition a b Q) : lowerIntegral f a b ≤ upperSum f a Q :=
  sSup_le (S := lowerSums f a b) ⟨_, [b], isPartition_single hab, rfl⟩ fun _ hs => by
    obtain ⟨P, hP, e⟩ := hs; exact e ▸ lowerSum_le_upperSum' hP hQ hf

theorem lowerSum_le_upperIntegral (hab : a ≤ b) (hf : BddOn f a b) {P : List ℝ}
    (hP : IsPartition a b P) : lowerSum f a P ≤ upperIntegral f a b :=
  le_sInf (S := upperSums f a b) ⟨_, [b], isPartition_single hab, rfl⟩ fun _ hs => by
    obtain ⟨Q, hQ, e⟩ := hs; exact e ▸ lowerSum_le_upperSum' hP hQ hf

/-- `L ≤ U` for the integrals. -/
theorem lowerIntegral_le_upperIntegral (hab : a ≤ b) (hf : BddOn f a b) :
    lowerIntegral f a b ≤ upperIntegral f a b :=
  le_sInf (S := upperSums f a b) ⟨_, [b], isPartition_single hab, rfl⟩ fun _ hs => by
    obtain ⟨Q, hQ, e⟩ := hs; exact e ▸ lowerIntegral_le_upperSum hab hf hQ

/-- **Riemann's integrability criterion.** -/
theorem integrable_iff (hab : a ≤ b) (hf : BddOn f a b) :
    IntegrableOn f a b ↔
      ∀ ε, 0 < ε → ∃ P, IsPartition a b P ∧ upperSum f a P - lowerSum f a P < ε := by
  constructor
  · rintro ⟨_, _, heq⟩ ε hε
    obtain ⟨_, ⟨P₁, hP₁, rfl⟩, h₁⟩ := exists_gt_of_lt_sSup (S := lowerSums f a b)
      ⟨_, [b], isPartition_single hab, rfl⟩
      (lowerSums_bdd hab hf) (sub_lt_self (a := lowerIntegral f a b) (half_pos hε))
    obtain ⟨_, ⟨P₂, hP₂, rfl⟩, h₂⟩ := exists_lt_of_sInf_lt (S := upperSums f a b)
      ⟨_, [b], isPartition_single hab, rfl⟩
      (upperSums_bdd hab hf) (lt_add_of_pos_right (upperIntegral f a b) (half_pos hε))
    refine ⟨insAll P₁ P₂, hP₂.insAll hP₁.bounds, ?_⟩
    have k₁ := upperSum_insAll_le hP₂ hf hP₁.bounds
    have k₂ : lowerSum f a P₁ ≤ lowerSum f a (insAll P₁ P₂) := by
      rw [insAll_swap hP₁ hP₂]; exact lowerSum_le_insAll hP₁ hf hP₂.bounds
    olinarith
  · intro h
    refine ⟨hab, hf, le_antisymm (lowerIntegral_le_upperIntegral hab hf) ?_⟩
    apply le_of_forall_pos_lt_add
    intro ε hε
    obtain ⟨P, hP, hPε⟩ := h ε hε
    have := lowerSum_le_lowerIntegral hf hP
    have := upperIntegral_le_upperSum hf hP
    olinarith

theorem IntegrableOn.integral_eq_lower (h : IntegrableOn f a b) :
    integral f a b = lowerIntegral f a b := h.2.2.symm

/-- Bounds on the integral: `m (b - a) ≤ ∫ₐᵇ f ≤ M (b - a)`. -/
theorem integral_bounds (h : IntegrableOn f a b) {m M : ℝ}
    (hm : ∀ x, a ≤ x → x ≤ b → m ≤ f x) (hM : ∀ x, a ≤ x → x ≤ b → f x ≤ M) :
    m * (b - a) ≤ integral f a b ∧ integral f a b ≤ M * (b - a) := by
  obtain ⟨hab, hf, heq⟩ := h
  have hP := isPartition_single hab
  constructor
  · have e₁ : m * (b - a) ≤ lowerSum f a [b] := by
      show m * (b - a) ≤ infOn f a b * (b - a) + 0
      rw [add_zero]; exact mul_le_mul_of_nonneg_right (le_infOn hab hm) (sub_nonneg.mpr hab)
    have e₂ := lowerSum_le_lowerIntegral hf hP
    show m * (b - a) ≤ upperIntegral f a b
    rw [← heq]; exact le_trans e₁ e₂
  · have e₁ : upperSum f a [b] ≤ M * (b - a) := by
      show supOn f a b * (b - a) + 0 ≤ M * (b - a)
      rw [add_zero]; exact mul_le_mul_of_nonneg_right (supOn_le hab hM) (sub_nonneg.mpr hab)
    exact le_trans (upperIntegral_le_upperSum hf hP) e₁

/-- **Riemann sums approximate the integral**: for every `ε > 0` there is a partition
all of whose refinements, with any tags, give Riemann sums within `ε` of `∫ₐᵇ f`. -/
theorem riemannSum_approx (h : IntegrableOn f a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ P, IsPartition a b P ∧ ∀ (ps : List ℝ), (∀ p, p ∈ ps → a ≤ p ∧ p ≤ b) →
      ∀ tag, IsTag tag → |riemannSum f tag a (insAll ps P) - integral f a b| < ε := by
  obtain ⟨hab, hf, heq⟩ := h
  obtain ⟨P, hP, hPε⟩ := (integrable_iff hab hf).mp ⟨hab, hf, heq⟩ ε hε
  refine ⟨P, hP, fun ps hps tag htag => ?_⟩
  have hR := hP.insAll hps
  have r₁ := lowerSum_le_riemannSum htag hR hf
  have r₂ := riemannSum_le_upperSum htag hR hf
  have u₁ := upperSum_insAll_le hP hf hps
  have u₂ := lowerSum_le_insAll hP hf hps
  have i₁ := lowerSum_le_lowerIntegral hf hR
  have i₂ := upperIntegral_le_upperSum hf hR
  show |riemannSum f tag a (insAll ps P) - upperIntegral f a b| < ε
  rw [← heq] at i₂ ⊢
  apply abs_lt_of <;> olinarith

end Integrals

/-! ### Continuous functions are integrable -/

/-- The uniform partition of `[x, x + k h]` into `k` steps of length `h`. -/
noncomputable def unif (x h : ℝ) : Nat → List ℝ
  | 0 => []
  | k + 1 => (x + h) :: unif (x + h) h k

theorem unif_isPartition {h : ℝ} (hh : 0 ≤ h) : ∀ (x : ℝ) (k : Nat),
    IsPartition x (x + (k : ℝ) * h) (unif x h k)
  | x, 0 => by show x = x + ((0 : Nat) : ℝ) * h; rw [natCast_zero]; oring
  | x, k + 1 => by
    refine ⟨le_add_of_nonneg_right x hh, ?_⟩
    have := unif_isPartition hh (x + h) k
    have e : x + h + (k : ℝ) * h = x + ((k + 1 : Nat) : ℝ) * h := by rw [natCast_succ]; oring
    exact e ▸ this

/-- Every step of a partition has length at most `h`. -/
def MeshLE (h : ℝ) : ℝ → List ℝ → Prop
  | _, [] => True
  | a, x :: l => x - a ≤ h ∧ MeshLE h x l

theorem unif_mesh (h : ℝ) : ∀ (x : ℝ) (k : Nat), MeshLE h x (unif x h k)
  | _, 0 => trivial
  | x, k + 1 => ⟨by olinarith, unif_mesh h (x + h) k⟩

/-- If `f` oscillates by at most `ε` on each piece, `U - L ≤ ε (b - a)`. -/
theorem upperSum_sub_lowerSum_le {f : ℝ → ℝ} {A B h ε : ℝ}
    (hosc : ∀ u v, A ≤ u → u ≤ v → v ≤ B → v - u ≤ h → supOn f u v - infOn f u v ≤ ε) :
    ∀ {a b : ℝ} {l : List ℝ}, A ≤ a → b ≤ B → IsPartition a b l → MeshLE h a l →
      upperSum f a l - lowerSum f a l ≤ ε * (b - a)
  | a, b, [], _, _, hl, _ => by
    have : a = b := hl
    subst this
    show (0 : ℝ) - 0 ≤ ε * (a - a); rw [sub_self, sub_self, mul_zero]; exact le_refl 0
  | a, b, x :: l, hA, hB, ⟨h₁, h₂⟩, ⟨m₁, m₂⟩ => by
    have ih := upperSum_sub_lowerSum_le hosc (le_trans hA h₁) hB h₂ m₂
    have e := mul_le_mul_of_nonneg_right (hosc a x hA h₁ (le_trans h₂.le hB) m₁) (sub_nonneg.mpr h₁)
    show supOn f a x * (x - a) + upperSum f x l - (infOn f a x * (x - a) + lowerSum f x l) ≤ ε * (b - a)
    have : (supOn f a x - infOn f a x) * (x - a) = supOn f a x * (x - a) - infOn f a x * (x - a) := by
      oring
    olinarith

/-- The key estimate: for continuous `f`, uniform partitions with small mesh have small
`U - L`. -/
theorem continuous_small_oscillation {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Nat, ∀ n, N ≤ n → upperSum f a (unif a ((b - a) / ((n : ℝ) + 1)) (n + 1)) -
      lowerSum f a (unif a ((b - a) / ((n : ℝ) + 1)) (n + 1)) < ε := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let ε' := ε / (b - a) / 2
  have hε' : 0 < ε' := half_pos (div_pos hε hba)
  obtain ⟨δ, hδ, huc⟩ := hf.uniformlyContinuousOn_Icc ε' hε'
  obtain ⟨N, hN⟩ := Real.archimedean ((b - a) / δ)
  refine ⟨N, fun n hn => ?_⟩
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := add_pos_of_nonneg_of_pos (natCast_nonneg n) zero_lt_one
  let h := (b - a) / ((n : ℝ) + 1)
  have hh : 0 ≤ h := div_nonneg (le_of_lt hba) (le_of_lt hn1)
  have hhδ : h < δ := by
    show (b - a) / ((n : ℝ) + 1) < δ
    rw [div_lt_iff hn1]
    rw [div_lt_iff hδ] at hN
    have : (N : ℝ) ≤ n := natCast_le_natCast hn
    have := mul_le_mul_of_nonneg_right this (le_of_lt hδ)
    olinarith
  have hend : a + ((n + 1 : Nat) : ℝ) * h = b := by
    show a + ((n + 1 : Nat) : ℝ) * ((b - a) / ((n : ℝ) + 1)) = b
    rw [natCast_succ, ← mul_div_assoc, mul_div_cancel_left _ (ne_of_gt hn1)]; oring
  have hP := unif_isPartition hh a (n + 1)
  rw [hend] at hP
  have hosc : ∀ u v, a ≤ u → u ≤ v → v ≤ b → v - u ≤ h → supOn f u v - infOn f u v ≤ ε' := by
    intro u v hau huv hvb hvu
    refine supOn_sub_infOn_le huv fun x y hx₁ hx₂ hy₁ hy₂ => le_of_lt (huc x ⟨?_, ?_⟩ y ⟨?_, ?_⟩ ?_)
    · olinarith
    · olinarith
    · olinarith
    · olinarith
    · apply abs_lt_of <;> olinarith
  have := upperSum_sub_lowerSum_le hosc (le_refl a) (le_refl b) hP (unif_mesh h a (n + 1))
  have e : ε' * (b - a) = ε / 2 := by
    have k : ε / (b - a) * (b - a) = ε := div_mul_cancel _ (ne_of_gt hba)
    calc ε / (b - a) / 2 * (b - a) = (ε / (b - a) * (b - a)) / 2 := by oring
      _ = ε / 2 := by rw [k]
  have := half_lt_self hε
  olinarith

/-- The uniform partition of `[a, b]` into `n + 1` equal pieces. -/
theorem unif_partition {a b : ℝ} (hab : a ≤ b) (n : Nat) :
    IsPartition a b (unif a ((b - a) / ((n : ℝ) + 1)) (n + 1)) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := add_pos_of_nonneg_of_pos (natCast_nonneg n) zero_lt_one
  have hh : 0 ≤ (b - a) / ((n : ℝ) + 1) := div_nonneg (sub_nonneg.mpr hab) (le_of_lt hn1)
  have hend : a + ((n + 1 : Nat) : ℝ) * ((b - a) / ((n : ℝ) + 1)) = b := by
    rw [natCast_succ, ← mul_div_assoc, mul_div_cancel_left _ (ne_of_gt hn1)]; oring
  have := unif_isPartition hh a (n + 1)
  rwa [hend] at this

/-- **Continuous functions are integrable.** -/
theorem integrable_of_continuous {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) : IntegrableOn f a b := by
  have hbdd : BddOn f a b := by
    obtain ⟨M, hM⟩ := hf.bounded_Icc
    exact ⟨M, fun x h₁ h₂ => hM x ⟨h₁, h₂⟩⟩
  refine (integrable_iff hab hbdd).mpr fun ε hε => ?_
  rcases eq_or_lt_of_le hab with e | hlt
  · refine ⟨[b], isPartition_single hab, ?_⟩
    show supOn f a b * (b - a) + 0 - (infOn f a b * (b - a) + 0) < ε
    rw [e, sub_self, mul_zero, mul_zero, add_zero, sub_self]; exact hε
  · obtain ⟨N, hN⟩ := continuous_small_oscillation hlt hf hε
    exact ⟨_, unif_partition hab N, hN N (Nat.le_refl N)⟩

/-- For continuous `f`, Riemann sums over uniform partitions (with any tags) converge to
the integral. -/
theorem riemannSum_tendsto_integral {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) {tag : ℝ → ℝ → ℝ} (htag : IsTag tag) :
    ConvergesTo (fun n => riemannSum f tag a (unif a ((b - a) / ((n : ℝ) + 1)) (n + 1)))
      (integral f a b) := by
  obtain ⟨_, hbdd, heq⟩ := integrable_of_continuous (le_of_lt hab) hf
  intro ε hε
  obtain ⟨N, hN⟩ := continuous_small_oscillation hab hf hε
  refine ⟨N, fun n hn => ?_⟩
  have hP := unif_partition (le_of_lt hab) n
  have r₁ := lowerSum_le_riemannSum htag hP hbdd
  have r₂ := riemannSum_le_upperSum htag hP hbdd
  have i₁ := lowerSum_le_lowerIntegral hbdd hP
  have i₂ := upperIntegral_le_upperSum hbdd hP
  have := hN n hn
  show |riemannSum f tag a (unif a ((b - a) / ((n : ℝ) + 1)) (n + 1)) - upperIntegral f a b| < ε
  rw [← heq] at i₂ ⊢
  apply abs_lt_of <;> olinarith

/-! ### Additivity over intervals -/

section Additivity
variable {f : ℝ → ℝ} {a b c : ℝ}

theorem lowerIntegral_add (hab : a ≤ b) (hbc : b ≤ c) (hf : BddOn f a c) :
    lowerIntegral f a c = lowerIntegral f a b + lowerIntegral f b c := by
  have hac := le_trans hab hbc
  have hf₁ : BddOn f a b := hf.mono (le_refl a) hbc
  have hf₂ : BddOn f b c := hf.mono hab (le_refl c)
  apply le_antisymm
  · refine sSup_le (S := lowerSums f a c) ⟨_, [c], isPartition_single hac, rfl⟩ fun s hs => ?_
    obtain ⟨P, hP, rfl⟩ := hs
    have hR := hP.ins hab hbc
    obtain ⟨l₁, l₂, e, p₁, p₂⟩ := hR.split (mem_ins.mpr (Or.inl rfl))
    have k₁ := lowerSum_le_ins hP hf hab hbc
    rw [e, lowerSum_append l₂ p₁] at k₁
    have := lowerSum_le_lowerIntegral hf₁ p₁
    have := lowerSum_le_lowerIntegral hf₂ p₂
    olinarith
  · have key : ∀ P₂, IsPartition b c P₂ → lowerSum f b P₂ ≤ lowerIntegral f a c - lowerIntegral f a b := by
      intro P₂ hP₂
      have : lowerIntegral f a b ≤ lowerIntegral f a c - lowerSum f b P₂ := by
        refine sSup_le (S := lowerSums f a b) ⟨_, [b], isPartition_single hab, rfl⟩ fun s hs => ?_
        obtain ⟨P₁, hP₁, rfl⟩ := hs
        have := lowerSum_le_lowerIntegral hf (hP₁.append hP₂)
        rw [lowerSum_append P₂ hP₁] at this
        olinarith
      olinarith
    have : lowerIntegral f b c ≤ lowerIntegral f a c - lowerIntegral f a b :=
      sSup_le (S := lowerSums f b c) ⟨_, [c], isPartition_single hbc, rfl⟩ fun s hs => by
        obtain ⟨P₂, hP₂, rfl⟩ := hs; exact key P₂ hP₂
    olinarith

theorem upperIntegral_add (hab : a ≤ b) (hbc : b ≤ c) (hf : BddOn f a c) :
    upperIntegral f a c = upperIntegral f a b + upperIntegral f b c := by
  have hac := le_trans hab hbc
  have hf₁ : BddOn f a b := hf.mono (le_refl a) hbc
  have hf₂ : BddOn f b c := hf.mono hab (le_refl c)
  apply le_antisymm
  · have key : ∀ P₂, IsPartition b c P₂ →
        upperIntegral f a c - upperIntegral f a b ≤ upperSum f b P₂ := by
      intro P₂ hP₂
      have : upperIntegral f a c - upperSum f b P₂ ≤ upperIntegral f a b := by
        refine le_sInf (S := upperSums f a b) ⟨_, [b], isPartition_single hab, rfl⟩ fun s hs => ?_
        obtain ⟨P₁, hP₁, rfl⟩ := hs
        have := upperIntegral_le_upperSum hf (hP₁.append hP₂)
        rw [upperSum_append P₂ hP₁] at this
        olinarith
      olinarith
    have : upperIntegral f a c - upperIntegral f a b ≤ upperIntegral f b c :=
      le_sInf (S := upperSums f b c) ⟨_, [c], isPartition_single hbc, rfl⟩ fun s hs => by
        obtain ⟨P₂, hP₂, rfl⟩ := hs; exact key P₂ hP₂
    olinarith
  · refine le_sInf (S := upperSums f a c) ⟨_, [c], isPartition_single hac, rfl⟩ fun s hs => ?_
    obtain ⟨P, hP, rfl⟩ := hs
    have hR := hP.ins hab hbc
    obtain ⟨l₁, l₂, e, p₁, p₂⟩ := hR.split (mem_ins.mpr (Or.inl rfl))
    have k₁ := upperSum_ins_le hP hf hab hbc
    rw [e, upperSum_append l₂ p₁] at k₁
    have := upperIntegral_le_upperSum hf₁ p₁
    have := upperIntegral_le_upperSum hf₂ p₂
    olinarith

/-- **Additivity of the integral.** If `f` is integrable on `[a, c]` and `a ≤ b ≤ c`, then
`f` is integrable on `[a, b]` and `[b, c]` and `∫ₐᶜ f = ∫ₐᵇ f + ∫ᵦᶜ f`. -/
theorem IntegrableOn.split (h : IntegrableOn f a c) (hab : a ≤ b) (hbc : b ≤ c) :
    IntegrableOn f a b ∧ IntegrableOn f b c ∧ integral f a c = integral f a b + integral f b c := by
  obtain ⟨_, hf, heq⟩ := h
  have hf₁ : BddOn f a b := hf.mono (le_refl a) hbc
  have hf₂ : BddOn f b c := hf.mono hab (le_refl c)
  have hl := lowerIntegral_add hab hbc hf
  have hu := upperIntegral_add hab hbc hf
  have k₁ := lowerIntegral_le_upperIntegral hab hf₁
  have k₂ := lowerIntegral_le_upperIntegral hbc hf₂
  refine ⟨⟨hab, hf₁, by olinarith⟩, ⟨hbc, hf₂, by olinarith⟩, hu⟩

/-- Conversely, integrability on `[a, b]` and `[b, c]` gives integrability on `[a, c]`. -/
theorem IntegrableOn.join (h₁ : IntegrableOn f a b) (h₂ : IntegrableOn f b c) :
    IntegrableOn f a c ∧ integral f a c = integral f a b + integral f b c := by
  obtain ⟨hab, hf₁, e₁⟩ := h₁
  obtain ⟨hbc, hf₂, e₂⟩ := h₂
  have hf : BddOn f a c := by
    obtain ⟨M₁, hM₁⟩ := hf₁
    obtain ⟨M₂, hM₂⟩ := hf₂
    refine ⟨max M₁ M₂, fun x h₁ h₂ => ?_⟩
    rcases le_total x b with h | h
    · exact le_trans (hM₁ x h₁ h) (le_max_left _ _)
    · exact le_trans (hM₂ x h h₂) (le_max_right _ _)
  have hl := lowerIntegral_add hab hbc hf
  have hu := upperIntegral_add hab hbc hf
  exact ⟨⟨le_trans hab hbc, hf, by olinarith⟩, hu⟩

end Additivity

/-! ### The Fundamental Theorem of Calculus -/

/-- On a piece `[u, v]`, the increment of an antiderivative lies between `inf f · (v - u)`
and `sup f · (v - u)` (by the Mean Value Theorem). -/
theorem antideriv_piece {f F : ℝ → ℝ} {a b u v : ℝ} (hf : BddOn f a b)
    (hF : ContinuousOn F (Icc a b)) (hderiv : ∀ x, a < x → x < b → HasDerivAt F (f x) x)
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
    infOn f u v * (v - u) ≤ F v - F u ∧ F v - F u ≤ supOn f u v * (v - u) := by
  rcases eq_or_lt_of_le huv with e | hlt
  · subst e; rw [sub_self, sub_self, mul_zero, mul_zero]; exact ⟨le_refl 0, le_refl 0⟩
  obtain ⟨c, hc₁, hc₂, hc⟩ := mean_value (f := F) (f' := f) hlt
    (hF.mono fun x ⟨h₁, h₂⟩ => ⟨le_trans hau h₁, le_trans h₂ hvb⟩)
    (fun x h₁ h₂ => hderiv x (lt_of_le_of_lt hau h₁) (lt_of_lt_of_le h₂ hvb))
  have hne : v - u ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
  have e : F v - F u = f c * (v - u) := ((eq_div_iff hne).mp hc).symm
  have hf' := hf.mono hau hvb
  rw [e]
  exact ⟨mul_le_mul_of_nonneg_right (infOn_le hf' (le_of_lt hc₁) (le_of_lt hc₂)) (le_of_lt (sub_pos.mpr hlt)),
    mul_le_mul_of_nonneg_right (le_supOn hf' (le_of_lt hc₁) (le_of_lt hc₂)) (le_of_lt (sub_pos.mpr hlt))⟩

theorem antideriv_sums {f F : ℝ → ℝ} {a b : ℝ} (hf : BddOn f a b)
    (hF : ContinuousOn F (Icc a b)) (hderiv : ∀ x, a < x → x < b → HasDerivAt F (f x) x) :
    ∀ {u : ℝ} {l : List ℝ}, a ≤ u → IsPartition u b l →
      lowerSum f u l ≤ F b - F u ∧ F b - F u ≤ upperSum f u l
  | u, [], _, hl => by
    have : u = b := hl
    subst this
    rw [sub_self]; exact ⟨le_refl 0, le_refl 0⟩
  | u, x :: l, hau, ⟨h₁, h₂⟩ => by
    have p := antideriv_piece hf hF hderiv hau h₁ h₂.le
    have ih := antideriv_sums hf hF hderiv (le_trans hau h₁) h₂
    show infOn f u x * (x - u) + lowerSum f x l ≤ F b - F u ∧
      F b - F u ≤ supOn f u x * (x - u) + upperSum f x l
    constructor <;> olinarith

/-- **Fundamental Theorem of Calculus, part 1** (evaluation). If `f` is integrable on
`[a, b]` and `F' = f` on `(a, b)` with `F` continuous on `[a, b]`, then
`∫ₐᵇ f = F b - F a`. -/
theorem ftc_evaluation {f F : ℝ → ℝ} {a b : ℝ} (hf : IntegrableOn f a b)
    (hF : ContinuousOn F (Icc a b)) (hderiv : ∀ x, a < x → x < b → HasDerivAt F (f x) x) :
    integral f a b = F b - F a := by
  obtain ⟨hab, hbdd, heq⟩ := hf
  have h₁ : lowerIntegral f a b ≤ F b - F a :=
    sSup_le (S := lowerSums f a b) ⟨_, [b], isPartition_single hab, rfl⟩ fun s hs => by
      obtain ⟨P, hP, rfl⟩ := hs; exact (antideriv_sums hbdd hF hderiv (le_refl a) hP).1
  have h₂ : F b - F a ≤ upperIntegral f a b :=
    le_sInf (S := upperSums f a b) ⟨_, [b], isPartition_single hab, rfl⟩ fun s hs => by
      obtain ⟨P, hP, rfl⟩ := hs; exact (antideriv_sums hbdd hF hderiv (le_refl a) hP).2
  show upperIntegral f a b = F b - F a
  rw [← heq] at h₂ ⊢
  exact le_antisymm h₁ h₂

theorem abs_div_sub_lt {D h k e ε : ℝ} (hh : h ≠ 0) (hD : |D - k * h| ≤ e * |h|) (he : e < ε) :
    |D / h - k| < ε := by
  have e₁ : D / h - k = (D - k * h) / h := by
    rw [← div_sub_div_same, mul_div_cancel _ hh]
  rw [e₁, abs_div]
  have hpos : 0 < |h| := abs_pos hh
  exact lt_of_le_of_lt ((div_le_iff hpos).mpr hD) he

/-- **Fundamental Theorem of Calculus, part 2** (continuity). If `f` is integrable on
`[a, b]`, then `G x = ∫ₐˣ f` is continuous on `[a, b]`. -/
theorem ftc_continuous {f : ℝ → ℝ} {a b : ℝ} (hf : IntegrableOn f a b) :
    ContinuousOn (fun x => integral f a x) (Icc a b) := by
  obtain ⟨M, hM⟩ := hf.2.1
  have hMpos : 0 < |M| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg M) zero_lt_one
  intro c ⟨hc₁, hc₂⟩ ε hε
  refine ⟨ε / (|M| + 1), div_pos hε hMpos, fun x ⟨hx₁, hx₂⟩ hxc => ?_⟩
  show |integral f a x - integral f a c| < ε
  have hbnd : ∀ u v, a ≤ u → u ≤ v → v ≤ b → |integral f a v - integral f a u| ≤ (|M| + 1) * (v - u) := by
    intro u v hau huv hvb
    obtain ⟨hIv, _, _⟩ := hf.split (le_trans hau huv) hvb
    obtain ⟨_, hIuv, e⟩ := hIv.split hau huv
    have bnd := integral_bounds hIuv (m := -(|M| + 1)) (M := |M| + 1)
      (fun t h₁ h₂ => by have := (abs_le.mp (hM t (le_trans hau h₁) (le_trans h₂ hvb))).1
                         have := le_abs_self M; olinarith)
      (fun t h₁ h₂ => by have := (abs_le.mp (hM t (le_trans hau h₁) (le_trans h₂ hvb))).2
                         have := le_abs_self M; olinarith)
    rw [e]
    apply abs_le_of
    · have := bnd.2; olinarith
    · have := bnd.1; olinarith
  have hxc' := abs_lt.mp hxc
  have key : (|M| + 1) * (ε / (|M| + 1)) = ε := by
    rw [mul_comm, div_mul_cancel _ (ne_of_gt hMpos)]
  rcases le_total c x with h | h
  · have := hbnd c x hc₁ h hx₂
    have := mul_lt_mul_of_pos_left (show x - c < ε / (|M| + 1) by olinarith) hMpos
    olinarith
  · have := hbnd x c hx₁ h hc₂
    rw [abs_sub_comm] at this
    have := mul_lt_mul_of_pos_left (show c - x < ε / (|M| + 1) by olinarith) hMpos
    olinarith

/-- **Fundamental Theorem of Calculus, part 2** (differentiation). If `f` is integrable on
`[a, b]` and continuous at `c ∈ (a, b)`, then `G x = ∫ₐˣ f` is differentiable at `c` with
`G'(c) = f(c)`. -/
theorem ftc_derivative {f : ℝ → ℝ} {a b c : ℝ} (hf : IntegrableOn f a b) (hc₁ : a < c) (hc₂ : c < b)
    (hcont : ContinuousAt f (Icc a b) c) : HasDerivAt (fun x => integral f a x) (f c) c := by
  intro ε hε
  obtain ⟨δ₀, hδ₀, hδf⟩ := hcont (ε / 2) (half_pos hε)
  let δ := min δ₀ (min (c - a) (b - c))
  have hδ : 0 < δ := lt_min hδ₀ (lt_min (sub_pos.mpr hc₁) (sub_pos.mpr hc₂))
  refine ⟨δ, hδ, fun x _ hx hxδ => ?_⟩
  have d₁ := min_le_left δ₀ (min (c - a) (b - c))
  have d₂ := min_le_left (c - a) (b - c)
  have d₃ := min_le_right (c - a) (b - c)
  have d₄ := min_le_right δ₀ (min (c - a) (b - c))
  have hxδ' := abs_lt.mp hxδ
  have hxa : a < x := by olinarith
  have hxb : x < b := by olinarith
  have hne : x - c ≠ 0 := fun e => by rw [e, abs_zero] at hx; exact lt_irrefl 0 hx
  show |(integral f a x - integral f a c) / (x - c) - f c| < ε
  refine abs_div_sub_lt hne ?_ (half_lt_self hε)
  -- `f` is within `ε/2` of `f c` between `c` and `x`
  have near : ∀ t, a ≤ t → t ≤ b → |t - c| < δ₀ → f c - ε / 2 ≤ f t ∧ f t ≤ f c + ε / 2 := by
    intro t h₁ h₂ h₃
    have := abs_lt.mp (hδf t ⟨h₁, h₂⟩ h₃)
    constructor <;> olinarith
  rcases lt_or_le c x with h | h
  · obtain ⟨hIx, _, _⟩ := hf.split (le_of_lt hxa) (le_of_lt hxb)
    obtain ⟨_, hIcx, e⟩ := hIx.split (le_of_lt hc₁) (le_of_lt h)
    have bnd := integral_bounds hIcx (m := f c - ε / 2) (M := f c + ε / 2)
      (fun t h₁ h₂ => (near t (by olinarith) (by olinarith) (by apply abs_lt_of <;> olinarith)).1)
      (fun t h₁ h₂ => (near t (by olinarith) (by olinarith) (by apply abs_lt_of <;> olinarith)).2)
    rw [e, abs_of_pos (sub_pos.mpr h)]
    apply abs_le_of <;> olinarith [bnd.1, bnd.2]
  · have hxc : x < c := lt_of_le_of_ne h fun e => hne (by rw [e, sub_self])
    obtain ⟨hIc, _, _⟩ := hf.split (le_of_lt hc₁) (le_of_lt hc₂)
    obtain ⟨_, hIxc, e⟩ := hIc.split (le_of_lt hxa) (le_of_lt hxc)
    have bnd := integral_bounds hIxc (m := f c - ε / 2) (M := f c + ε / 2)
      (fun t h₁ h₂ => (near t (by olinarith) (by olinarith) (by apply abs_lt_of <;> olinarith)).1)
      (fun t h₁ h₂ => (near t (by olinarith) (by olinarith) (by apply abs_lt_of <;> olinarith)).2)
    rw [e, abs_of_neg (sub_neg.mpr hxc)]
    apply abs_le_of <;> olinarith [bnd.1, bnd.2]

end RealAnalysis
