import LeanProjects.Real_Analysis.Analysis.Sequences
import LeanProjects.Real_Analysis.Basic.Finsets

/-
# Topology of the real line

* ε-neighbourhoods, **open sets**, **limit points**, **closed sets**,
  **interior** and **closure**, with their basic properties;
* `closed ↔ complement open`; closed sets contain the limits of their sequences;
  the closure of `ℚ` is `ℝ`;
* **compact sets** (every open cover has a finite subcover) and sequential compactness;
* **Heine–Borel**: `K` compact ↔ `K` closed and bounded ↔ `K` sequentially compact.
-/

namespace RealAnalysis
open Set

/-- The ε-neighbourhood `V_ε(x) = (x - ε, x + ε)`. -/
def nbhd (x ε : ℝ) : Set ℝ := fun y => |y - x| < ε

theorem mem_nbhd {x ε y : ℝ} : y ∈ nbhd x ε ↔ |y - x| < ε := Iff.rfl

/-- `U` is open if every point of `U` has an ε-neighbourhood inside `U`. -/
def IsOpen (U : Set ℝ) : Prop := ∀ x, x ∈ U → ∃ ε, 0 < ε ∧ nbhd x ε ⊆ U

/-- `x` is a limit point of `A`: every neighbourhood of `x` meets `A` away from `x`. -/
def LimitPoint (A : Set ℝ) (x : ℝ) : Prop := ∀ ε, 0 < ε → ∃ y, y ∈ A ∧ y ≠ x ∧ |y - x| < ε

/-- `x ∈ A` is isolated if it is not a limit point of `A`. -/
def IsolatedPoint (A : Set ℝ) (x : ℝ) : Prop := x ∈ A ∧ ¬ LimitPoint A x

/-- `F` is closed if it contains all its limit points. -/
def IsClosed (F : Set ℝ) : Prop := ∀ x, LimitPoint F x → x ∈ F

/-- The interior: points with a neighbourhood inside `A`. -/
def interior (A : Set ℝ) : Set ℝ := fun x => ∃ ε, 0 < ε ∧ nbhd x ε ⊆ A

/-- The closure: `A` together with its limit points. -/
def closure (A : Set ℝ) : Set ℝ := A ∪ (fun x => LimitPoint A x)

/-- A bounded set of reals. -/
def Bounded (A : Set ℝ) : Prop := ∃ M, ∀ x, x ∈ A → |x| ≤ M

/-- The closed interval `[a, b]`. -/
def Icc (a b : ℝ) : Set ℝ := fun x => a ≤ x ∧ x ≤ b
/-- The open interval `(a, b)`. -/
def Ioo (a b : ℝ) : Set ℝ := fun x => a < x ∧ x < b

/-! ### Open sets -/

theorem nbhd_isOpen (x ε : ℝ) : IsOpen (nbhd x ε) := by
  intro y hy
  have hy' : |y - x| < ε := hy
  refine ⟨ε - |y - x|, sub_pos.mpr hy', fun z hz => ?_⟩
  have hz' : |z - y| < ε - |y - x| := hz
  show |z - x| < ε
  have := abs_sub_le z y x
  olinarith

theorem Ioo_isOpen (a b : ℝ) : IsOpen (Ioo a b) := by
  intro x ⟨ha, hb⟩
  refine ⟨min (x - a) (b - x), lt_min (sub_pos.mpr ha) (sub_pos.mpr hb), fun y hy => ?_⟩
  have h := abs_lt.mp (mem_nbhd.mp hy)
  have := min_le_left (x - a) (b - x)
  have := min_le_right (x - a) (b - x)
  constructor <;> olinarith

theorem isOpen_univ : IsOpen (univ : Set ℝ) := fun _ _ => ⟨1, zero_lt_one, fun _ _ => trivial⟩

theorem isOpen_empty : IsOpen (∅ : Set ℝ) := fun _ h => False.elim h

/-- An arbitrary union of open sets is open. -/
theorem isOpen_iUnion {ι : Type} {U : ι → Set ℝ} (h : ∀ i, IsOpen (U i)) : IsOpen (iUnion U) := by
  rintro x ⟨i, hx⟩
  obtain ⟨ε, hε, hsub⟩ := h i x hx
  exact ⟨ε, hε, fun y hy => ⟨i, hsub y hy⟩⟩

/-- A finite (binary) intersection of open sets is open. -/
theorem isOpen_inter {U V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V) : IsOpen (U ∩ V) := by
  rintro x ⟨hxU, hxV⟩
  obtain ⟨ε₁, h₁, s₁⟩ := hU x hxU
  obtain ⟨ε₂, h₂, s₂⟩ := hV x hxV
  refine ⟨min ε₁ ε₂, lt_min h₁ h₂, fun y hy => ⟨s₁ y ?_, s₂ y ?_⟩⟩
  · exact lt_of_lt_of_le (mem_nbhd.mp hy) (min_le_left _ _)
  · exact lt_of_lt_of_le (mem_nbhd.mp hy) (min_le_right _ _)

theorem isOpen_union {U V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V) : IsOpen (U ∪ V) := by
  rintro x (hx | hx)
  · obtain ⟨ε, hε, s⟩ := hU x hx; exact ⟨ε, hε, fun y hy => Or.inl (s y hy)⟩
  · obtain ⟨ε, hε, s⟩ := hV x hx; exact ⟨ε, hε, fun y hy => Or.inr (s y hy)⟩

/-! ### Limit points and closed sets -/

/-- Limit points are exactly limits of sequences in `A` avoiding `x`. -/
theorem limitPoint_iff_seq {A : Set ℝ} {x : ℝ} :
    LimitPoint A x ↔ ∃ a : Nat → ℝ, (∀ n, a n ∈ A ∧ a n ≠ x) ∧ ConvergesTo a x := by
  constructor
  · intro h
    have hpos : ∀ n : Nat, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n =>
      div_pos zero_lt_one (add_pos_of_nonneg_of_pos (natCast_nonneg n) zero_lt_one)
    let a : Nat → ℝ := fun n => Classical.choose (h _ (hpos n))
    have ha : ∀ n, a n ∈ A ∧ a n ≠ x ∧ |a n - x| < 1 / ((n : ℝ) + 1) := fun n =>
      Classical.choose_spec (h _ (hpos n))
    refine ⟨a, fun n => ⟨(ha n).1, (ha n).2.1⟩, ?_⟩
    have hlo : ConvergesTo (fun n => x - 1 / ((n : ℝ) + 1)) x := by
      have := (ConvergesTo.const x).sub converges_one_div; rwa [sub_zero] at this
    have hhi : ConvergesTo (fun n => x + 1 / ((n : ℝ) + 1)) x := by
      have := (ConvergesTo.const x).add converges_one_div; rwa [add_zero] at this
    refine ConvergesTo.squeeze hlo hhi (fun n => ?_) (fun n => ?_) <;>
      have := abs_lt.mp (ha n).2.2 <;> olinarith
  · rintro ⟨a, ha, hconv⟩ ε hε
    obtain ⟨N, hN⟩ := hconv ε hε
    exact ⟨a N, (ha N).1, (ha N).2, hN N (Nat.le_refl N)⟩

/-- **A set is closed iff its complement is open.** -/
theorem isClosed_iff_isOpen_compl {F : Set ℝ} : IsClosed F ↔ IsOpen Fᶜ := by
  constructor
  · intro hF x hx
    refine Classical.byContradiction fun hno => hx (hF x fun ε hε => ?_)
    refine Classical.byContradiction fun hno' => hno ⟨ε, hε, fun y hy hyF => hno' ⟨y, hyF, ?_, hy⟩⟩
    intro e; rw [e] at hyF; exact hx hyF
  · intro hU x hx
    refine Classical.byContradiction fun hxF => ?_
    obtain ⟨ε, hε, hsub⟩ := hU x hxF
    obtain ⟨y, hyF, _, hy⟩ := hx ε hε
    exact hsub y hy hyF

theorem isOpen_iff_isClosed_compl {U : Set ℝ} : IsOpen U ↔ IsClosed Uᶜ := by
  rw [isClosed_iff_isOpen_compl, compl_compl]

/-- Closed sets contain the limits of their convergent sequences. -/
theorem IsClosed.mem_of_tendsto {F : Set ℝ} (hF : IsClosed F) {a : Nat → ℝ} {L : ℝ}
    (ha : ∀ n, a n ∈ F) (hL : ConvergesTo a L) : L ∈ F := by
  refine Classical.byContradiction fun hLF => hLF (hF L fun ε hε => ?_)
  obtain ⟨N, hN⟩ := hL ε hε
  exact ⟨a N, ha N, fun e => hLF (e ▸ ha N), hN N (Nat.le_refl N)⟩

/-- Conversely, a set containing the limits of its sequences is closed. -/
theorem isClosed_of_seq {F : Set ℝ}
    (h : ∀ a : Nat → ℝ, ∀ L, (∀ n, a n ∈ F) → ConvergesTo a L → L ∈ F) : IsClosed F := by
  intro x hx
  obtain ⟨a, ha, hconv⟩ := limitPoint_iff_seq.mp hx
  exact h a x (fun n => (ha n).1) hconv

theorem Icc_isClosed (a b : ℝ) : IsClosed (Icc a b) :=
  isClosed_of_seq fun _ _ hmem hL =>
    ⟨hL.ge_of_forall_ge fun n => (hmem n).1, hL.le_of_forall_le fun n => (hmem n).2⟩

theorem isClosed_iInter {ι : Type} {F : ι → Set ℝ} (h : ∀ i, IsClosed (F i)) :
    IsClosed (iInter F) := by
  rw [isClosed_iff_isOpen_compl, compl_iInter]
  exact isOpen_iUnion fun i => isClosed_iff_isOpen_compl.mp (h i)

theorem isClosed_union {F G : Set ℝ} (hF : IsClosed F) (hG : IsClosed G) : IsClosed (F ∪ G) := by
  rw [isClosed_iff_isOpen_compl, compl_union]
  exact isOpen_inter (isClosed_iff_isOpen_compl.mp hF) (isClosed_iff_isOpen_compl.mp hG)

/-! ### Interior -/

theorem interior_subset (A : Set ℝ) : interior A ⊆ A := by
  rintro x ⟨ε, hε, hsub⟩
  exact hsub x (by show |x - x| < ε; rw [sub_self, abs_zero]; exact hε)

theorem interior_isOpen (A : Set ℝ) : IsOpen (interior A) := by
  rintro x ⟨ε, hε, hsub⟩
  refine ⟨ε, hε, fun y hy => ?_⟩
  obtain ⟨δ, hδ, hsub'⟩ := nbhd_isOpen x ε y hy
  exact ⟨δ, hδ, fun z hz => hsub z (hsub' z hz)⟩

/-- The interior is the largest open subset. -/
theorem subset_interior {A U : Set ℝ} (hU : IsOpen U) (h : U ⊆ A) : U ⊆ interior A := by
  intro x hx
  obtain ⟨ε, hε, hsub⟩ := hU x hx
  exact ⟨ε, hε, fun y hy => h y (hsub y hy)⟩

theorem isOpen_iff_interior_eq {A : Set ℝ} : IsOpen A ↔ interior A = A := by
  constructor
  · intro h; exact Subset.antisymm (interior_subset A) (subset_interior h (Subset.refl A))
  · intro h; rw [← h]; exact interior_isOpen A

/-! ### Closure -/

theorem subset_closure (A : Set ℝ) : A ⊆ closure A := fun _ h => Or.inl h

/-- `x ∈ closure A` iff every neighbourhood of `x` meets `A`. -/
theorem mem_closure_iff {A : Set ℝ} {x : ℝ} :
    x ∈ closure A ↔ ∀ ε, 0 < ε → ∃ y, y ∈ A ∧ |y - x| < ε := by
  constructor
  · rintro (hx | hx) ε hε
    · exact ⟨x, hx, by rw [sub_self, abs_zero]; exact hε⟩
    · obtain ⟨y, hy, _, h⟩ := hx ε hε; exact ⟨y, hy, h⟩
  · intro h
    by_cases hx : x ∈ A
    · exact Or.inl hx
    · refine Or.inr fun ε hε => ?_
      obtain ⟨y, hy, hyx⟩ := h ε hε
      exact ⟨y, hy, fun e => hx (e ▸ hy), hyx⟩

/-- The complement of the closure is the interior of the complement. -/
theorem compl_closure (A : Set ℝ) : (closure A)ᶜ = interior Aᶜ := by
  apply Set.ext; intro x
  constructor
  · intro hx
    rw [mem_compl, mem_closure_iff] at hx
    refine Classical.byContradiction fun hno => hx fun ε hε => ?_
    refine Classical.byContradiction fun hno' => hno ⟨ε, hε, fun y hy hyA => hno' ⟨y, hyA, hy⟩⟩
  · rintro ⟨ε, hε, hsub⟩ hx
    obtain ⟨y, hy, hyx⟩ := mem_closure_iff.mp hx ε hε
    exact hsub y hyx hy

theorem closure_isClosed (A : Set ℝ) : IsClosed (closure A) := by
  rw [isClosed_iff_isOpen_compl, compl_closure]; exact interior_isOpen _

/-- The closure is the smallest closed superset. -/
theorem closure_subset {A F : Set ℝ} (hF : IsClosed F) (h : A ⊆ F) : closure A ⊆ F := by
  rintro x (hx | hx)
  · exact h x hx
  · refine hF x fun ε hε => ?_
    obtain ⟨y, hy, hne, hyx⟩ := hx ε hε
    exact ⟨y, h y hy, hne, hyx⟩

theorem isClosed_iff_closure_eq {A : Set ℝ} : IsClosed A ↔ closure A = A := by
  constructor
  · intro h; exact Subset.antisymm (closure_subset h (Subset.refl A)) (subset_closure A)
  · intro h; rw [← h]; exact closure_isClosed A

/-- **ℚ is dense in ℝ**: the closure of the rationals is everything. -/
theorem closure_rat : closure (fun x => ∃ q : ℚ, x = Real.ofRat q) = univ := by
  apply Set.ext; intro x
  refine ⟨fun _ => trivial, fun _ => mem_closure_iff.mpr fun ε hε => ?_⟩
  obtain ⟨q, hq⟩ := Real.exists_rat_near x hε
  exact ⟨Real.ofRat q, ⟨q, rfl⟩, by rw [abs_sub_comm]; exact hq⟩

/-! ### Compactness -/

/-- `K` is compact: every open cover has a finite subcover. -/
def IsCompact (K : Set ℝ) : Prop :=
  ∀ (ι : Type) (U : ι → Set ℝ), (∀ i, IsOpen (U i)) → K ⊆ iUnion U →
    ∃ F : Finset ι, K ⊆ Finset.biUnion F U

/-- `K` is sequentially compact: every sequence in `K` has a subsequence converging in `K`. -/
def SeqCompact (K : Set ℝ) : Prop :=
  ∀ a : Nat → ℝ, (∀ n, a n ∈ K) →
    ∃ φ : Nat → Nat, StrictMonoNat φ ∧ ∃ L, L ∈ K ∧ ConvergesTo (fun n => a (φ n)) L

/-- **Closed bounded intervals are compact.** -/
theorem Icc_isCompact (a b : ℝ) : IsCompact (Icc a b) := by
  intro ι U hU hcover
  by_cases hab : a ≤ b
  case neg => exact ⟨∅, fun x ⟨h₁, h₂⟩ => absurd (le_trans h₁ h₂) hab⟩
  -- `S` = the points `t ∈ [a, b]` such that `[a, t]` has a finite subcover
  let S : Set ℝ := fun t => a ≤ t ∧ t ≤ b ∧ ∃ F : Finset ι, Icc a t ⊆ Finset.biUnion F U
  obtain ⟨i₀, hi₀⟩ := hcover a ⟨le_refl a, hab⟩
  have haS : a ∈ S := ⟨le_refl a, hab, {i₀}, fun x ⟨h₁, h₂⟩ => by
    have : x = a := le_antisymm h₂ h₁
    exact ⟨i₀, Finset.mem_singleton.mpr rfl, this ▸ hi₀⟩⟩
  have hbdd : BddAbove S := ⟨b, fun t ht => ht.2.1⟩
  let c := sSup S
  have hac : a ≤ c := le_sSup hbdd haS
  have hcb : c ≤ b := sSup_le ⟨a, haS⟩ fun t ht => ht.2.1
  obtain ⟨j, hj⟩ := hcover c ⟨hac, hcb⟩
  obtain ⟨ε, hε, hsub⟩ := hU j c hj
  obtain ⟨t, ⟨hat, htb, F, hF⟩, htc⟩ := exists_gt_of_lt_sSup ⟨a, haS⟩ hbdd (sub_lt_self (a := c) hε)
  -- `[a, min (c + ε/2) b]` is covered by `F ∪ {j}`
  let d := min (c + ε / 2) b
  have hcov : Icc a d ⊆ Finset.biUnion (insert j F) U := by
    rintro x ⟨hx₁, hx₂⟩
    by_cases hxt : x ≤ t
    · obtain ⟨i, hi, hxi⟩ := hF x ⟨hx₁, hxt⟩
      exact ⟨i, Or.inr hi, hxi⟩
    · refine ⟨j, Or.inl rfl, hsub x ?_⟩
      have := min_le_left (c + ε / 2) b
      have := le_sSup hbdd (show t ∈ S from ⟨hat, htb, F, hF⟩)
      show |x - c| < ε
      apply abs_lt_of <;> olinarith
  have hdS : d ∈ S := ⟨le_trans hac (le_min (by olinarith) hcb), min_le_right _ _, _, hcov⟩
  have hdc : d ≤ c := le_sSup hbdd hdS
  -- hence `d = b`
  have hdb : d = b := by
    rcases min_eq_left_or_right (c + ε / 2) b with h | h
    · exfalso; have : d = c + ε / 2 := h; olinarith
    · exact h
  exact ⟨insert j F, fun x hx => hcov x (by rw [hdb]; exact hx)⟩

/-- A closed subset of a compact set is compact. -/
theorem IsCompact.of_isClosed_subset {C K : Set ℝ} (hC : IsCompact C) (hK : IsClosed K)
    (hKC : K ⊆ C) : IsCompact K := by
  intro ι U hU hcover
  let V : Option ι → Set ℝ := fun o => match o with
    | none => Kᶜ
    | some i => U i
  have hV : ∀ o, IsOpen (V o) := fun o => match o with
    | none => isClosed_iff_isOpen_compl.mp hK
    | some i => hU i
  have hcoverV : C ⊆ iUnion V := by
    intro x _
    by_cases hx : x ∈ K
    · obtain ⟨i, hi⟩ := hcover x hx; exact ⟨some i, hi⟩
    · exact ⟨none, hx⟩
  obtain ⟨G, hG⟩ := hC _ V hV hcoverV
  obtain ⟨l, hl⟩ := G.2
  refine ⟨Finset.ofList (l.filterMap id), fun x hx => ?_⟩
  obtain ⟨o, ho, hxo⟩ := hG x (hKC x hx)
  cases o with
  | none => exact absurd hx hxo
  | some i => exact ⟨i, List.mem_filterMap.mpr ⟨some i, (hl _).mp ho, rfl⟩, hxo⟩

/-- Compact sets are bounded. -/
theorem IsCompact.bounded {K : Set ℝ} (hK : IsCompact K) : Bounded K := by
  obtain ⟨F, hF⟩ := hK Nat (fun n => Ioo (-(n : ℝ)) n) (fun n => Ioo_isOpen _ _) (fun x _ => by
    obtain ⟨n, hn⟩ := Real.archimedean |x|
    exact ⟨n, (abs_lt.mp hn).1, (abs_lt.mp hn).2⟩)
  obtain ⟨N, hN⟩ := Finset.exists_nat_bound F (fun n => n)
  refine ⟨N, fun x hx => ?_⟩
  obtain ⟨n, hn, h₁, h₂⟩ := hF x hx
  have : (n : ℝ) ≤ N := natCast_le_natCast (hN n hn)
  apply abs_le_of <;> olinarith

/-- Compact sets are closed. -/
theorem IsCompact.isClosed {K : Set ℝ} (hK : IsCompact K) : IsClosed K := by
  intro x hx
  refine Classical.byContradiction fun hxK => ?_
  have hpos : ∀ n : Nat, (0 : ℝ) < (n : ℝ) + 1 := fun n =>
    add_pos_of_nonneg_of_pos (natCast_nonneg n) zero_lt_one
  -- the sets `{y : |y - x| > 1/(n+1)}` cover `K`
  let U : Nat → Set ℝ := fun n => fun y => 1 / ((n : ℝ) + 1) < |y - x|
  have hU : ∀ n, IsOpen (U n) := by
    intro n y hy
    have hy' : 1 / ((n : ℝ) + 1) < |y - x| := hy
    refine ⟨|y - x| - 1 / ((n : ℝ) + 1), sub_pos.mpr hy', fun z hz => ?_⟩
    have hz' : |z - y| < |y - x| - 1 / ((n : ℝ) + 1) := hz
    show 1 / ((n : ℝ) + 1) < |z - x|
    have := abs_sub_le y z x
    rw [abs_sub_comm y z] at this
    olinarith
  obtain ⟨F, hF⟩ := hK Nat U hU (fun y hy => by
    have hne : y - x ≠ 0 := fun e => hxK (eq_of_sub_eq_zero e ▸ hy)
    obtain ⟨n, hn⟩ := Real.exists_nat_one_div_lt (abs_pos hne)
    exact ⟨n, hn⟩)
  obtain ⟨N, hN⟩ := Finset.exists_nat_bound F (fun n => n)
  obtain ⟨y, hyK, _, hyx⟩ := hx (1 / ((N : ℝ) + 1)) (div_pos zero_lt_one (hpos N))
  obtain ⟨n, hn, hyn⟩ := hF y hyK
  have hyn' : 1 / ((n : ℝ) + 1) < |y - x| := hyn
  have hle : 1 / ((N : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
    rw [one_div, one_div]
    apply inv_le_inv_of_le (hpos n)
    have : (n : ℝ) ≤ N := natCast_le_natCast (hN n hn)
    olinarith
  olinarith

/-- **Heine–Borel theorem.** A set of reals is compact iff it is closed and bounded. -/
theorem heine_borel {K : Set ℝ} : IsCompact K ↔ IsClosed K ∧ Bounded K := by
  constructor
  · intro hK; exact ⟨hK.isClosed, hK.bounded⟩
  · rintro ⟨hcl, M, hM⟩
    exact (Icc_isCompact (-M) M).of_isClosed_subset hcl fun x hx => abs_le.mp (hM x hx)

/-- Closed and bounded sets are sequentially compact (via Bolzano–Weierstrass). -/
theorem seqCompact_of_closed_bounded {K : Set ℝ} (hcl : IsClosed K) (hb : Bounded K) :
    SeqCompact K := by
  intro a ha
  obtain ⟨M, hM⟩ := hb
  obtain ⟨φ, hφ, L, hL⟩ := bolzano_weierstrass ⟨M, fun n => hM (a n) (ha n)⟩
  exact ⟨φ, hφ, L, hcl.mem_of_tendsto (fun n => ha (φ n)) hL, hL⟩

/-- Sequentially compact sets are closed and bounded. -/
theorem closed_bounded_of_seqCompact {K : Set ℝ} (hK : SeqCompact K) : IsClosed K ∧ Bounded K := by
  constructor
  · intro x hx
    obtain ⟨a, ha, hconv⟩ := limitPoint_iff_seq.mp hx
    obtain ⟨φ, hφ, L, hLK, hL⟩ := hK a (fun n => (ha n).1)
    rw [(hconv.subseq hφ).unique hL]; exact hLK
  · refine Classical.byContradiction fun hunb => ?_
    have hbig : ∀ n : Nat, ∃ x, x ∈ K ∧ (n : ℝ) < |x| := fun n =>
      Classical.byContradiction fun hno => hunb ⟨n, fun x hx => not_lt.mp fun h => hno ⟨x, hx, h⟩⟩
    let a : Nat → ℝ := fun n => Classical.choose (hbig n)
    have ha : ∀ n, a n ∈ K ∧ (n : ℝ) < |a n| := fun n => Classical.choose_spec (hbig n)
    obtain ⟨φ, hφ, L, _, hL⟩ := hK a (fun n => (ha n).1)
    obtain ⟨B, hB⟩ := hL.bounded
    obtain ⟨n, hn⟩ := Real.archimedean B
    have h1 := hB n
    have h2 := (ha (φ n)).2
    have h3 : (n : ℝ) ≤ φ n := natCast_le_natCast (hφ.le_apply n)
    olinarith

/-- Compactness and sequential compactness coincide. -/
theorem isCompact_iff_seqCompact {K : Set ℝ} : IsCompact K ↔ SeqCompact K := by
  rw [heine_borel]
  exact ⟨fun ⟨h₁, h₂⟩ => seqCompact_of_closed_bounded h₁ h₂, closed_bounded_of_seqCompact⟩

theorem Icc_seqCompact (a b : ℝ) : SeqCompact (Icc a b) :=
  isCompact_iff_seqCompact.mp (Icc_isCompact a b)

end RealAnalysis
