import LeanProjects.Real_Analysis.Numbers.Archimedean
import LeanProjects.Real_Analysis.Basic.Sets

/-
# Completeness of ℝ: the least-upper-bound property

**Theorem.** Every nonempty set of reals that is bounded above has a least upper bound.

*Proof.*  Pick a rational upper bound `u₀` and a rational `l₀` that is not an upper
bound.  Bisect: replace `[l, u]` by its left half if the midpoint is an upper bound, by
its right half otherwise.  The upper endpoints form a Cauchy sequence of *rationals*,
hence (by construction of ℝ) a real number `L`, and the approximation lemma
`Real.approx` shows that `L` is the least upper bound.

We then define `sSup` / `sInf` and prove their characteristic properties.
-/

namespace RealAnalysis
open Real

/-- `b` is an upper bound of `S`. -/
def UpperBound (S : Set ℝ) (b : ℝ) : Prop := ∀ s, s ∈ S → s ≤ b
/-- `b` is a lower bound of `S`. -/
def LowerBound (S : Set ℝ) (b : ℝ) : Prop := ∀ s, s ∈ S → b ≤ s
def BddAbove (S : Set ℝ) : Prop := ∃ b, UpperBound S b
def BddBelow (S : Set ℝ) : Prop := ∃ b, LowerBound S b
/-- `L` is the least upper bound (supremum) of `S`. -/
def IsLUB (S : Set ℝ) (L : ℝ) : Prop := UpperBound S L ∧ ∀ b, UpperBound S b → L ≤ b
/-- `L` is the greatest lower bound (infimum) of `S`. -/
def IsGLB (S : Set ℝ) (L : ℝ) : Prop := LowerBound S L ∧ ∀ b, LowerBound S b → b ≤ L

theorem IsLUB.unique {S : Set ℝ} {L L' : ℝ} (h : IsLUB S L) (h' : IsLUB S L') : L = L' :=
  le_antisymm (h.2 L' h'.1) (h'.2 L h.1)

namespace Bisection

variable (S : Set ℝ)

open Classical in
/-- The bisection sequence of rational intervals. -/
noncomputable def step (p : ℚ × ℚ) : ℚ × ℚ :=
  if UpperBound S (ofRat ((p.1 + p.2) / 2)) then (p.1, (p.1 + p.2) / 2) else ((p.1 + p.2) / 2, p.2)

noncomputable def seq (l₀ u₀ : ℚ) : Nat → ℚ × ℚ
  | 0 => (l₀, u₀)
  | n + 1 => step S (seq l₀ u₀ n)

variable {S} {l₀ u₀ : ℚ}

theorem spec (hu : UpperBound S (ofRat u₀)) (hl : ¬ UpperBound S (ofRat l₀)) (n : Nat) :
    UpperBound S (ofRat (seq S l₀ u₀ n).2) ∧ ¬ UpperBound S (ofRat (seq S l₀ u₀ n).1) ∧
      (seq S l₀ u₀ n).2 - (seq S l₀ u₀ n).1 = (u₀ - l₀) / 2 ^ n := by
  induction n with
  | zero => exact ⟨hu, hl, by rw [pow_zero, div_one]; rfl⟩
  | succ n ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih
    simp only [seq, step]
    split
    · next hm =>
      refine ⟨hm, h₂, ?_⟩
      simp only
      rw [pow_succ, ← div_div, ← h₃]; oring
    · next hm =>
      refine ⟨h₁, hm, ?_⟩
      simp only
      rw [pow_succ, ← div_div, ← h₃]; oring

theorem mono (n : Nat) :
    (seq S l₀ u₀ n).1 ≤ (seq S l₀ u₀ (n + 1)).1 ∧ (seq S l₀ u₀ (n + 1)).2 ≤ (seq S l₀ u₀ n).2 ∨
      (seq S l₀ u₀ n).2 < (seq S l₀ u₀ n).1 := by
  rcases le_or_lt (seq S l₀ u₀ n).1 (seq S l₀ u₀ n).2 with h | h
  · left
    simp only [seq, step]
    split
    · dsimp only; exact ⟨le_refl _, by olinarith⟩
    · dsimp only; exact ⟨by olinarith, le_refl _⟩
  · exact Or.inr h

end Bisection

/-- **Least-upper-bound property of ℝ (completeness).** -/
theorem exists_lub (S : Set ℝ) (hne : Set.Nonempty S) (hbdd : BddAbove S) : ∃ L, IsLUB S L := by
  obtain ⟨s₀, hs₀⟩ := hne
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨u₀, hu₀⟩ := exists_rat_gt B
  obtain ⟨l₀, hl₀⟩ := exists_rat_lt s₀
  have hu : UpperBound S (ofRat u₀) := fun s hs => le_of_lt (lt_of_le_of_lt (hB s hs) hu₀)
  have hl : ¬ UpperBound S (ofRat l₀) := fun h => lt_irrefl _ (lt_of_lt_of_le hl₀ (h s₀ hs₀))
  have hD : 0 < u₀ - l₀ := by
    have : ofRat l₀ < ofRat u₀ := lt_of_lt_of_le hl₀ (le_of_lt (lt_of_le_of_lt (hB s₀ hs₀) hu₀))
    exact sub_pos.mpr (ofRat_lt.mp this)
  let l : Nat → ℚ := fun n => (Bisection.seq S l₀ u₀ n).1
  let u : Nat → ℚ := fun n => (Bisection.seq S l₀ u₀ n).2
  have hspec := Bisection.spec hu hl
  -- width is positive, so the intervals are nondegenerate and nested
  have hwidth : ∀ n, u n - l n = (u₀ - l₀) / 2 ^ n := fun n => (hspec n).2.2
  have hle : ∀ n, l n ≤ u n := fun n => by
    have := hwidth n
    have : 0 < (u₀ - l₀) / 2 ^ n := div_pos hD (pow_pos two_pos n)
    olinarith
  have hstep : ∀ n, l n ≤ l (n + 1) ∧ u (n + 1) ≤ u n := fun n =>
    (Bisection.mono n).resolve_right (not_lt.mpr (hle n))
  have hnest : ∀ n k, l n ≤ l (n + k) ∧ u (n + k) ≤ u n := by
    intro n k
    induction k with
    | zero => exact ⟨le_refl _, le_refl _⟩
    | succ k ih =>
      exact ⟨le_trans ih.1 (hstep (n + k)).1, le_trans (hstep (n + k)).2 ih.2⟩
  -- `|u m - u n| ≤ width n` for `m ≥ n`
  have hclose : ∀ n m, n ≤ m → |u m - u n| ≤ (u₀ - l₀) / 2 ^ n := by
    intro n m hnm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    have h1 := hnest n k
    have h2 := hle (n + k)
    have h3 := hwidth n
    apply abs_le_of <;> olinarith
  have hcauchy : IsCauchy u := by
    intro ε hε
    obtain ⟨N, hN⟩ := RealAnalysis.exists_div_two_pow_lt Rat.exists_nat_gt (u₀ - l₀) hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rcases Nat.le_total n m with h | h
    · have := hclose n m h
      have := div_two_pow_le_div_two_pow (le_of_lt hD) hn
      olinarith
    · have := hclose m n h
      rw [abs_sub_comm] at this
      have := div_two_pow_le_div_two_pow (le_of_lt hD) hm
      olinarith
  let f : CauSeq := ⟨u, hcauchy⟩
  refine ⟨ofCauSeq f, ?_, ?_⟩
  · -- `L` is an upper bound
    intro s hs
    by_contra hlt
    have hgap : 0 < s - ofCauSeq f := sub_pos.mpr (not_le.mp hlt)
    obtain ⟨q, hq, hqs⟩ := exists_pos_rat_lt hgap
    obtain ⟨n, hn⟩ := (approx f hq).exists
    have hub := (hspec n).1 s hs
    have a := (abs_le.mp hn).1
    change -ofRat q ≤ ofCauSeq f - ofRat (u n) at a
    change s ≤ ofRat (u n) at hub
    olinarith
  · -- `L` is the least upper bound
    intro b hb
    by_contra hlt
    have hgap : 0 < ofCauSeq f - b := sub_pos.mpr (not_le.mp hlt)
    obtain ⟨q, hq, hqb⟩ := exists_pos_rat_lt hgap
    obtain ⟨N₁, hN₁⟩ := approx f (half_pos hq)
    obtain ⟨N₂, hN₂⟩ := RealAnalysis.exists_div_two_pow_lt Rat.exists_nat_gt (u₀ - l₀) (half_pos hq)
    let n := max N₁ N₂
    have a := (abs_le.mp (hN₁ n (by omega))).2
    change ofCauSeq f - ofRat (u n) ≤ ofRat (q / 2) at a
    have w : u n - l n < q / 2 := by
      rw [hwidth n]
      exact lt_of_le_of_lt (div_two_pow_le_div_two_pow (le_of_lt hD) (by omega)) hN₂
    have w' := ofRat_lt.mpr w
    rw [ofRat_sub] at w'
    have hq2 : ofRat (q / 2) + ofRat (q / 2) = ofRat q := by rw [← ofRat_add, add_halves]
    -- `l n` is not an upper bound, but `l n > b`
    apply (hspec n).2.1
    intro s hs
    have := hb s hs
    change s ≤ ofRat (l n)
    olinarith

/-- The greatest-lower-bound property. -/
theorem exists_glb (S : Set ℝ) (hne : Set.Nonempty S) (hbdd : BddBelow S) : ∃ L, IsGLB S L := by
  obtain ⟨s₀, hs₀⟩ := hne
  obtain ⟨b, hb⟩ := hbdd
  let T : Set ℝ := fun x => -x ∈ S
  obtain ⟨L, hL₁, hL₂⟩ := exists_lub T ⟨-s₀, by show - -s₀ ∈ S; rw [neg_neg]; exact hs₀⟩
    ⟨-b, fun t ht => by have := hb (-t) ht; olinarith⟩
  refine ⟨-L, fun s hs => ?_, fun c hc => ?_⟩
  · have := hL₁ (-s) (by show - -s ∈ S; rw [neg_neg]; exact hs); olinarith
  · have := hL₂ (-c) (fun t ht => by have := hc (-t) ht; olinarith); olinarith

/-! ### `sSup` and `sInf` -/

open Classical in
/-- The supremum of a set of reals (`0` if the set is empty or unbounded). -/
noncomputable def sSup (S : Set ℝ) : ℝ :=
  if h : Set.Nonempty S ∧ BddAbove S then Classical.choose (exists_lub S h.1 h.2) else 0

open Classical in
/-- The infimum of a set of reals (`0` if the set is empty or unbounded). -/
noncomputable def sInf (S : Set ℝ) : ℝ :=
  if h : Set.Nonempty S ∧ BddBelow S then Classical.choose (exists_glb S h.1 h.2) else 0

theorem sSup_isLUB {S : Set ℝ} (hne : Set.Nonempty S) (hbdd : BddAbove S) : IsLUB S (sSup S) := by
  unfold sSup; rw [dif_pos ⟨hne, hbdd⟩]; exact Classical.choose_spec (exists_lub S hne hbdd)

theorem sInf_isGLB {S : Set ℝ} (hne : Set.Nonempty S) (hbdd : BddBelow S) : IsGLB S (sInf S) := by
  unfold sInf; rw [dif_pos ⟨hne, hbdd⟩]; exact Classical.choose_spec (exists_glb S hne hbdd)

theorem le_sSup {S : Set ℝ} (hbdd : BddAbove S) {s : ℝ} (hs : s ∈ S) : s ≤ sSup S :=
  (sSup_isLUB ⟨s, hs⟩ hbdd).1 s hs

theorem sSup_le {S : Set ℝ} (hne : Set.Nonempty S) {b : ℝ} (hb : UpperBound S b) : sSup S ≤ b :=
  (sSup_isLUB hne ⟨b, hb⟩).2 b hb

theorem sInf_le {S : Set ℝ} (hbdd : BddBelow S) {s : ℝ} (hs : s ∈ S) : sInf S ≤ s :=
  (sInf_isGLB ⟨s, hs⟩ hbdd).1 s hs

theorem le_sInf {S : Set ℝ} (hne : Set.Nonempty S) {b : ℝ} (hb : LowerBound S b) : b ≤ sInf S :=
  (sInf_isGLB hne ⟨b, hb⟩).2 b hb

/-- **Approximation property of the supremum.** -/
theorem exists_gt_of_lt_sSup {S : Set ℝ} (hne : Set.Nonempty S) (_hbdd : BddAbove S) {a : ℝ}
    (h : a < sSup S) : ∃ s, s ∈ S ∧ a < s := by
  refine Classical.byContradiction fun hno => ?_
  have : UpperBound S a := fun s hs => not_lt.mp fun has => hno ⟨s, hs, has⟩
  exact lt_irrefl _ (lt_of_lt_of_le h (sSup_le hne this))

theorem exists_lt_of_sInf_lt {S : Set ℝ} (hne : Set.Nonempty S) (_hbdd : BddBelow S) {a : ℝ}
    (h : sInf S < a) : ∃ s, s ∈ S ∧ s < a := by
  refine Classical.byContradiction fun hno => ?_
  have : LowerBound S a := fun s hs => not_lt.mp fun has => hno ⟨s, hs, has⟩
  exact lt_irrefl _ (lt_of_lt_of_le h (le_sInf hne this))

theorem sSup_eq_of_isLUB {S : Set ℝ} {L : ℝ} (h : IsLUB S L) (hne : Set.Nonempty S) : sSup S = L :=
  (sSup_isLUB hne ⟨L, h.1⟩).unique h

end RealAnalysis
