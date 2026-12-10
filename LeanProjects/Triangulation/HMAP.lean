import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.List

namespace MAPS

inductive Dart where
|   nil
|   next (d : Dart)
deriving Repr, DecidableEq

def Nat.toDart : Nat → Dart
|   0 => .nil
|   n + 1 => .next (Nat.toDart n)

notation "D[" n "]" => Nat.toDart n

#eval D[3]
example : Nat.toDart 3 = Dart.nil.next.next.next :=
    of_eq_true (eq_self Dart.nil.next.next.next)

def Dart.toNat : Dart → Nat
|   nil => 0
|   next d => 1 + d.toNat

abbrev Point := ℝ × ℝ

inductive dim where
|   edges -- zero
|   vertices -- one
deriving Repr, DecidableEq

inductive fmap where
|   V
|   Insert (m : fmap) (d : Dart) (p : Point)
|   Lint (m : fmap) (k : dim) (d₁ d₂ : Dart)

def mapwithtwodarts : fmap := .Lint (.Insert (.Insert .V D[1] (0,0)) D[2] (1,0)) .edges D[1] D[2]

def fmap.contains (m : fmap) (z : Dart) : Prop :=
    match m with
    |   V => False
    |   Insert m' x _ => z = x ∨ m'.contains z
    |   Lint m' _ _ _ => m'.contains z

instance fmap_dec : (m : fmap) → DecidablePred m.contains
    |   .V => fun _ => inferInstanceAs (Decidable False)
    |   .Insert m x _ => fun d =>
            have := fmap_dec m d
            inferInstanceAs (Decidable (d = x ∨ m.contains d))
    |   .Lint m _ _ _ => fmap_dec m

/-- The darts of a map, as a list. -/
def fmap.darts : fmap → List Dart
|   V => []
|   Insert m x _ => x :: m.darts
|   Lint m _ _ _ => m.darts

theorem fmap.contains_iff_mem (m : fmap) (z : Dart) : m.contains z ↔ z ∈ m.darts := by
    induction m with
    |   V => simp [fmap.contains, fmap.darts]
    |   Insert m x _ ih => simp [fmap.contains, fmap.darts, ih]
    |   Lint m _ _ _ ih => simpa [fmap.contains, fmap.darts] using ih

example : mapwithtwodarts.contains D[1] := by
    simp [mapwithtwodarts, fmap.contains]

/-- Partial `k`-successor: `.nil` when there is none. -/
def AlphaFunc (m : fmap) (k : dim) (z : Dart) : Dart :=
    match m with
    |   .V => .nil
    |   .Insert m' _ _ => AlphaFunc m' k z
    |   .Lint m' k' d₁ d₂ => if d₁ = z ∧ k' = k then d₂ else AlphaFunc m' k z

/-- Partial `k`-predecessor: `.nil` when there is none. -/
def AlphaInvFunc (m : fmap) (k : dim) (z : Dart) : Dart :=
    match m with
    |   .V => .nil
    |   .Insert m' _ _ => AlphaInvFunc m' k z
    |   .Lint m' k' d₁ d₂ => if d₂ = z ∧ k' = k then d₁ else AlphaInvFunc m' k z

def has_succ (m : fmap) (k : dim) (z : Dart) : Prop := AlphaFunc m k z ≠ .nil
def has_pred (m : fmap) (k : dim) (z : Dart) : Prop := AlphaInvFunc m k z ≠ .nil

/-- First dart of the `k`-chain through `z` (follow predecessors back). -/
def bottom (m : fmap) (k : dim) (z : Dart) : Dart :=
    match m with
    |   .V => .nil
    |   .Insert m' x _ => if x = z then z else bottom m' k z
    |   .Lint m' k' d₁ d₂ =>
            if k' = k ∧ bottom m' k z = d₂ then bottom m' k d₁ else bottom m' k z

/-- Linking `x ↦ y` is allowed when `x` is the end of an open chain, `y` the start of one,
    and they are not on the same chain (no cycle is closed). -/
structure fmap.prec_Link (m : fmap) (k : dim) (x y : Dart) : Prop where
    contains₁ : m.contains x
    contains₂ : m.contains y
    NoSucc : ¬ has_succ m k x
    NoPred : ¬ has_pred m k y
    NoCycle : bottom m k x ≠ y

structure fmap.prec_Insert (m : fmap) (d : Dart) : Prop where
    notin : ¬ m.contains d
    notnil : d ≠ .nil

def inv_hmap (m : fmap) : Prop :=
    match m with
    |   .V => True
    |   .Insert m₀ x _ => inv_hmap m₀ ∧ m₀.prec_Insert x
    |   .Lint m₀ k d₁ d₂ => inv_hmap m₀ ∧ m₀.prec_Link k d₁ d₂

example : inv_hmap mapwithtwodarts := by
    refine ⟨⟨⟨trivial, ?_⟩, ?_⟩, ?_⟩ <;> constructor <;>
        simp [fmap.contains, has_succ, has_pred, AlphaFunc, AlphaInvFunc, bottom, Nat.toDart]

/-! ### Basic lemmas -/

theorem not_nil (m : fmap) (hm : inv_hmap m) (z : Dart) (hz : m.contains z) : z ≠ .nil := by
    induction m with
    |   V => simp [fmap.contains] at hz
    |   Insert m x _ ih =>
        simp only [inv_hmap] at hm
        rcases hz with rfl | hz
        · exact hm.2.notnil
        · exact ih hm.1 hz
    |   Lint m _ _ _ ih => exact ih hm.1 hz

/-- A dart with a successor is in the map, and so is its successor. -/
theorem stays_in (m : fmap) (hm : inv_hmap m) (k : dim) (z : Dart)
    (hz : has_succ m k z) : m.contains z ∧ m.contains (AlphaFunc m k z) := by
    unfold has_succ at hz
    induction m with
    |   V => simp [AlphaFunc] at hz
    |   Insert m x _ ih =>
        simp only [AlphaFunc] at hz ⊢
        have := ih hm.1 hz
        exact ⟨Or.inr this.1, Or.inr this.2⟩
    |   Lint m k' d₁ d₂ ih =>
        simp only [AlphaFunc, fmap.contains] at hz ⊢
        split_ifs at hz ⊢ with h
        · exact ⟨h.1 ▸ hm.2.contains₁, hm.2.contains₂⟩
        · exact ih hm.1 hz

theorem stays_in_inv (m : fmap) (hm : inv_hmap m) (k : dim) (z : Dart)
    (hz : has_pred m k z) : m.contains z ∧ m.contains (AlphaInvFunc m k z) := by
    unfold has_pred at hz
    induction m with
    |   V => simp [AlphaInvFunc] at hz
    |   Insert m x _ ih =>
        simp only [AlphaInvFunc] at hz ⊢
        have := ih hm.1 hz
        exact ⟨Or.inr this.1, Or.inr this.2⟩
    |   Lint m k' d₁ d₂ ih =>
        simp only [AlphaInvFunc, fmap.contains] at hz ⊢
        split_ifs at hz ⊢ with h
        · exact ⟨h.1 ▸ hm.2.contains₂, hm.2.contains₁⟩
        · exact ih hm.1 hz

theorem no_succ_of_not_contains (m : fmap) (hm : inv_hmap m) (k : dim) (z : Dart)
    (hz : ¬ m.contains z) : AlphaFunc m k z = .nil := by
    by_contra h
    exact hz (stays_in m hm k z h).1

theorem no_pred_of_not_contains (m : fmap) (hm : inv_hmap m) (k : dim) (z : Dart)
    (hz : ¬ m.contains z) : AlphaInvFunc m k z = .nil := by
    by_contra h
    exact hz (stays_in_inv m hm k z h).1

/-- The predecessor of the successor is the dart itself. -/
theorem inv_alpha (m : fmap) (hm : inv_hmap m) (k : dim) (z : Dart)
    (hz : has_succ m k z) : AlphaInvFunc m k (AlphaFunc m k z) = z := by
    unfold has_succ at hz
    induction m with
    |   V => simp [AlphaFunc] at hz
    |   Insert m x _ ih => exact ih hm.1 hz
    |   Lint m k' d₁ d₂ ih =>
        obtain ⟨hm₀, hp⟩ := hm
        simp only [AlphaFunc] at hz ⊢
        by_cases h : d₁ = z ∧ k' = k
        · simp [AlphaInvFunc, h]
        · simp only [h, if_false] at hz ⊢
          have ih' := ih hm₀ hz
          simp only [AlphaInvFunc]
          rw [if_neg]
          · exact ih'
          · rintro ⟨h₂, rfl⟩
            apply hp.NoPred
            unfold has_pred
            rw [h₂, ih']
            exact not_nil m hm₀ z (stays_in m hm₀ k' z hz).1

/-- `AlphaFunc` is injective on darts that have a successor. -/
theorem alpha_inj (m : fmap) (hm : inv_hmap m) (k : dim) (x y : Dart)
    (hx : has_succ m k x) (hy : has_succ m k y)
    (h : AlphaFunc m k x = AlphaFunc m k y) : x = y := by
    rw [← inv_alpha m hm k x hx, ← inv_alpha m hm k y hy, h]

/-! ### `bottom` -/

theorem bottom_contains (m : fmap) (hm : inv_hmap m) (k : dim) (z : Dart)
    (hz : m.contains z) : m.contains (bottom m k z) := by
    induction m generalizing z with
    |   V => simp [fmap.contains] at hz
    |   Insert m x _ ih =>
        simp only [bottom]
        split_ifs with h
        · exact Or.inl h.symm
        · exact Or.inr (ih hm.1 z (hz.resolve_left (Ne.symm h)))
    |   Lint m k' d₁ d₂ ih =>
        simp only [bottom]
        split_ifs
        · exact ih hm.1 d₁ hm.2.contains₁
        · exact ih hm.1 z hz

/-- The bottom of a chain has no predecessor. -/
theorem bottom_no_pred (m : fmap) (hm : inv_hmap m) (k : dim) (z : Dart)
    (hz : m.contains z) : AlphaInvFunc m k (bottom m k z) = .nil := by
    induction m generalizing z with
    |   V => simp [fmap.contains] at hz
    |   Insert m x _ ih =>
        simp only [bottom, AlphaInvFunc]
        split_ifs with h
        · subst h
          exact no_pred_of_not_contains m hm.1 k x hm.2.notin
        · exact ih hm.1 z (hz.resolve_left (Ne.symm h))
    |   Lint m k' d₁ d₂ ih =>
        obtain ⟨hm₀, hp⟩ := hm
        by_cases hb : k' = k ∧ bottom m k z = d₂
        · have e : bottom (.Lint m k' d₁ d₂) k z = bottom m k d₁ := if_pos hb
          rw [e]
          simp only [AlphaInvFunc]
          rw [if_neg (fun h => hp.NoCycle (hb.1 ▸ h.1.symm))]
          exact ih hm₀ d₁ hp.contains₁
        · have e : bottom (.Lint m k' d₁ d₂) k z = bottom m k z := if_neg hb
          rw [e]
          simp only [AlphaInvFunc]
          rw [if_neg]
          · exact ih hm₀ z hz
          · rintro ⟨h₂, rfl⟩
            exact hb ⟨rfl, h₂.symm⟩

/-- A dart without predecessor is its own bottom. -/
theorem bottom_of_no_pred (m : fmap) (hm : inv_hmap m) (k : dim) (z : Dart)
    (hz : m.contains z) (hp : AlphaInvFunc m k z = .nil) : bottom m k z = z := by
    induction m with
    |   V => simp [fmap.contains] at hz
    |   Insert m x _ ih =>
        simp only [bottom]
        split_ifs with h
        · rfl
        · exact ih hm.1 (hz.resolve_left (Ne.symm h)) hp
    |   Lint m k' d₁ d₂ ih =>
        obtain ⟨hm₀, hpl⟩ := hm
        simp only [AlphaInvFunc] at hp
        simp only [bottom]
        by_cases h₂ : d₂ = z ∧ k' = k
        · rw [if_pos h₂] at hp
          exact absurd hp (not_nil m hm₀ d₁ hpl.contains₁)
        · rw [if_neg h₂] at hp
          have hb := ih hm₀ hz hp
          rw [if_neg, hb]
          rintro ⟨rfl, h⟩
          exact h₂ ⟨(hb ▸ h).symm, rfl⟩

/-- Two chain ends with the same bottom are equal. -/
theorem bottom_inj (m : fmap) (hm : inv_hmap m) (k : dim) (x y : Dart)
    (hx : m.contains x) (hy : m.contains y)
    (sx : AlphaFunc m k x = .nil) (sy : AlphaFunc m k y = .nil)
    (h : bottom m k x = bottom m k y) : x = y := by
    induction m generalizing x y with
    |   V => simp [fmap.contains] at hx
    |   Insert m a _ ih =>
        obtain ⟨hm₀, hpi⟩ := hm
        simp only [AlphaFunc] at sx sy
        simp only [bottom] at h
        by_cases ha : a = x <;> by_cases hb : a = y
        · exact ha.symm.trans hb
        · rw [if_pos ha, if_neg hb] at h
          refine absurd ?_ hpi.notin
          rw [ha, h]
          exact bottom_contains m hm₀ k y (hy.resolve_left (Ne.symm hb))
        · rw [if_neg ha, if_pos hb] at h
          refine absurd ?_ hpi.notin
          rw [hb, ← h]
          exact bottom_contains m hm₀ k x (hx.resolve_left (Ne.symm ha))
        · rw [if_neg ha, if_neg hb] at h
          exact ih hm₀ x y (hx.resolve_left (Ne.symm ha)) (hy.resolve_left (Ne.symm hb)) sx sy h
    |   Lint m k' d₁ d₂ ih =>
        obtain ⟨hm₀, hp⟩ := hm
        simp only [AlphaFunc] at sx sy
        simp only [bottom] at h
        by_cases hk : k' = k
        · subst hk
          have nx : d₁ ≠ x := fun e => by
            simp only [e, and_self, if_true] at sx
            exact not_nil m hm₀ d₂ hp.contains₂ sx
          have ny : d₁ ≠ y := fun e => by
            simp only [e, and_self, if_true] at sy
            exact not_nil m hm₀ d₂ hp.contains₂ sy
          simp only [nx, ny, false_and, if_false] at sx sy
          have s₁ : AlphaFunc m k' d₁ = .nil := by
            by_contra hc; exact hp.NoSucc hc
          by_cases bx : bottom m k' x = d₂ <;> by_cases byy : bottom m k' y = d₂ <;>
            simp only [bx, byy, and_self, and_false, if_true, if_false] at h
          · exact ih hm₀ x y hx hy sx sy (bx.trans byy.symm)
          · exact absurd (ih hm₀ d₁ y hp.contains₁ hy s₁ sy h) ny
          · exact absurd (ih hm₀ d₁ x hp.contains₁ hx s₁ sx h.symm) nx
          · exact ih hm₀ x y hx hy sx sy h
        · simp only [hk, and_false, false_and, if_false] at sx sy h
          exact ih hm₀ x y hx hy sx sy h

/-- No dart is its own successor (links never close a cycle). -/
theorem succ_not (m : fmap) (hm : inv_hmap m) (k : dim) (d : Dart) (hd : m.contains d) :
    AlphaFunc m k d ≠ d := by
    induction m with
    |   V => simp [fmap.contains] at hd
    |   Insert m x _ ih =>
        simp only [AlphaFunc]
        rcases hd with rfl | hd
        · rw [no_succ_of_not_contains m hm.1 k d hm.2.notin]
          exact (hm.2.notnil).symm
        · exact ih hm.1 hd
    |   Lint m k' d₁ d₂ ih =>
        obtain ⟨hm₀, hp⟩ := hm
        simp only [AlphaFunc]
        split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h
          intro e
          apply hp.NoCycle
          rw [e]
          refine bottom_of_no_pred m hm₀ k' d₁ hp.contains₁ ?_
          by_contra hc; exact hp.NoPred (e ▸ hc)
        · exact ih hm₀ hd

/-! ### The closure `cA` is a permutation of the darts of the map -/

/-- Closed `k`-successor: follow `AlphaFunc`, or wrap to the bottom at the end of a chain. -/
def cA (m : fmap) (k : dim) (z : Dart) : Dart :=
    if AlphaFunc m k z = .nil then bottom m k z else AlphaFunc m k z

/-- At the end of a chain, `cA` wraps to the bottom. -/
theorem cA_of_no_succ (m : fmap) (k : dim) (z : Dart) (hz : ¬ has_succ m k z) :
    cA m k z = bottom m k z := by
    unfold has_succ at hz
    rw [not_not] at hz
    simp [cA, hz]

/-- The paper's `prec_L`, stated with `cA` (Dufourd & Bertot, §3.2). -/
def fmap.prec_L_paper (m : fmap) (k : dim) (x y : Dart) : Prop :=
    m.contains x ∧ m.contains y ∧ ¬ has_succ m k x ∧ ¬ has_pred m k y ∧ cA m k x ≠ y

/-- Our `prec_Link` (with `bottom m k x ≠ y`) is the paper's `prec_L` (with `cA m k x ≠ y`). -/
theorem prec_Link_iff_paper (m : fmap) (k : dim) (x y : Dart) :
    m.prec_Link k x y ↔ m.prec_L_paper k x y := by
    constructor
    · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
      exact ⟨h₁, h₂, h₃, h₄, by rwa [cA_of_no_succ m k x h₃]⟩
    · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
      exact ⟨h₁, h₂, h₃, h₄, by rwa [cA_of_no_succ m k x h₃] at h₅⟩

theorem cA_contains (m : fmap) (hm : inv_hmap m) (k : dim) (z : Dart)
    (hz : m.contains z) : m.contains (cA m k z) := by
    unfold cA
    split_ifs with h
    · exact bottom_contains m hm k z hz
    · exact (stays_in m hm k z h).2

theorem cA_inj (m : fmap) (hm : inv_hmap m) (k : dim) (x y : Dart)
    (hx : m.contains x) (hy : m.contains y) (h : cA m k x = cA m k y) : x = y := by
    unfold cA at h
    -- the image of a dart with a successor has a predecessor; a bottom has none
    have mixed : ∀ a b, m.contains b → AlphaFunc m k a ≠ .nil →
            AlphaFunc m k a ≠ bottom m k b := fun a b hb ha e => by
        have := inv_alpha m hm k a ha
        rw [e, bottom_no_pred m hm k b hb] at this
        exact not_nil m hm a (stays_in m hm k a ha).1 this.symm
    split_ifs at h with h₁ h₂ h₂
    · exact bottom_inj m hm k x y hx hy h₁ h₂ h
    · exact absurd h.symm (mixed y x hx h₂)
    · exact absurd h (mixed x y hy h₁)
    · exact alpha_inj m hm k x y h₁ h₂ h

instance (m : fmap) : Finite {d : Dart // m.contains d} :=
    ((List.finite_toSet m.darts).subset fun d hd => (m.contains_iff_mem d).1 hd).to_subtype

/-- `cA` as a map on the darts of `m`. -/
def PermaFoo (m : fmap) (hm : inv_hmap m) (k : dim)
    (d : {d : Dart // m.contains d}) : {d : Dart // m.contains d} :=
    ⟨cA m k d.val, cA_contains m hm k d.val d.property⟩

theorem perma (m : fmap) (hm : inv_hmap m) (k : dim) : Function.Bijective (PermaFoo m hm k) := by
    rw [← Finite.injective_iff_bijective]
    intro x y h
    exact Subtype.ext (cA_inj m hm k x.1 y.1 x.2 y.2 (congrArg Subtype.val h))

end MAPS
