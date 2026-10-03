import Mathlib.Data.Real.Basic
--import Mathlib.Logic.Function.Defs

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

noncomputable instance fmap_dec (m : fmap) :
    ∀ d : Dart, Decidable (m.contains d) := by
    intro d
    induction m with
    |   V =>
        simp only [fmap.contains]
        infer_instance
    |   Insert m d p =>
        simp only [fmap.contains]
        infer_instance
    |   Lint m k d₁ d₂ =>
        simp only [fmap.contains]
        infer_instance

#print mapwithtwodarts
example : mapwithtwodarts.contains D[1] := by
    simp [mapwithtwodarts, fmap.contains]

def AlphaFunc (m : fmap) (k : dim) (z : Dart) : Dart :=
    match m with
    |   .V => .nil
    |   .Insert m' _ _ => AlphaFunc m' k z
    |   .Lint m' k' d₁ d₂ => if d₁ = z ∧ k' = k then d₂ else AlphaFunc m' k z

def AlphaInvFunc (m : fmap) (k : dim) (z : Dart) : Dart :=
    match m with
    |   .V => .nil
    |   .Insert m' _ _ => AlphaFunc m' k z
    |   .Lint m' k' d₁ d₂ => if d₂ = z ∧ k' = k then d₁ else AlphaInvFunc m' k z

def has_succ (m : fmap) (k : dim) (z : Dart) : Prop := AlphaFunc m k z ≠ .nil
def has_pred (m : fmap) (k : dim) (z : Dart) : Prop := AlphaInvFunc m k z ≠ .nil

structure fmap.prec_Link (m : fmap) (k : dim) (x y : Dart) : Prop where
    contains₁ : m.contains x
    contains₂ : m.contains y
    Succ : has_succ m k x
    Pred : has_pred m k y
    SuccNot : AlphaFunc m k x ≠ y

structure fmap.prec_Insert (m : fmap) (d : Dart) : Prop where
    notin : ¬ m.contains d
    notnil : d ≠ .nil

def inv_hmap (m : fmap) : Prop :=
    match m with
    |   .V => True
    |   .Insert m₀ x _ => inv_hmap m₀ ∧ m₀.prec_Insert x
    |   .Lint m₀ k d₁ d₂ => inv_hmap m₀ ∧ m₀.prec_Link k d₁ d₂

theorem succ_not (m : fmap) (hm : inv_hmap m) (k : dim) (d : Dart) (hd : m.contains d) : AlphaFunc m k d ≠ d := by
    induction m generalizing k with
    |   V => simp [fmap.contains] at hd
    |   Lint m k₀ d₁ d₂ ih =>
        simp [AlphaFunc]
        simp [fmap.contains] at hd
        simp [inv_hmap] at hm

        sorry

def Injective (f : α → β) : Prop :=
  ∀ ⦃a₁ a₂⦄, f a₁ = f a₂ → a₁ = a₂

def Surjective (f : α → β) : Prop :=
  ∀ b, Exists fun a => f a = b

def Bijective (f : α → β) :=
  Injective f ∧ Surjective f

theorem stays_in (m : fmap) (hm₂ : inv_hmap m) (k : dim)
    (d : Dart) ( hm : m.contains d) : m.contains (AlphaFunc m k d) := by
    induction m with
    |   V =>
        simp [fmap.contains] at hm
    |   Insert m z p ih =>
        simp [fmap.contains] at hm
        simp [inv_hmap] at hm₂
        simp [fmap.contains, AlphaFunc]
        cases hm
        rename_i h
        rw [h] at ih
        rw [h]

        sorry

def PermaFoo (m : fmap) (hm₂ : inv_hmap m) (k : dim)
    (d : {d : Dart // m.contains d}) : {d : Dart // m.contains d} :=
    ⟨AlphaFunc m k d.val, by
        --simp [fmap.contains, AlphaFunc]
        induction m with
        |   V =>
            rcases d with ⟨d, hd⟩
            simp [fmap.contains] at hd
        |   Insert m z p ih =>
            simp [inv_hmap] at hm₂
            rcases d with ⟨d, h⟩
            simp [AlphaFunc, fmap.contains]
            simp [fmap.contains] at h
            have t₂ := hm₂.right.notin
            cases h
            rename_i h

            --unfold fmap.contains at t₁


            /- specialize ih hm₂.left ⟨d.val, ?_⟩
            · -- m contains d
                 -/
            /-     have t₁ := d.property
                have t₂ := hm₂.right.notin
                unfold fmap.contains at t₁
                apply Classical.byContradiction
                --rw [Classical.or_iff_not_imp_right] at t₁
                intro h
                apply Or.elim t₁
                intro hd -/


            simp [fmap.contains] at ih
            simp [fmap.contains]
            sorry
        |   Lint m k d₁ d₂ ih =>

            sorry
    ⟩
#check Classical.or_iff_not_imp_left
#check Classical.byContradiction
#check Or.elim
theorem perma (m : fmap) (hm₂ : inv_hmap m) (k : dim) : Bijective (AlphaFunc m k) := by
    simp [Bijective, Injective, Surjective]
    constructor
    intro d₁ d₂ hA
    induction m generalizing d₁ d₂ with
    |   V =>
        simp [AlphaFunc] at hA

        sorry
    |   Insert m d p m_ih =>
        simp [AlphaFunc] at hA
        simp [inv_hmap] at hm₂

        sorry

end MAPS
