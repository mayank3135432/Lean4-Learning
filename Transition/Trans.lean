import Mathlib.Order.WellFounded

def isReflexive (r : α → α → Prop) : Prop := ∀ a : α, r a a
def isSymm (r : α → α → Prop) : Prop := ∀ a b : α, r a b → r b a
def isTransitive (r : α → α → Prop) : Prop := ∀ a b c : α, r a b → r b c → r a c

-- function : CamelCase
-- types, typeclasses : Capitalised
-- theorems : snake_case
-- abbrev : ALL CAPS

@[grind]
inductive TransGen {α : Sort u} (r : α → α → Prop) : α → α → Prop
  | single {x y : α} : r x y → TransGen r x y
  | tail {x y z : α} : TransGen r x y → r y z → TransGen r x z

theorem TransGen.transitive {α : Sort u} {r : α → α → Prop} :
  isTransitive (TransGen r) := by
  unfold isTransitive
  intro a b c hab hbc
  induction hbc with
  | single h => exact TransGen.tail hab h
  | tail _ h ih => exact TransGen.tail ih h


theorem transGen_cases {α : Type u} {R : α → α → Prop} {a c : α} (h : TransGen R a c) :
    R a c ∨ ∃ b, R a b ∧ TransGen R b c := by
  induction h with
  | single h_ac =>
    exact Or.inl h_ac
  | tail hab hbc ih =>
    rcases ih with h_ab | ⟨d, h_ad, h_db⟩
    · right
      rename_i y z
      use y
      exact ⟨h_ab, TransGen.single hbc⟩
    · right
      use d
      exact ⟨h_ad, TransGen.tail h_db hbc⟩

@[grind]
inductive ReflTransGen (r : α → α → Prop) (a : α) : α → Prop
  | refl : ReflTransGen r a a
  | tail {b c : α} : ReflTransGen r a b → r b c → ReflTransGen r a c

theorem ReflTransGen.transitive {α : Sort u} {r : α → α → Prop} {a b c} :
  ReflTransGen r a b → ReflTransGen r b c → ReflTransGen r a c := by
  intro hab hbc
  induction hbc with
  | refl => exact hab
  | tail _ h ih => grind [ReflTransGen]

theorem ReflTransGen.reflexive {α : Sort u} {r : α → α → Prop} :
  ∀ a : α, ReflTransGen r a a := by grind

@[grind]
inductive ReflGen (r : α → α → Prop) (a : α) : α → Prop
  | refl : ReflGen r a a
  | single {b : α} : r a b → ReflGen r a b

theorem ReflGen.reflexive {α : Sort u} {r : α → α → Prop} :
  ∀ a : α, ReflGen r a a := by grind

@[grind]
inductive EqvGen (r : α → α → Prop) : α → α → Prop
  | rel x y : r x y → EqvGen r x y
  | refl x : EqvGen r x x
  | symm x y : EqvGen r x y → EqvGen r y x
  | trans x y z : EqvGen r x y → EqvGen r y z → EqvGen r x z

theorem EqvGen.reflexive {α : Sort u} {r : α → α → Prop} :
  ∀ a : α, EqvGen r a a := by grind

theorem EqvGen.symmetric {α : Sort u} {r : α → α → Prop} :
  ∀ x y : α, EqvGen r x y → EqvGen r y x := by grind

theorem EqvGen.transitive {α : Sort u} {r : α → α → Prop} {a b c} :
  EqvGen r a b → EqvGen r b c → EqvGen r a c := by
  intro hab hbc
  induction hbc with
  | rel hr he => grind
  | refl => exact hab
  | symm _ _ => grind
  | trans _ h ih => grind [ReflTransGen]

namespace ars

universe u

/-- An abstract reduction system is simply a binary relation. -/
abbrev ARS (α : Type u) := α → α → Prop

variable {α β γ : Type u}


/-- Composition of two relations. -/
def RelComp (R : α → β → Prop) (S : β → γ → Prop) :
    α → γ → Prop :=
  fun a c => ∃ b, R a b ∧ S b c


infixr:80 " ;; " => RelComp

variable (R : ARS α)

/-- Identity relation (→⁰). -/
def idRel : ARS α :=
  fun a b => a = b


def pow : Nat → ARS α
| 0 => idRel
| n + 1 => R ;; pow n

def inv : ARS α :=
  fun a b => R b a

def symm : ARS α:=
  fun a b => R a b ∨ R b a


abbrev trans := TransGen R -- →+

abbrev reflTrans := ReflTransGen R -- →∗

abbrev symmTrans := TransGen (symm R)

abbrev symmReflTrans := ReflTransGen (symm R) -- ↔∗

abbrev equiv := EqvGen R

def joinable (a b : α) : Prop := ∃ c : α, (reflTrans R a c) ∧ (reflTrans R b c)

def isnormalform (a' : α) : Prop := ∀ x : α , ¬ R a' x

def isnormalformof (a' a : α) : Prop := reflTrans R a a' ∧ isnormalform R a'

def ChurchRosser : Prop := ∀ x y : α, symmReflTrans R x y ↔ joinable R x y

def Normalizing : Prop := ∀ a : α, ∃ a' : α, isnormalformof R a' a

def Terminating : Prop :=
  WellFounded (fun a b => R b a)

def confluent : Prop := ∀ x y z : α, reflTrans R x y → reflTrans R x z → joinable R y z
def semi_confluent : Prop := ∀ x y z : α, R x y → reflTrans R x z → joinable R y z
def locally_confluent : Prop := ∀ x y z : α, R x y → R x z → joinable R y z

end ars


theorem terminating_imp_normalizing {α : Type u} {R : ars.ARS α} (h : ars.Terminating R) :
    ars.Normalizing R := by
  unfold ars.Normalizing
  unfold ars.isnormalformof
  intro a
  -- 1. Perform well-founded induction on `a` using the termination of `R`
  apply h.induction (C := fun a => ∃ a', ars.reflTrans R a a' ∧ ars.isnormalform R a') a
  intro a ih
  -- 2. Case analysis on whether `a` can transition to some `y`
  by_cases h_step : ∃ y, R a y
  · -- Case: `a` can reduce to some `y`
    rcases h_step with ⟨y, hay⟩
    -- Apply the induction hypothesis to `y` to get its normal form `a'`
    rcases ih y hay with ⟨a', hya', hnf⟩
    use a'
    refine ⟨?_, hnf⟩
    -- Prepend the single step `R a y` to `y →* a'` using transitivity
    have hay_star : ars.reflTrans R a y := ReflTransGen.tail ReflTransGen.refl hay
    exact ReflTransGen.transitive hay_star hya'
  · -- Case: `a` cannot transition (it is already a normal form)
    use a
    refine ⟨ReflTransGen.refl, ?_⟩
    unfold ars.isnormalform
    intro y hy
    exact h_step ⟨y, hy⟩


def ars.WellInd (R : ars.ARS α) :=
  ∀ P : α → Prop, (∀ a : α, (∀ b : α, R a b → (P b)) → (P a)) → ∀ a : α, P a

theorem ars.hInd' {R : ars.ARS α} : ars.Terminating R → ars.WellInd R :=
  fun h Q hQ a ↦ h.induction (C := Q) a hQ


theorem ars.hInd {R : ars.ARS α} : ars.Terminating R ↔ ars.WellInd R :=  by
  constructor
  · intro h
    unfold ars.WellInd
    intro Q hQ a
    exact h.induction (C := Q) a hQ
  · intro h
    unfold ars.Terminating
    apply WellFounded.intro
    apply h (fun x => Acc (fun a b => R b a) x)
    intro a ha
    exact Acc.intro a ha

def ars.WellStrongInd (R : ars.ARS α) :=
  ∀ P : α → Prop, (∀ a : α, (∀ b : α, ars.trans R a b → (P b)) → (P a)) → ∀ a : α, P a


theorem ars.Inductions_Equivalent (R : ars.ARS α) : ars.WellInd R ↔ ars.WellStrongInd R := by
  constructor
  · -- Direction: WellInd R → WellStrongInd R
    intro h P hP a
    -- We define a stronger predicate: Q x := ∀ c, trans R x c → P c
    have hQ : ∀ x, ∀ c, ars.trans R x c → P c := by
      unfold ars.WellInd at h
      apply h (fun x => ∀ c, ars.trans R x c → P c)
      intro x ih c h_xc
      -- Deconstruct the transitive relation from x to c
      rcases transGen_cases h_xc with h_xc' | ⟨b, h_xb, h_bc⟩
      · -- Case 1: R x c (single step)
        apply hP
        exact ih c h_xc'
      · -- Case 2: R x b ∧ trans R b c (multiple steps)
        exact ih b h_xb c h_bc
    -- Now show P a using the strengthened predicate hQ
    apply hP
    intro b hab
    exact hQ a b hab
  · -- Direction: WellStrongInd R → WellInd R
    intro h P hP a
    unfold ars.WellStrongInd at h
    apply h P
    intro x ih
    apply hP
    intro y hxy
    apply ih
    exact TransGen.single hxy

theorem ConfluentImpliesLocallyConfluentent (R : ars.ARS α) :
  ars.confluent R → ars.locally_confluent R := by
  intro h
  unfold ars.locally_confluent
  intro x y z hxy hxz
  -- Lift the single steps hxy : R x y and hxz : R x z to reflexive-transitive closures
  have hxy_star : ars.reflTrans R x y := ReflTransGen.tail ReflTransGen.refl hxy
  have hxz_star : ars.reflTrans R x z := ReflTransGen.tail ReflTransGen.refl hxz
  -- Apply the confluence hypothesis h to the lifted steps
  exact h x y z hxy_star hxz_star



-- ONLY TILL THIS

example : ∃ R : ars.ARS α, ¬ (ars.locally_confluent R → ars.confluent R) := by sorry

theorem Newmen_lemma (R : ars.ARS α) : ars.locally_confluent R → ars.Terminating R → ars.confluent R := by
  sorry



/- Theorem 2.1.5 TRaAt -/
namespace Theorem_2_1_5
theorem ChurchRosserIffConfluent (R : ars.ARS α) : ars.ChurchRosser R ↔ ars.confluent R := by
  constructor
  · unfold ars.ChurchRosser
    unfold ars.confluent
    intro hcr a b c hab hac
    specialize hcr b c
    have t₁ : ars.symmReflTrans R b a := by
      sorry
    have : ars.symmReflTrans R b c := by
      unfold ars.symmReflTrans
      --apply ReflTransGen.tail t₁
      sorry
    grind
  · unfold ars.confluent
    unfold ars.ChurchRosser
    intro hconf a b
    specialize hconf a a b
    constructor
    · intro hsymm
      specialize hconf (by grind)
      have : ars.reflTrans R a b := by
        sorry
      exact hconf this
    · unfold ars.joinable
      intro hjoin
      rcases hjoin with ⟨c, hc⟩
      have t₁ : ars.symmReflTrans R a c := sorry
      have t₂ : ars.symmReflTrans R b c := sorry
      sorry

theorem ConfluentIffsemiConfluent (R : ars.ARS α) : ars.confluent R ↔ ars.semi_confluent R := by
  constructor
  · unfold ars.confluent
    unfold ars.semi_confluent
    intro hconf
    unfold ars.joinable
    unfold ars.reflTrans
    intro x y z Rxy hreft
    sorry
  · unfold ars.confluent
    unfold ars.semi_confluent
    intro hconf
    unfold ars.joinable
    unfold ars.reflTrans
    sorry
end Theorem_2_1_5


/-
R is transitive iff R* is transitive
 -/
namespace Excersice_2_4
lemma Acc_iff_of_iff {α : Sort u} {r₁ r₂ : α → α → Prop} (h : ∀ x y, r₁ x y ↔ r₂ x y) (x : α) :
    Acc r₁ x ↔ Acc r₂ x := by
  constructor
  · intro h1
    induction h1 with
    | intro x _ ih =>
      apply Acc.intro
      intro y hy
      exact ih y ((h y x).mpr hy)
  · intro h2
    induction h2 with
    | intro x _ ih =>
      apply Acc.intro
      intro y hy
      exact ih y ((h y x).mp hy)

lemma wellFounded_iff_of_iff {α : Sort u} {r₁ r₂ : α → α → Prop} (h : ∀ x y, r₁ x y ↔ r₂ x y) :
    WellFounded r₁ ↔ WellFounded r₂ := by
  constructor
  · intro wf
    apply WellFounded.intro
    intro x
    exact (Acc_iff_of_iff h x).mp (wf.apply x)
  · intro wf
    apply WellFounded.intro
    intro x
    exact (Acc_iff_of_iff h x).mpr (wf.apply x)

-- If an element is accessible in r, it is accessible in TransGen r
lemma Acc_transGen {α : Sort u} {r : α → α → Prop} {x : α} (h : Acc r x) : Acc (TransGen r) x := by
  induction h with
  | intro x _ ih =>
    apply Acc.intro
    intro y hy
    cases hy with
    | single h_yx => exact ih y h_yx
    | tail h_yz h_zx =>
      have ih_z : Acc (TransGen r) _ := ih _ h_zx
      cases ih_z with
      | intro _ ih_z' => exact ih_z' y h_yz

lemma Acc_of_transGen {α : Sort u} {r : α → α → Prop} {x : α} (h : Acc (TransGen r) x) :
  Acc r x := by
  induction h with
  | intro x _ ih =>
    apply Acc.intro
    intro y hy
    exact ih y (TransGen.single hy)
-- Show that →+ is Terminating iff → is Terminating

-- The main equivalence theorem for transitive closures
theorem wellFounded_transGen {α : Sort u} {r : α → α → Prop} :
  WellFounded (TransGen r) ↔ WellFounded r := by
  constructor
  · intro h
    apply WellFounded.intro
    intro x
    exact Acc_of_transGen (h.apply x)
  · intro h
    apply WellFounded.intro
    intro x
    exact Acc_transGen (h.apply x)

lemma transGen_inv {α : Type u} (R : ars.ARS α) (x y : α) :
    TransGen (fun a b => R b a) x y ↔ TransGen R y x := by
  constructor
  · intro h
    induction h with
    | single h => exact TransGen.single h
    | tail _ h_bc ih =>
      have h_cb : TransGen R _ _ := TransGen.single h_bc
      exact TransGen.transitive _ _ _ h_cb ih
  · intro h
    induction h with
    | single h => exact TransGen.single h
    | tail _ h_bc ih =>
      have h_cb : TransGen (fun a b => R b a) _ _ := TransGen.single h_bc
      exact TransGen.transitive _ _ _ h_cb ih

theorem TransTermiffRelTerm {α : Type u} (R : ars.ARS α) :
    ars.Terminating (ars.trans R) ↔ ars.Terminating R := by
  unfold ars.Terminating
  unfold ars.trans
  have h_eq : ∀ a b, (fun x y => TransGen R y x) a b ↔ TransGen (fun x y => R y x) a b := by
    intro a b
    exact (transGen_inv R a b).symm
  rw [wellFounded_iff_of_iff h_eq]
  exact wellFounded_transGen
end Excersice_2_4


namespace proveThisIsTerminating
def relm : ars.ARS (Nat × Nat) := fun a₁ a₂ =>
  match a₁, a₂ with
  | (0, m + 1), (a, b) => 0 = a ∧ m = b
  | (m + 1, n), (p, q) => (m = p ∧ n = q) ∨ (m + 1 = p ∧ n = q + 1)
  | _, _ => False

namespace relmBoolcheck
def relmCheck : (Nat × Nat) → (Nat × Nat) → Bool := fun a₁ a₂ =>
  match a₁, a₂ with
  | (0, m + 1), (a, b) => 0 = a ∧ m = b
  | (m + 1, n), (p, q) => (m = p ∧ n = q) ∨ (m + 1 = p ∧ n = q + 1)
  | _, _ => False
#eval relmCheck (0,4) (0,3)
#eval relmCheck (6,7) (5,7)
end relmBoolcheck


#print WellFounded.intro

example : ars.Terminating relm := by
  unfold ars.Terminating
  apply WellFounded.intro
  intro (n, m)
  induction n generalizing m with
  | zero =>
    induction m with
    | zero =>
      apply Acc.intro
      intro y hy
      rcases y with ⟨p, q⟩
      unfold relm at hy
      grind
    | succ n hn =>
      apply Acc.intro
      intro y hy
      rcases y with ⟨p, q⟩
      unfold relm at hy
      rcases hy with ⟨rfl, rfl⟩
      grind
  | succ n hn =>
    induction m with
    | zero =>
      apply Acc.intro
      intro y hy
      rcases y with ⟨p, q⟩
      unfold relm at hy
      rcases hy with ⟨rfl, rfl⟩ | ⟨_, h2⟩
      · exact hn 0
      · contradiction
    | succ m ih_m =>
      apply Acc.intro
      intro y hy
      rcases y with ⟨p, q⟩
      unfold relm at hy
      rcases hy with ⟨rfl, rfl⟩ | ⟨_, h2⟩
      · exact hn (m + 1)
      · injection h2 with hq
        rcases hq with rfl
        grind

end proveThisIsTerminating
