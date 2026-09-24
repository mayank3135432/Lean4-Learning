import LeanProjects.ARS.utils
--import LeanProjects.ARS.util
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
