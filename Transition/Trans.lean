import Mathlib.Logic.Relation
import Mathlib.Logic.Function.Basic   -- optional, often useful
import Mathlib.Order.WellFounded
import Hammer
#eval 1 + 1


--#print Transitive

def isReflexive (r : α → α → Prop) : Prop := ∀ a : α, r a a
def isSymm (r : α → α → Prop) : Prop := ∀ a b : α, r a b → r b a
def isTransitive (r : α → α → Prop) : Prop := ∀ a b c : α, r a b → r b c → r a c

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

namespace ARS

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

end ARS
#check WellFounded
#check wellFounded_iff_isEmpty_descending_chain
example {R : ARS.ARS α} : ARS.Terminating R → ARS.Normalizing R := by
  unfold ARS.Terminating
  rw [wellFounded_iff_isEmpty_descending_chain]
  intro hT

  unfold ARS.Normalizing
  intro a
  unfold ARS.isnormalformof
  unfold ARS.isnormalform

  induction hT with
  | mk h =>
    simp at h

    sorry

example {R : ARS.ARS α} : ARS.Terminating R → ARS.Normalizing R := by
  by_contra
  simp only [Classical.not_imp] at this
  obtain ⟨hL, hR⟩ := this
  unfold ARS.Terminating at hL
  rw [wellFounded_iff_isEmpty_descending_chain] at hL
  unfold ARS.Normalizing at hR
  unfold ARS.isnormalformof at hR
  unfold ARS.isnormalform at hR
  simp only [not_forall, not_exists, not_and, not_not] at hR
  rcases hR with ⟨y, hy⟩
  induction hL with
  | mk hfoo =>
    simp at hfoo
    have : ¬ (∀ (a : ℕ → α), ∃ x, ¬R (a x) (a (x + 1))) := by
      simp

      sorry
    grind


def ARS.WellInd (R : ARS.ARS α) :=
  ∀ P : α → Prop, (∀ a : α, (∀ b : α, R a b → (P b)) → (P a)) → ∀ a : α, P a

theorem ARS.hInd {R : ARS.ARS α} {P : α → Prop} : ARS.Terminating R ↔ ARS.WellInd R :=  by
  constructor
  · contrapose
    sorry
  · intro hI
    sorry

def ARS.WellStrongInd (R : ARS.ARS α) :=
  ∀ P : α → Prop, (∀ a : α, (∀ b : α, ARS.trans R a b → (P b)) → (P a)) → ∀ a : α, P a

example (R : ARS.ARS α) : ARS.WellInd R ↔ ARS.WellStrongInd R := by
  sorry

example (R : ARS.ARS α) : ARS.confluent R → ARS.locally_confluent R := by sorry
example (R : ARS.ARS α) : ¬ ARS.locally_confluent R → ARS.confluent R := by sorry

theorem Newmen_lemma (R : ARS.ARS α) : ARS.locally_confluent R → ARS.Terminating R → ARS.confluent R := by
  sorry


#check Relation.flip_comp
#print WellFounded
#check ARS.symmReflTrans
#check ARS.joinable
#print ARS.isnormalformof

-- Standard infix usage
#eval 1 + 2      -- Returns 3

-- Prefix usage using a backslash
--#eval (\+) 1 2     -- Returns 3
-- turns out Gemini is wrong. Who could have guessed ??


#check Type → Prop
