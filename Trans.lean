import Mathlib.Logic.Relation
import Mathlib.Logic.Function.Basic   -- optional, often useful

#eval 1 + 1


@[grind]
inductive TransGen {α : Sort u} (r : α → α → Prop) : α → α → Prop
  | single {x y : α} : r x y → TransGen r x y
  | tail {x y z : α} : TransGen r x y → r y z → TransGen r x z

theorem TransGen.transitive {α : Sort u} {r : α → α → Prop} {a b c} :
  TransGen r a b → TransGen r b c → TransGen r a c := by
  intro hab hbc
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


/-
inductive JoinGen {α : Sort u} (r : α → α → Prop) : α → α → Prop :=
  | rel x y : r x y → JoinGen r x y
  | refl x : JoinGen r x x
  | symm x y : JoinGen r x y → JoinGen r y x
  | join x y z : ReflTransGen r x z → ReflTransGen r y z → JoinGen r x y
 -/

/-
inductive JoinGen {α : Sort u} (r : α → α → Prop) : α → α → Prop where
  | join x y z : ReflTransGen r x z → ReflTransGen r y z → JoinGen r x y
 -/
#check Relation.EqvGen.rel

namespace ARS

universe u

/-- An abstract reduction system is simply a binary relation. -/
abbrev ARS (α : Type u) := α → α → Prop

variable {α β γ : Type u}

/-!
## Composition of relations
-/

/-- Composition of two relations. -/
def RelComp (R : α → β → Prop) (S : β → γ → Prop) :
    α → γ → Prop :=
  fun a c => ∃ b, R a b ∧ S b c


infixr:80 " ;; " => RelComp
/-!
## Derived relations
-/

variable (R : ARS α)

/-- Identity relation (→⁰). -/
def idRel : ARS α :=
  fun a b => a = b

/--
n-fold composition of a relation.

pow 0 = identity
pow (n+1) = R ;; pow n
-/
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

abbrev symmReflTrans := ReflTransGen (symm R) --↔∗

abbrev equiv := EqvGen R

def joinable (a b : α) : Prop := ∃ c : α, (reflTrans R a c) ∧ (reflTrans R b c)

def isnormalform (a' : α) : Prop := ∀ x : α , ¬ R a' x

def isnormalformof (a' a : α) : Prop := reflTrans R a a' ∧ isnormalform R a'

def ChurchRosser : Prop := ∀ x y : α, symmReflTrans R x y ↔ joinable R x y

def Normalizing : Prop := ∀ a : α, ∃ a' : α, isnormalformof R a' a

def Terminating : Prop :=
  WellFounded (fun a b => R b a)


end ARS
#check WellFounded
theorem Termination_implies_Normalizing : ARS.Terminating R → ARS.Normalizing R := by
  intro hT
  unfold ARS.Terminating at hT
  unfold ARS.Normalizing
  intro a
  unfold ARS.isnormalformof
  unfold ARS.isnormalform
  induction hT with
  | intro h =>
  sorry



#check Relation.flip_comp
#print WellFounded
#check ARS.symmReflTrans
#check ARS.joinable
#print ARS.isnormalformof

#check (Type 1) → (Type 2)
--def foo (x : Type 2)
def foo (n : Nat) := (Type 3)
def seq {α β γ : Type u} (f : α → β) (g : β → γ) := fun x => g ( f (x))
#check foo
#check type_of% foo
#check seq
#check type_of% seq
#check type_of% type_of% seq
#check (Nat → Nat) → (Nat → Nat) → Nat

#check List
#check [Nat, Prop, Bool]


def listEq [BEq α] (l1 l2 : List α) : Bool :=
  match l1, l2 with
  | [], [] => true
  | x::xs , y::ys => (x == y) ∧ listEq xs ys
  | _, _ => false

#check listEq
#check type_of% listEq

#eval listEq [1,2] [4,2]
#eval listEq [1,2] [1,2]

#print Nat
#check (inferInstance : BEq Nat)
--#check (inferInstance : DecidableEq Prop)
#check (inferInstance : DecidableEq Bool)
#check (inferInstance : DecidableEq Nat)
--#check (inferInstance : BEq Type)
--#eval Nat = Nat
