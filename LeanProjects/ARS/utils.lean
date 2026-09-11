import Mathlib.Logic.ExistsUnique
#check ExistsUnique
#print ExistsUnique
-- few helper definitons
-- light lean . plake
/- macro "∃!" x:ident " : " t:term ", " b:term : term => `(ExistsUnique (fun ($x : $t) => $b))
macro "∃!" x:ident ", " b:term : term => `(ExistsUnique (fun $x => $b))
 -/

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
      refine ⟨y, ?_⟩
      exact ⟨h_ab, TransGen.single hbc⟩
    · right
      refine ⟨d, ?_⟩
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
