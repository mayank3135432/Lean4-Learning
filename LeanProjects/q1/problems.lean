/-
1.  Given the inductive definition of list below in Lean,
write a program called append which takes two lists and
concatenates them.
 -/
/- inductive myList {α : Type u} : Type u
|   nil
|   cons (a : α) (l : @myList α)

#check List

def MyList.append -/

--def mMax (l : NonEmptyList)

def MyAppend (l₁ : List α) (l₂ : List α) : List α :=
    match l₁ with
    |   [] => l₂
    |   a :: as => a :: MyAppend as l₂

#eval MyAppend [1,2,5,3] [7,1,3,7,3]
#eval MyAppend [1,2,5,3] []
#eval @MyAppend Nat [] []



inductive NonEmptyList : Type
|   sing (a : Nat)
|   cons : Nat → NonEmptyList → NonEmptyList

def findMax (l : NonEmptyList) : Nat :=
    match l with
    |   .sing a => a
    |   .cons a as => max a (findMax as)

#eval findMax (NonEmptyList.sing 3)
#eval findMax (NonEmptyList.cons 4 (NonEmptyList.sing 3))
/-
2. Construct a Fitch-style proof of the following:
not (P or Q) implies (not P) [Hint: you will need to use Or introduction and  Not Elimination and Not Introduction Rules]
 -/
/-
1  |  ¬(P ∨ Q)        Premise
2  |  |_ P            Assumption (for ¬-Introduction)
3  |  |  P ∨ Q        ∨-Introduction: 2
4  |  |  ⊥            ¬-Elimination: 1, 3
5  |  ¬P              ¬-Introduction: 2–4
6  ¬(P ∨ Q) → ¬P      →-Introduction: 1–5
 -/

example {P Q : Prop} : ¬ (P ∨ Q) → ¬ P :=
    fun hPQ hP => hPQ (Or.intro_left Q hP)

example {P Q : Prop} : ¬ (P ∨ Q) → ¬ P := by
    intro hPQ
    intro hP
    have : P ∨ Q := by apply Or.intro_left Q hP
    have my := hPQ this
    exact my



/-
3. (Forall P x -> Q x) -> (Forall P x) -> (Forall Q x)
 -/

example {P Q : α → Prop} : (∀ x, P x → Q x) → (∀ x, P x) → (∀ x, Q x) :=
    fun hPQ hP => fun x => (hPQ x) (hP x)
-- P → (Q → R) == P ∧ Q → Q

example {P Q : α → Prop} : (∀ x, P x → Q x) → (∀ x, P x) → (∀ x, Q x) := by
    intro hPQ hP x
    have this₁ := hP x
    have this₂ := hPQ x
    apply this₂
    exact this₁

example {P Q : α → Prop} : (∀ x, P x → Q x) → (∀ x, P x) → (∀ x, Q x) := by
    intro forallPQ
    intro x
    intro hp
    have hQ := forallPQ hp (x hp)
    exact hQ


example {P Q : α → Prop} : (∀ x, P x → Q x) → (∀ x, P x) → (∀ x, Q x) := by
    intro hpq hp x
    exact hpq x (hp x)

/-
example {P Q : α → Prop} : (∀ x, P x → Q x) → (∀ x, P x) → (∀ x, Q x) :=
    fun ha hp => by

        rcases
 -/
-- #check Forall




/-
4. EXTRA QUESTION ?
Construct a Fitch-style proof of the following:
		(∀ p : Prop, p ∨ ¬p) → (∀ q : Prop, ¬¬q → q)
 -/

/-
1  |  ∀p (p ∨ ¬p)                  Premise
2  |  |_ q                         Assumption (for ∀-Introduction)
3  |  |  |_ ¬¬q                    Assumption (for →-Introduction)
4  |  |  |  q ∨ ¬q                 ∀-Elimination: 1, [p ↦ q]
5  |  |  |  |_ q                   Assumption (for ∨-Elimination, Case 1)
6  |  |  |  |  q                   Reiteration: 5
7  |  |  |  |_ ¬q                  Assumption (for ∨-Elimination, Case 2)
8  |  |  |  |  ¬¬q                 Reiteration: 3
9  |  |  |  |  ⊥                   ¬-Elimination: 8, 7  (¬¬q and ¬q contradict)
10 |  |  |  |  q                   ⊥-Elimination (Ex Falso): 9
11 |  |  |  q                      ∨-Elimination: 4, 5–6, 7–10
12 |  |  ¬¬q → q                   →-Introduction: 3–11
13 |  ∀q (¬¬q → q)                 ∀-Introduction: 2–12
14 |  (∀p p∨¬p) → (∀q ¬¬q→q)       →-Introduction: 1–13
 -/


example : (∀ p : Prop, p ∨ ¬p) → (∀ q : Prop, ¬¬q → q) :=
    fun h q hnnq => Or.elim (h q) (fun w : q => w) fun hnq => (False.elim (hnnq hnq))

example : (∀ p : Prop, p ∨ ¬p) → (∀ q : Prop, ¬¬q → q) := by
    intro h q hnnq
    have hq := h q
    apply Or.elim hq
    intro qu
    exact qu
    intro hnq
    have := hnnq hnq
    apply False.elim
    exact this


example {P Q : Prop} : P → Q → P := by
  intro hp
  intro hq
  exact hp

example {P Q : Prop} : P → Q → P :=
    fun hp hq => hp

example {P Q : Prop} : P ∧ Q → Q ∧ P := by
  intro h
  constructor
  · exact h.right
  · exact h.left

example {P Q : Prop} : P ∧ Q → Q ∧ P :=
    fun h => ⟨h.right, h.left⟩

inductive List' (α : Type) : Type where
  | nil  : List' α
  | cons : α -> List' α -> List' α


example : (A ∧ B) → (A → B) := by
    intro hab
    intro hA
    exact hab.right
/-
example : (A ∧ B) → (A → B) := by
    intro hab
    exact ⟨hab.left, hab.right⟩
 -/

example : (A ∧ B) → (A → B) := fun hab _ => hab.right
--example : (A ∧ B) → (A → B) := fun hab => ⟨hab.left, hab.right⟩
