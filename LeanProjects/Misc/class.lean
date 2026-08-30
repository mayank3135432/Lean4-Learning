variable (A : Prop)
variable (B : Prop)

#check Prop
#check A
#check A ∨ B

#check A → A

theorem AimpA : A → A :=
  fun (h : A) => h

---------------------------------
-- Examples for [2026-08-13 Thu]
---------------------------------

-- Quick Recap of Rules

-- Brave Search https://search.brave.com/search?q=what+are+all+the+intro+and+elimination+rules+in+LEAN+for+propositional+logic%3F&source=desktop&conversation=0970ccf9b5dd3b5b1dbdd54eb5d53f3b48cf&shared=1

-- AND INTRO: And.intro (hp : A)  (hq : B) : A ∧ B
-- AND ELIM : And.left : (A ∧ B) → A
--            And.right : (A ∧ B) → B
-- OR INTRO : Or.inl : A →  A ∨ B
--            Or.inr : B →  A ∨ B

-- OR ELIM  : Or.elim : (A ∨ B) → (A → C) → (B → C) → C
-- IMP INTRO : Abstraction.  fun (a : A) : B => ...
-- IMP ELIM  : Function Application.
-- NOT INTRO : ¬ A  is short for A → False.  fun (a : A) : False
-- NOT ELIM  : ¬ A ∧ A  derives False and eliminates ¬

-- TRUE INTRO : trivial : TRUE
-- FALSE ELIM: False.elim :

theorem AimpA' : A → A :=
  fun (h : A) => h

theorem AndImpOr : (A ∧ B) → (A ∨ B) :=
  fun (h : A ∧ B) =>
    let ha := And.left h
    let haOrb : A ∨ B := Or.inl ha
    haOrb

#check AndImpOr



theorem trueIntro : True := True.intro
#check trivial

theorem falseElim (A : Prop) : False → A :=
  fun (h: False) => False.elim h

theorem notIntro (h: A → False) : ¬ A :=
  Not.intro h

theorem notElim (na: ¬ A) (a: A) : False :=
  Not.elim na a

---------------------------------
-- Examples for [2026-08-17 Mon]
---------------------------------

-- Classical Logic
-- https://leanprover-community.github.io/logic_and_proof/classical_reasoning.html

section
open Classical
variable (A : Prop)

example : A :=
byContradiction  (fun (h : ¬ A) => (sorry : False)) -- because we
-- don't have a proof yet

#check Classical.byContradiction


#check fun (h : ¬ A) => (sorry : False)


-- proving law of excluded middle from Contra

section
open Classical
theorem lem : A ∨ ¬ A :=
  let f : ¬ (A ∨ ¬ A) → False :=
        (fun (h :  ¬ (A ∨ ¬ A)) =>
          let g : A → False :=

              (fun (ha : A) =>
                let ana : A ∨ ¬ A := Or.inl ha;
                let p : False := Not.elim h ana;
                  p);
          let q : ¬ A := Not.intro g;

          let r : A ∨ ¬ A := Or.inr q;

          let s : False := Not.elim h r;
            s);
  let thm : A ∨ ¬ A := byContradiction f;
    thm

#check lem
end




section
open Classical

example : A ∨ ¬ A := by
  apply byContradiction
  intro (h1 : ¬ (A ∨ ¬ A))
  have h2 : ¬ A := by
    intro (h3 : A)
    have h4 : A ∨ ¬ A := Or.inl h3
    show False
    exact h1 h4
  have h5 : A ∨ ¬ A := Or.inr h2
  show False
  exact h1 h5

end


------------------------------------------
-- 2026-08-20 Thu: Predicate Logic in Lean
------------------------------------------

-- Predicates and Quantifiers

-- Propositions have type Prop
-- Predicates have type U → Prop

-- ForAll Introduction:
----------------------

--- Forall Introduction is simply the construction of a function that
--- takes a proof of ∀ x : α, P x  and an instantiation y:α
--- and returns a term of type P y.

-- Forall Elimination
---------------------

-- The elimination rule states: Given a proof ∀ x : α, p x and any
-- term t : α, we can assert p t via its proof obtained by applying p
-- to t.


-- See the following example:

section
example (α : Type) (P Q : α → Prop) :
    (∀ x : α, P x ∧ Q x) → ∀ y : α, P y :=
  fun h : ∀ x : α, P x ∧ Q x =>
    fun y : α =>   -- Forall Intro
      have hy : P y ∧ Q y := (h y) -- Forall Elim
      have hpy : P y := And.left hy
      hpy


--- Here is a more compact rendition of the above example
example (α : Type) (P Q : α → Prop) :
    (∀ x : α, P x ∧ Q x) → ∀ y : α, P y :=
  fun h : ∀ x : α, P x ∧ Q x =>
    fun y : α =>
      (h y).left

end

-- Existential  Introduction
-- -------------------------
-- to prove ∃ x : α, p x, it suffices to provide a suitable term t and
-- a proof of p t.

section

example : ∃ x : Nat, x > 0 :=
  have h : 1 > 0 := Nat.zero_lt_succ 0
  Exists.intro 1 h
--  ⟨1, h⟩  also works because Exists.intro creates a pair
end

-- Existential Elimination
-- -----------------------
--  It allows us to prove a proposition q from ∃ x
--  : α, p x, by showing that q follows from p w for some
--  value w.

--  Roughly speaking, since we know there is an x satisfying
--  p x, we can give it a name, say, w.

--  If q does not mention w, then
--  showing that q follows from p w is tantamount to showing that q
--  follows from the existence of any such x.

section
variable (α : Type) (P Q : α → Prop)

example (h : ∃ x, P x ∧ Q x) : ∃ x, Q x ∧ P x :=
  Exists.elim h
    (fun (w : α) (hw : P w ∧ Q w) =>  -- assumes w:α and p w ∧ q w
      ⟨w, ⟨hw.right, hw.left⟩⟩)

end
-- Another Example
-- Assumption that U is non-empty
section
variable (U : Type)
variable (u : U)
variable (p : Prop) -- predicate
example:  (∃ x : U, p) ↔ p :=
  Iff.intro
    (fun h1: ∃ _, p =>
      Exists.elim h1 (fun (_:U) (h2: p) => h2))
    (fun h1: p => ⟨u, h1⟩)
  end

-- Contrast this with the natural deduction proof of
-- (∀ x: U P x) → (∃ x: U P x)



-- Post the games as homework ungraded
