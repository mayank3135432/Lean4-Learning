import Mathlib

structure DeterministicFA (α β : Type) where
    State : Finset α
    Alphabet : Finset β
    Transition : {q : α // q ∈ State} → {a : β // a ∈ Alphabet} → {q : α // q ∈ State}
    startState : {q : α // q ∈ State}
    Final : {F : Finset α // F ⊆ State}

def myFA : DeterministicFA ℕ ℕ  where
    State := {1, 2, 3}
    Alphabet := {0, 1}
    Transition := fun q a =>
        match q.1, a.1 with
        |   1 , 0 => ⟨1, by simp⟩
        |   1 , 1 => ⟨2, by simp⟩
        |   2 , 0 => ⟨3, by simp⟩
        |   2 , 1 => ⟨2, by simp⟩
        |   3 , 0 => ⟨2, by simp⟩
        |   3 , 1 => ⟨2, by simp⟩
        |   _, _ => ⟨1, by simp ⟩  -- NO
    startState := ⟨1, by simp⟩
    Final := ⟨{2}, by simp⟩
/-
def RunHelp (DeFA : DeterministicFA α β) (stri : {li : List β // ∀ x ∈ li, x ∈ DeFA.Alphabet}) (currentState : α) (hcurrentState : currentState ∈ DeFA.State) : Bool :=
    if hs : stri.1 = [] then
        if currentState ∈ DeFA.Final.1 then True else False
    else
        RunHelp DeFA ⟨stri.1.tail, by sorry⟩ (DeFA.Transition ⟨currentState, by grind⟩ ⟨stri.1.head (by grind), by grind⟩) (by sorry)
-/

def Run
    (DeFA : DeterministicFA α β)
    (l : {li : List β // ∀ x ∈ li, x ∈ DeFA.Alphabet})
    : Bool :=

let finalState :=
  l.1.foldl
    (fun q a =>
      DeFA.Transition
        q
        ⟨a, l.2 _ (by
          -- proof that a is in the alphabet
          sorry)⟩)
    DeFA.startState

decide (finalState.1 ∈ DeFA.Final.1)
