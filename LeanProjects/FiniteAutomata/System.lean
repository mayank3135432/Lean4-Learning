import Mathlib.Data.Set.Basic
import Mathlib.Data.Finset.Basic

structure SYSTEM {α β γ : Type u} where
    States : Set β
    startStates : Set β
    start_mem : startStates ⊆ States
    Inputs : Set α
    Transition : β → α → β → Prop
    transition_mem : ∀ {q a q'},
        q ∈ States →
        Transition q a q' → q' ∈ States
    transition_alphabet_mem : ∀ {q a q'}, Transition q a q' → a ∈ Inputs
    Outputs : Set γ
    OutputMap : β → γ
    output_mem : ∀ {q : β}, OutputMap q ∈ Outputs

--inductive SYSTEM.InternalBehaviour (S : @SYSTEM α β γ)
-- B S x₀ : ℕ → α × β
-- (u₀,x₁) → (u₁,x₂) → ... → (u_{n-1}, x_n)

def SYSTEM.InfiniteBehaviour' (S : @SYSTEM α β γ) (x₀ : β) (_ : x₀ ∈ S.States) : Type :=
    {f : ℕ → α × β //
        S.Transition x₀ (f 0).1 (f 0).2 ∧ ∀ n, S.Transition (f n).2 (f n.succ).1 (f n.succ).2}

/-
structure InfiniteBehaviour (S : @SYSTEM α β γ) (x₀ : β) where
    input : α
    nextState : β
    transition : S.Transition x₀ input nextState
    tail : InfiniteBehaviour S nextState -/
/-
inductive RunPath (α β : Type) [DecidableEq α] [DecidableEq β]
  (N : NonDeterministicFAwithoutEpsilonTrans α β) :
  α → List β → List α → α → Prop where
  | nil (q) : RunPath α β N q [] [q] q
  | step (q a q' w path r) :
      N.Transition q a q' →
      RunPath α β N q' w path r →
      RunPath α β N q (a :: w) (q :: path) r

 -/

inductive SYSTEM.FiniteBehaviour (S : @SYSTEM α β γ) :
    β → List (α × β) → Prop where
    |   nil {x₀ : β} (_ : x₀ ∈ S.States) : S.FiniteBehaviour x₀ []
    /- |   sing {x₀ : β} {s₀ : α} {x₁ : β} (_ : x₀ ∈ S.States) :
            S.Transition x₀ s₀ x₁ → S.FiniteBehaviour x₀ [(s₀, x₁)] -/
    |   step {x : β} {s : α} {x' : β} {path : List (α × β)} (_ : x ∈ S.States) :
            S.Transition x s x' → S.FiniteBehaviour x' path → S.FiniteBehaviour x ((s, x') :: path)


def SYSTEM.Composition (S₁ : @SYSTEM α₁ β₁ γ₁) (S₂ : @SYSTEM α₂ β₂ γ₂)
    (I : β₁ → β₂ → α₁ → α₂ → Prop)
    (hI : ∀ x₁ x₂ a₁ a₂, I x₁ x₂ a₁ a₂ →
        x₁ ∈ S₁.States ∧ x₂ ∈ S₂.States ∧ a₁ ∈ S₁.Inputs ∧ a₂ ∈ S₂.Inputs) :
        @SYSTEM (α₁ × α₂) (β₁ × β₂) (γ₁ × γ₂) :=
    let soo := {(x₁, x₂) : (β₁ × β₂) | ∃ a₁ a₂, I x₁ x₂ a₁ a₂}
    { States := soo
      startStates := soo ∩ (S₁.States ×ˢ S₂.States)
      start_mem := by simp only [Set.inter_subset_left]
      Inputs := S₁.Inputs ×ˢ S₂.Inputs
      Transition := fun (x₁,x₂) (a₁, a₂) (y₁, y₂) ↦
        S₁.Transition x₁ a₁ y₁ ∧ S₂.Transition x₂ a₂ y₂ ∧ I x₁ x₂ a₁ a₂ ∧ (y₁, y₂) ∈ soo
      transition_mem := by simp only [Prod.mk.eta, and_imp, imp_self, implies_true]
      transition_alphabet_mem := by grind
      Outputs := S₁.Outputs ×ˢ S₂.Outputs
      OutputMap := fun (x₁, x₂) ↦ (S₁.OutputMap x₁, S₂.OutputMap x₂)
      output_mem := by
        --grind [@S₁.output_mem, @S₂.output_mem] -- why this not work ??
        have t₁ := @S₁.output_mem
        have t₂ := @S₂.output_mem
        grind
        }
/-
theorem Yoo (S₁ : @SYSTEM α₁ β₁ γ₁) (S₂ : @SYSTEM α₂ β₂ γ₂) :
    S₁.FiniteBehaviour -/
