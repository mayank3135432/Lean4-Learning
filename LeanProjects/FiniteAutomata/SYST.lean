import Mathlib.Data.Set.Basic
--import Mathlib.Data.Finset.Basic

structure SYST (Inputs States Outputs : Type u) where
    isstartState : States → Prop
    Transition : States → Inputs → States → Prop
    OutputMap : States → Outputs


namespace exampleInstance
def newOne : SYST {s : String // s = "i"} {s : String // s = "a"} {n : Nat // n = 1} := {
    isstartState := fun g => True
    Transition := fun x₁ a x₂ => True
    OutputMap := fun s => ⟨1, by rfl⟩
}
end exampleInstance

def is_infinite_internal_behaviour_init {α β γ} [Inhabited α] [Inhabited β]
    (f : Nat → α × β) (S : SYST α β γ) (x₀ : β) (_ : S.isstartState x₀) : Prop :=
    S.Transition x₀ (f 0).1 (f 0).2 ∧ ∀ n, S.Transition (f n).2 (f n.succ).1 (f n.succ).2


def SYST.InfiniteInternalBehaviourInit {α β γ} [Inhabited α] [Inhabited β] (S : SYST α β γ) (x₀ : β) (hx₀ : S.isstartState x₀) : Type :=
    {f : Nat → α × β // is_infinite_internal_behaviour_init f S x₀ hx₀}

example (T₁ : True) (T₂ : True) : T₁ = T₂ := by
    rfl

inductive SYST.FiniteBehaviourInit {Inputs States Outputs} (S : SYST Inputs States Outputs) :
    States → List (Inputs × States) → Prop where
    |   nil {x₀ : States} : S.FiniteBehaviourInit x₀ []
    |   step {x : States} {s : Inputs} {x' : States} {path : List (Inputs × States)} :
            S.Transition x s x' →
                S.FiniteBehaviourInit x' path →
                    S.FiniteBehaviourInit x ((s, x') :: path)

def SYSTEM.externalOutputTrace {α β γ : Type} (S : SYST α β γ) (x₀ : β) (h : x₀ ∈ S.States)
    (beh : S.InfiniteInternalBehaviourInit x₀ h) : ℕ → γ
    | 0 => S.OutputMap x₀
    | n + 1 => S.OutputMap (beh.val n).2
