import Mathlib.Data.Set.Basic
--import Mathlib.Data.Finset.Basic

structure SYST (Inputs States Outputs : Type u) [Inhabited States] where
    isstartState : States → Prop
    Transition : States → Inputs → States → Prop
    OutputMap : States → Outputs
set_option trace.Meta.synthInstance true
def newOne : SYST {s : String // s = "i"} {s : String // s = "a"} {n : Nat // n = 1} := {
    isstartState := fun g => True
    Transition := fun x₁ a x₂ => True
    OutputMap := fun s => ⟨1, by rfl⟩
}

/- def Nats : SYST {s : String // s = "i"} Nat Nat := {
  isstartState := fun n => n = 0
  Transition := _
  OutputMap := _
} -/

def SYST.InfiniteInternalBehaviourInit {α β γ} [Inhabited α] [Inhabited β] (S : SYST α β γ) (x₀ : β) (_ : S.isstartState x₀) : Type :=
    {f : Nat → α × β //
        S.Transition x₀ (f 0).1 (f 0).2 ∧ ∀ n, S.Transition (f n).2 (f n.succ).1 (f n.succ).2}
