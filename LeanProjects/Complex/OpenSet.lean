import Mathlib.Data.Real.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Basic
--import Mathlib.Analysis.Real.Basic

def Ball (ε : { x : ℝ // 0 < x }) (z : ℂ) : Set ℂ :=
    {w | 0 < ‖z - w‖ ∧ ‖z - w‖ < ε}

#check Real.pi

def isOpen (S : Set ℂ) : Prop :=
    ∀ x ∈ S, ∃ ε : { x : ℝ // 0 < x }, ∀ a ∈ Ball ε x, a ∈ S


example (z : ℂ) : ‖z - 4‖ ≤ ‖z‖ ↔ z.re ≥ 2 := by
    sorry


#check ContinuousAt

def isContinous_at (f : ℝ → ℝ) (x : ℝ) : Prop :=
    ∀ ε > 0, ∃ δ > 0, ∀ x' : ℝ, |x' - x| < δ → |f x' - f x| < ε
#check ContinuousAt
#check Continuous
#print List.cons

def isConnected (S : Set ℂ) := ∃ path : ℝ → ℂ, ∀ x : ℝ, x ∈ Set.Icc 0 1 →
    ContinuousAt path x ∧ path x ∈ S


#check ℝ
