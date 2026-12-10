import Mathlib.Data.Real.Basic
import Mathlib.Data.NNReal.Basic
import LeanProjects.FeedbackControlConcurrent.SystemSpec

#check NNReal
--#check ℝ≥0

/-
# 2.7 Clocked systems
The notion of a system is general enough to be able to model a clock and also a system whose
transitions are synchronised with the ticks of the clock.
Notation 2.7.1. Let
B = {0, 1}
denote a set of binary values and let b range over B.
 -/

-- I am ... gonna use Prop instead. This is a ... choice I have to got to **justifiy.**
/-
2.7.1 Clock as a system
A clock ticking every τ units of time may be modelled as a system K whose state is time and whose
input is an arbitrary non-negative interval of time. A state x relates to x′ via time interval u if x′ = x+u.
The tick is modelled as an impulse occurring at multiples of τ .

 -/
def ClockSys (τ : NNReal) : SYSTEM NNReal {x : ℝ // 0 < x} Prop where
  isStartState := fun x => x = 0
  transition := fun x u x' => x' = x.val + u.val
  outputMap := fun x => ∃ n : Nat, x = n * τ

theorem ClockisDet : (ClockSys τ).isDeterministic := by
  unfold SYSTEM.isDeterministic
  simp only [ClockSys, NNReal.val_eq_coe, and_imp, Subtype.forall]
  rintro x y z u h₁ h₂ h₃
  rw [← NNReal.coe_inj, h₂, h₃]

namespace Proper

theorem PropIffTrue (hP : P) : P ↔ True := by
  constructor
  · intro h
    trivial
  · intro t
    exact hP
#check propext
theorem PropIffFalse (hnP : ¬P) : P ↔ False := by
  constructor
  · intro h
    exact False.elim (hnP h)
  · intro h
    exact False.elim h

-- Using **Classical** Beehive and **Propext** beehive, every P : Prop is either ⊤ ot ⊥

theorem EitherOr : ∀ P : Prop, P = True ∨ P = False := by
  intro P
  by_cases hP : P
  · exact Or.inl (propext (PropIffTrue hP))
  · exact Or.inr (propext (PropIffFalse hP))

#print EitherOr
#print axioms EitherOr

end Proper
-- ₛ
/-
2.7.2 Extending a system interface to accommodate a clock
To synchronise a system S with a clock, it is first necessary to extend the interface of the system to
accommodate an additional input of type B. The extension SK of S is SK = ⟨X, X0, U, −→
SK , Y, h⟩
where
 -/
def SYSTEM.Clocked (S : SYSTEM Xₛ Uₛ Yₛ) : SYSTEM Xₛ (Uₛ × Prop) Yₛ where
  isStartState := S.isStartState
  transition := fun x (u, P) x' => (S.transition x u x') ∧ P = True
  outputMap := S.outputMap

/-
**2.7.3 Synchronising a system with a clock**
The interconnect I wires the clock’s output as the second input of SK :
I = {(xK , xS , uK , uS , b) | hK (xK ) = b}
In the composite system T = K ×I SK , the transitions of a system SK are now synchronised to occur at
each clock tick. That is, the component xSK of xT is constant during the semi-open interval [iτ, (i+1)τ )
and changes only at multiples of τ . Thus we may now treat xSK (and ySK ) as functions over N⊬, the set
of naturals. Furthermore, inputs occurring at other than instances of the clock ticks effect no change of
state.
 -/
def ClockToSys (S : SYSTEM Xₛ uₛ Yₛ) : Interconnection (ClockSys τ) S.Clocked :=
  fun xₖ _xₛ _uₖ (_uₛ, B) => (ClockSys τ).outputMap xₖ = B

/-
In the composite system T = K ×I SK , the transitions of a system SK are now synchronised to occur at
each clock tick. That is, the component xSK of xT is constant during the semi-open interval [iτ, (i+1)τ )
and changes only at multiples of τ . Thus we may now treat xSK (and ySK ) as functions over N⊬, the set
of naturals. Furthermore, inputs occurring at other than instances of the clock ticks effect no change of
state.
 -/

/-

From here on, we will not explicitly model the clock or its composition with systems. Instead, we
assume that all systems we design are implicitly clocked and there is one global clock that drives all the
subsystems of a system.
 -/

-- ayo what
/-
The dynamics of a system S = ⟨X, X0, U, −→
S , Y, h⟩ suitably extended and interconnected with a
clock may now be described as a discrete dynamical system:
x[i] u[i]
−→
S x[i + 1] (2.1)
y[i] = h(x[i]) (2.2)
where i ∈ N⊬ denotes the ith clock cycle and x, u and y are functions from N⊬ to X, U , and Y
respectively -/
