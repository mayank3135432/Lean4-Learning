import LeanProjects.FeedbackControlConcurrent.SystemSpec
import LeanProjects.FeedbackControlConcurrent.TimeSpec

namespace DiningPhilosophers
/-
# 3.1.1 Philosopher as an autonomous non-deterministic system
An unconstrained philosopher (free to switch or stay) may be modelled as an autonomous, non-
deterministic, transparent system
Q = ⟨a : X = Act, a0 : X0 = {t}, −→
Q ⟩
where ∗
−→
Q is defined via the edges in 3.1:
t ∗
−→
Q t, t ∗
−→
Q h
h ∗
−→
Q h, h ∗
−→
Q e
e ∗
−→
Q e, e ∗
−→
Q t
Notation 3.1.1. We use the identifier a to range over Act -/

inductive Act
  | Thinking
  | Hungry
  | Eating

def UnconstraintedPhilosopher : SYSTEM Act Unit Act where
  isStartState := fun x => x = .Thinking
  transition := fun x _ x' =>
    x = .Thinking ∧ x' = .Hungry ∨
    x = .Hungry ∧ x' = .Eating ∨
    x = .Eating ∧ x' = .Thinking ∨
    x = x'
  outputMap := id

/-
**3.1.2 Choice deterministic philosopher**
The non-determinism of Q may be externalised by capturing the choice at a state as binary input b
of type B to the system.
The resultant system is deterministic with respect to the choice input. On choice b = 0 the system
stays in the same state; on b = 1 it switches to the new state. This is shown below in the construction of
a non-autonomous, deterministic system
P = ⟨a : X = Act, a0 : X0 = {t}, b : U = B, fP ⟩
where fP : Act × B → Act is defined as
fP (a, 0) = stay(a) (3.1)
fp(a, 1) = switch(a) (3.2)
and stay : Act → Act and switch : Act → Act are given by
stay(a) = a
switch(t) = h
switch(h) = e
switch(e) = t
 -/

def stay : Act → Act := id
def switch : Act → Act
  | .Thinking => .Hungry
  | .Hungry => .Eating
  | .Eating => .Thinking

def ChoicePhilosophers : SYSTEM Act Bool Act where
  isStartState := fun x => x = .Thinking
  transition := fun a b a' =>
    b = false ∧ a' = stay a ∨
    b = true ∧ a' = switch a
  outputMap := id

--def Fwd : UnconstraintedPhilosopher.RUNS → ChoicePhilosophers.RUNS := by

theorem Phil_Equiva (tr : Nat → Act) : B_omega UnconstraintedPhilosopher tr ↔ B_omega ChoicePhilosophers tr := by
  unfold B_omega
  unfold B_omega_from_State
  unfold SYSTEM.RUNS.Trace
  constructor
  · rintro ⟨x₀, ⟨hx₀, ⟨⟨run, hrun⟩ , ⟨hinit, htr⟩ ⟩⟩⟩
    refine ⟨x₀, ?_⟩
    constructor
    · exact hx₀
    ·
      let new_run : ℕ → Act × Bool := fun n =>
        ((run n).1, if (run (n + 1)).1 = stay (run n).1 then false else true )








end DiningPhilosophers
