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

def ChoicePhilosophers : SYSTEM Act Prop Act where
  isStartState := fun x => x = .Thinking
  transition := fun a b a' =>
    ¬ b ∧ a' = stay a ∨
    b ∧ a' = switch a
  outputMap := id

theorem ChoicePhilosophers_is_det : ChoicePhilosophers.isDeterministic := by
  simp only [SYSTEM.isDeterministic, ChoicePhilosophers, stay, id_eq, switch, and_imp]
  intro x y z P h₁ h₂
  cases x <;> grind

--def Fwd : UnconstraintedPhilosopher.RUNS → ChoicePhilosophers.RUNS := by


/-
The two systems P and Q are equivalent in behaviour.
**Proposition 3.1.1. Bω(Q) = Bω(P ).**
Proof. For both systems, the output space and state space are identical and the output functions are
identity functions. Thus state and output traces are identical.
Bω(Q) ⊆ Bω(P ): For each state trace x in Bω(Q), we construct an input-state trace in P and show
that the corresponding state trace in P is x.
For each i ∈ N⊬, let ai be the ith state in the trace a. Then there is an input-state transition a ∗
−→
Q a′.
If a = a′, then we construct the transition a 0
−→
P a′ of P . If a̸ = a′, then we construct the transition
a 1
−→
P a′.
Bω(P ) ⊆ Bω(Q): For the input-state transition a u
−→
P a′, we construct a transition a ∗
−→
Q a′ in Q.

 -/

-- ripe for degrindification
theorem Phil_Equiva (tr : Nat → Act) :
  B_omega UnconstraintedPhilosopher tr ↔ B_omega ChoicePhilosophers tr := by
  unfold B_omega
  unfold B_omega_from_State
  unfold SYSTEM.RUNS.Trace
  constructor
  · rintro ⟨x₀, ⟨hx₀, ⟨⟨run, hrun⟩ , ⟨hinit, htr⟩ ⟩⟩⟩
    refine ⟨x₀, ?_⟩
    constructor
    · exact hx₀
    · let new_run : ℕ → Act × Prop := fun n =>
        ((run n).1, (run (n + 1)).1 ≠ stay (run n).1)
      let nr : ChoicePhilosophers.RUNS := ⟨new_run, by
        unfold SYSTEM.hasRun
        intro n
        unfold ChoicePhilosophers
        simp only [Nat.succ_eq_add_one]
        by_cases hcond : (new_run n).2
        · apply Or.inr
          constructor
          · exact hcond
          · simp only [SYSTEM.hasRun, UnconstraintedPhilosopher, Nat.succ_eq_add_one] at hrun
            simp only [switch]
            rcases (hrun n) with hr₁ | hr₂ | hr₃ | hr₄
            · simp [new_run, hr₁]
            · simp [new_run, hr₂]
            · simp [new_run, hr₃]
            · simp only [← hr₄, new_run]
              simp only [stay, id_eq, ne_eq, new_run] at hcond
              exact False.elim (hcond hr₄.symm)
        · apply Or.inl
          constructor
          · exact hcond
          · simp [UnconstraintedPhilosopher, SYSTEM.hasRun] at hrun
            simp only [stay, id_eq, new_run]
            simp only [stay, id_eq, ne_eq, not_not, new_run] at hcond
            exact hcond⟩
      refine ⟨nr, ?_⟩
      simp only [ChoicePhilosophers, id_eq, new_run, nr]
      simp only [UnconstraintedPhilosopher, id_eq] at htr
      simp only at hinit
      exact ⟨hinit, htr⟩
  · rintro ⟨x₀, ⟨hx₀, ⟨⟨run, hrun⟩ , ⟨hinit, htr⟩ ⟩⟩⟩
    simp [ChoicePhilosophers] at htr
    simp [ChoicePhilosophers] at hx₀
    simp only [↓existsAndEq, UnconstraintedPhilosopher, id_eq, true_and]
    simp at hinit
    let new_run : ℕ → Act × Unit := fun n =>
        ((run n).1, ())
    let nr : UnconstraintedPhilosopher.RUNS := ⟨new_run, by
      simp only [SYSTEM.hasRun, UnconstraintedPhilosopher, Nat.succ_eq_add_one, new_run]
      simp only [SYSTEM.hasRun, ChoicePhilosophers, stay, id_eq, switch,
        Nat.succ_eq_add_one] at hrun
      intro n
      rcases (hrun n) with hr₁ | ⟨hr₂, hr₃⟩
      · simp [hr₁]
      · grind⟩
    refine ⟨nr, ?_⟩
    grind only



/-

**3.1.3 Interfacing control**
The Philosopher P needs to be extended to admit control input. Control is accomplished through
control input or command:
Cmd = {pass, !0, !1}
Notation 3.1.2. We use the identifier c : Cmd to denote a command.
The dynamics of a philosopher subject to a choice input combined with a control input may be
described as follows. With command c equal to pass, the philosopher follows the choice input b. With
the command equal to ! b, the input is ignored, and the command prevails in determining the next state
of the philosopher according to the value of b: stay if b = 0, switch if b = 1


 -/

inductive Cmd where
  | pass
  | prop (B : Prop)


/-
The philosopher system extended with a control input plays the role of a model and is given by the
transparent deterministic system
**M = ⟨a : X = Act, a0 : X0 = {t}, (b, c) : (UP × UF ) = B × Cmd, fM ⟩**
where UP denotes the preference (choice) and UF defines the forced (control) input and fM : Act ×
(B × Cmd) → Act is given by
fM (a, b, pass) = fP (a, b)e
fM (a, , ! b) = fP (a, b)
(In the second case, indicates an unnamed formal parameter whose name is not relevant because it is
never used subsequently.)
 -/

def ControlPhilosophers : SYSTEM Act (Prop × Cmd) Act where
  isStartState := fun x => x = .Thinking
  transition := fun a (B,c) a' =>
    match c with
      | .pass => ChoicePhilosophers.transition a B a'
      | .prop P => ChoicePhilosophers.transition a P a'
  outputMap := id

theorem ControlPhilosophers_is_det : ControlPhilosophers.isDeterministic := by
  simp only [SYSTEM.isDeterministic, ControlPhilosophers, and_imp, Prod.forall]
  intro x y z a cmd h₁ h₂
  cases cmd
  · simp only at *
    exact ChoicePhilosophers_is_det x y z a ⟨h₁, h₂⟩ -- srsly ? `grind` cannot do this ?
  · simp only at *
    rename_i B
    exact ChoicePhilosophers_is_det x y z B ⟨h₁, h₂⟩

/-
**3.1.4 Controller**
A controller is a transparent deterministic system C whose input is an activity and whose output
is a control signal of type Cmd. The controller’s role is to examine its input and compute an output
command based on the following control law: if its input is h, then the output is !1, otherwise it is pass3.
The controller’s state space is Cmd with initial state pass and its input a is an activity.
C = ⟨c : X = Cmd, c0 : X0 = {pass}, a : U = Act, fC ⟩
and fC : Cmd × Act → Cmd is defined as
fC (c, a) = gC (a)
gC (h) = !1
gC (e) = pass
gC (t) = pass
 -/

def gc : Act → Cmd
  | .Hungry => .prop True
  | _ => .pass

def Controller : SYSTEM Cmd Act Cmd where
  isStartState := fun x => x = .pass
  transition := fun c a c' =>
    c' = gc a
  outputMap := id

theorem Controller_is_det : Controller.isDeterministic := by
  simp only [SYSTEM.isDeterministic, Controller, gc, and_imp]
  intro x y z u h₁ h₂
  cases u <;> grind


def FeedbackComposition : Interconnection Controller ControlPhilosophers :=
  fun cy my cu (_mB, mc) => my = cu ∧ cy = mc


end DiningPhilosophers
