/-
# 2.1 Specification, instance and behaviour
 -/

/-
A system specification (or type) is a tuple with six fields:
S = ⟨x : X, x0 : X0, u : U, −→
S , y : Y, h⟩
X, a set of states is called the state space of the system S. X0 ⊆ X is the set of initial states. U is
the input space. −→⊆ X × U × X is the input-state transition relation describing the set of possible
transitions, that is the dynamics. Y is the output space, and h : X −→ Y is the output function that
maps states to outputs. We elide the component X0 if X0 = X. U is unitary if it is a singleton {∗}. We
elide U , Y or h if U is unitary, Y = X or h is identity, respectively
 -/

structure SYSTEM (States Inputs Output : Type _) where
  isStartState : States → Prop
  transition : States → Inputs → States → Prop
  outputMap : States → Output


/-
S is deterministic if the relation −→
S is a partial function, non-deterministic otherwise. The transition
relation in a deterministic system is usually denoted by a transition function f : X × U → X.
 -/
def SYSTEM.isDeterministic (S : SYSTEM X U Y) : Prop :=
  ∀ x y z : X, ∀ u : U, S.transition x u y ∧ S.transition x u z → y = z

/-
autonomous if US is unitary, non-autonomous otherwise.
 -/
def SYSTEM.isAutonomous (_S : SYSTEM X U Y) : Prop := Nonempty U ∧ Subsingleton U

/-
A system is transparent, or white box if its
output function h is identity
 -/
def SYSTEM.isTransparent (S : SYSTEM X U X) : Prop := S.outputMap = id

/-
# 2.2 Runs and traces
We briefly describe the concepts of runs, fair runs and traces. A run is an infinite sequence of the
form
x0 u0
−→ x1 u1
−→ x2 u2
−→ . . .
where xi ∈ X for all i and x0 ∈ X0.
 -/

def SYSTEM.hasRun (S : SYSTEM X U Y) (run : Nat → X × U) : Prop :=
  ∀ n, S.transition (run n).1 (run n).2 (run n.succ).1

/-
A run is said to be fair if each u ∈ U occurs infinitely often in the
run
 -/

-- (shift f n) 0 = f n
-- (shift f n) m = f (n + m)
-- shift f n = λ m. f (n + m)

-- u ∈ f when ∃ m, (f m).2 = u
-- u occurs infinitely when ∀ n, u ∈ (shift f n)
-- u occurs infinitely when ∀ n, u ∈ (shift f n)
-- u occurs infinitely when ∀ n, ∃ m, ((shift f n) m).2 = u
-- u occurs infinitely when ∀ n, ∃ m, ((λ m. f (n + m)) m).2 = u
-- u occurs infinitely when ∀ n, ∃ m, (f (n + m)).2 = u

def SYSTEM.RUNS (S : SYSTEM X U Y) : Type
  := {run : Nat → X × U // S.hasRun run}
def SYSTEM.RUNS.isfair {S : SYSTEM X U Y} (run : S.RUNS) : Prop :=
  ∀ u : U,
    ∀ n, ∃ m, (run.val (n + m)).2 = u

example {S : SYSTEM X U Y} (run : S.RUNS) : run.isfair ∨ 1 = 1 := Or.inr rfl


/-
The trace of the above run is the infinite sequence (h(x0), h(x1), h(x2), . . .).
 -/
def SYSTEM.RUNS.Trace {S : SYSTEM X U Y} (run  : S.RUNS) : Nat → Y :=
  fun n => S.outputMap (run.val n).1

def B_omega_from_State (S : SYSTEM X U Y) (x₀ : X) (tr : Nat → Y) : Prop :=
  ∃ run : S.RUNS, (run.val 0).1 = x₀ ∧ run.Trace = tr
def B_omega (S : SYSTEM X U Y) (tr : Nat → Y) : Prop :=
  ∃ x₀ : X, S.isStartState x₀ ∧ B_omega_from_State S x₀ tr

/-
# 2.4 System composition
A complex system is best described as a composition of interconnected subsystems. We employ the
key idea of an interconnect due to Tabuada[48]. An interconnect between two systems is a relation that
relates the states and the inputs of two systems.
 -/

def Interconnection {Xc Uc Yc Xa Ua Ya} (_Sc : SYSTEM Xc Uc Yc) (_Sa : SYSTEM Xa Ua Ya) : Type _ :=
  Xc → Xa → Uc → Ua → Prop

def SYSTEM.Compose (S₁ : SYSTEM X₁ U₁ Y₁) (S₂ : SYSTEM X₂ U₂ Y₂)
  (I : Interconnection S₁ S₂) :
  SYSTEM {x : X₁ × X₂ // ∃ u₁ u₂, I x.1 x.2 u₁ u₂} (U₁ × U₂) (Y₁ × Y₂) where
  isStartState := fun x => S₁.isStartState x.val.1 ∧ S₂.isStartState x.val.2
  transition := fun x u y =>
    S₁.transition x.val.1 u.1 y.val.1 ∧
    S₂.transition x.val.2 u.2 y.val.2 ∧
    I x.val.1 x.val.2 u.1 u.2
  outputMap := fun x => (S₁.outputMap x.val.1, S₂.outputMap x.val.2)

/-
Notation 2.4.1 (Components of a composite). If D = C×I A then D.C and D.A refer to the projections
of the respective subsystems. The individual values e.g., D.C.x and D.A.x are abbreviated D.xC and
D.xA. When the composition D is clear from the context, we continue to use xC and xA, etc.
The restrictions of systems A and C are embedded as subsystems in the composite system. The in-
terconnected system A is different from the A that is unconnected. The former’s dynamics is governed
by the additional constraints imposed by the interconnect. Often we will define a system A, and then
its composition with another system. Subsequent references to A and its behaviour refer to the inter-
connected (and hence constrained) subsystem of the composite system. This could occasionally lead
to some ambiguity, specially when the interconnect is not clear from the context. In such a case, the
context will be made clear.
Second, since the interconnect completely defines the composite system, we will limit our description
of the composite system to the individual subsystems and the interconnect relation and rarely write down
the components of the composite systems.
The notion of Tabuada composition subsumes several other notions of composition
 -/

 -- Okay dawg

/-
**Example 2.4.1 (Synchronous Composition)**. The synchronous composition [25, 37], also called “par-
allel composition with shared actions” [36], is one in which two systems have input alphabets with
possibly non-empty intersection. The two systems simultaneously transition on any input that is in the
intersection; otherwise, each system transition to the input that is in its input space, the other process
does not advance.
 -/

def SYSTEM.Lift (S : SYSTEM X U Y) : SYSTEM X (Option U) Y where
  isStartState := S.isStartState
  transition := fun x u x' =>
    match u with
      | none => x = x'
      | some u => S.transition x u x'
  outputMap := S.outputMap

/-
The interconnect IH is defined as IH ⊆ Xc × Xa × (Uc ∪ ⊥) × (Ua ∪ ⊥), where
(xc, xa, uc, ua) ∈ IH iff
any of the following hold:
ua = uc and ua ∈ Ua ∩ Uc, or
ua = ⊥ and uc ∈ Uc \ Ua, or
uc = ⊥ and ua ∈ Ua \ Uc
 -/
def Synchronous {U : Type _} {A₁ A₂ : U → Prop}
  {S₁ : SYSTEM X₁ {u : U // A₁ u} Y₁} {S₂ : SYSTEM X₂ {u : U // A₂ u } Y₂} : Interconnection S₁.Lift S₂.Lift :=
  fun _x₁ _x₂ u₁ u₂ =>
    match u₁, u₂ with
      | some u₁, some u₂ => u₁.val = u₂.val ∧ (A₁ u₁.val ∧ A₂ u₁.val)
      | some u₁, none => A₁ u₁.val ∧ ¬ A₂ u₁.val
      | none, some u₂ => A₂ u₂.val ∧ ¬ A₁ u₂.val
      | none, none => False
