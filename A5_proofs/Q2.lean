-- === Mapcode library (given) ===
set_option linter.checkUnivs false
universe u v w

/-- A mapcode `(X, ρ, F, π)` for inputs `I` and answers `A`. -/
structure MapCodeUnverified where
  {I : Type u}
  {A : Type v}
  {X : Type w}
  ρ : I → X
  F : X → X
  π : X → A
  EQX : X → X → Prop := (· = ·)
  EQX_equiv : Equivalence EQX := by exact ⟨Eq.refl, Eq.symm, Eq.trans⟩

namespace MapCodeUnverified
variable (m : MapCodeUnverified) [DecidableRel m.EQX]

/-- Iterates `F` until a fixpoint; it need not terminate. -/
partial def runTillFix (x : m.X) : m.X :=
  let x' := m.F x
  if m.EQX x' x then x else runTillFix x'

/-- Runs the mapcode without a proof: `π (F^∞ (ρ i))`. -/
def run : m.I → m.A := m.π ∘ m.runTillFix ∘ m.ρ

end MapCodeUnverified

/-- A mapcode verified against the specification `f` by the bound function `β` and the
invariant `θ`. -/
structure Mapcode extends MapCodeUnverified where
  f : I → A
  β : X → Nat
  θ : X → A
  EQA : A → A → Prop := (· = ·)
  EQA_equiv : Equivalence EQA := by exact ⟨Eq.refl, Eq.symm, Eq.trans⟩
  β_decreases : ∀ x, ¬ EQX (F x) x → β (F x) < β x  -- `β` decreases at every step that is not a fixpoint
  θ_init : ∀ i, EQA (θ (ρ i)) (f i)                 -- `θ` equals `f i` initially
  θ_preserved : ∀ x, EQA (θ (F x)) (θ x)            -- `F` preserves `θ`
  θ_final : ∀ x, EQX (F x) x → EQA (θ x) (π x)      -- at a fixpoint, `θ` equals the answer

namespace Mapcode
variable (m : Mapcode) [DecidableRel m.EQX]

instance : Trans m.EQA m.EQA m.EQA := ⟨m.EQA_equiv.trans⟩

/-- Iterates `F` from `x` to a fixpoint `xf`, and proves `θ xf = θ x`. -/
def runTillFix (x : m.X) : {xf : m.X // m.EQX (m.F xf) xf ∧ m.EQA (m.θ xf) (m.θ x)} :=
  if hx : m.EQX (m.F x) x then
    ⟨x, hx, m.EQA_equiv.refl _⟩
  else
    let ⟨xf, hfix, hθ⟩ := runTillFix (m.F x)
    ⟨xf, hfix, calc
      m.EQA (m.θ xf) (m.θ (m.F x)) := hθ
      m.EQA _        (m.θ x)       := m.θ_preserved x⟩
  termination_by m.β x
  decreasing_by exact m.β_decreases x hx

/-- Runs the mapcode, and proves that the answer is `f i`. -/
def runWithProof (i : m.I) : {a : m.A // m.EQA a (m.f i)} :=
  let ⟨xf, hfix, hθ⟩ := m.runTillFix (m.ρ i)
  ⟨m.π xf, calc
    m.EQA (m.π xf) (m.θ xf)      := m.EQA_equiv.symm (m.θ_final xf hfix)
    m.EQA _        (m.θ (m.ρ i)) := hθ
    m.EQA _        (m.f i)       := m.θ_init i⟩

end Mapcode
-- === End of Mapcode library ===

/-!
# Q2: Verify Fibonacci

`fibMC` below is a mapcode for the Fibonacci numbers, verified by the bound
function `β` and the invariant `θ`. Some of its obligations may be false.

Tasks
1. Determine, for each obligation of `fibMC`, whether it holds.
2. For each obligation that fails, record its name and a counterexample state in
   the comment block `ANSWER`, one per line, in the form
   `<obligation> fails at (k, a, b)`.
3. Repair `fibProg` and `fibMC` so that all four obligations hold, and prove them
   by replacing the `sorry`s. Do not change the state space `X := Nat × Nat × Nat`
   or the specification `f := fib`, and make only changes that some obligation
   requires.

You may add your own helper definitions and theorems anywhere above their use.
No `sorry`, `admit`, `native_decide`. When done, uncomment the test.
-/

namespace Q2

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

/-- A state `(k, a, b)`: `k` steps remain, and `a`, `b` are consecutive Fibonacci numbers. -/
@[reducible]
def fibProg : MapCodeUnverified where
  I := Nat
  A := Nat
  X := Nat × Nat × Nat
  ρ n := (n, 0, 1)
  F | (k, a, b) => (k - 1, b, a + b)
  π s := s.2.1

/-- The verification. -/
@[reducible]
def fibMC : Mapcode where
  toMapCodeUnverified := fibProg
  f := fib
  β s := s.1
  θ | (k, a, b) => fib k * b + fib (k - 1) * a
  β_decreases := sorry
  θ_init := sorry
  θ_preserved := sorry
  θ_final := sorry

/- ANSWER
  One line per failing obligation, in the form `<obligation> fails at (k, a, b)`.
-/

/-- The verified run: `fibV n` is `fib n`, with a proof. -/
def fibV (n : Nat) : {a : Nat // a = fib n} := fibMC.runWithProof n

/-! ## Tests (uncomment when done) -/
/-
#guard (List.range 10).map (fun n => (fibV n).1) = [0, 1, 1, 2, 3, 5, 8, 13, 21, 34]
-/

end Q2
