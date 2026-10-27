/-!
# Assignment 4, Question 2 - Peak Cell-Voltage Monitor via Mapcode (SOLUTION)

Both bugs from `Q2_Set1.lean` are fixed here:

* **Bug #1 (logic bug in `F`)**: the step function combined the next
  voltage sample with the running peak via `min` instead of `max`. Fixed
  below (`F`'s second clause). A monitor with this bug would silently
  report the *lowest* voltage seen, defeating the whole purpose of
  overvoltage protection.
* **Bug #2 (bug in a given, non-`sorry` proof's invariant)**: `θ` carried
  a spurious `+ 1` (`θ (remaining, best) = peakVoltageAcc remaining (best
  + 1)`), which made `θ_init`/`θ_preserved`/`θ_final` all state something
  false. Fixed below (`θ`'s definition drops the `+ 1`).

Every proof obligation is filled in below with **zero `sorry`**. Students
may use any tactic; this model solution needs none at all - every proof
here is a direct term (pattern-match + `rfl`/`absurd`/`congrArg`), exactly
like `bubbleSortMCV` in `Mapcode.lean`.
-/

universe u v w

-- === Mapcode library (given) ===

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

partial def runTillFix (x : m.X) : m.X :=
  let x' := m.F x
  if m.EQX x' x then x else runTillFix x'

def run : m.I → m.A :=
  m.π ∘ m.runTillFix ∘ m.ρ

end MapCodeUnverified

structure Mapcode extends MapCodeUnverified where
  f : I → A
  σ : X → Nat
  θ : X → A
  EQA : A → A → Prop := (· = ·)
  EQA_equiv : Equivalence EQA := by exact ⟨Eq.refl, Eq.symm, Eq.trans⟩
  σ_decreases : ∀ x, ¬ EQX (F x) x → σ (F x) < σ x
  θ_init : ∀ i, EQA (θ (ρ i)) (f i)
  θ_preserved : ∀ x, EQA (θ (F x)) (θ x)
  θ_final : ∀ x, EQX (F x) x → EQA (θ x) (π x)

namespace Mapcode
variable (m : Mapcode) [DecidableRel m.EQX]

instance : Trans m.EQA m.EQA m.EQA := ⟨m.EQA_equiv.trans⟩

def runTillFix (x : m.X) : {xf : m.X // m.EQX (m.F xf) xf ∧ m.EQA (m.θ xf) (m.θ x)} :=
  if hx : m.EQX (m.F x) x then
    ⟨x, hx, m.EQA_equiv.refl _⟩
  else
    let ⟨xf, hfix, hθ⟩ := runTillFix (m.F x)
    ⟨xf, hfix, calc
      m.EQA (m.θ xf) (m.θ (m.F x)) := hθ
      m.EQA _        (m.θ x)       := m.θ_preserved x⟩
  termination_by m.σ x
  decreasing_by exact m.σ_decreases x hx

def runWithProof (i : m.I) : {a : m.A // m.EQA a (m.f i)} :=
  let ⟨xf, hfix, hθ⟩ := m.runTillFix (m.ρ i)
  ⟨m.π xf, calc
    m.EQA (m.π xf) (m.θ xf)      := m.EQA_equiv.symm (m.θ_final xf hfix)
    m.EQA _        (m.θ (m.ρ i)) := hθ
    m.EQA _        (m.f i)       := m.θ_init i⟩

end Mapcode

-- === End of given library ===

namespace Q2

/-! ### The spec: `peakVoltage`, obviously correct by its own definition. -/

def peakVoltageAcc : List Nat → Nat → Nat
  | [], acc => acc
  | x :: xs, acc => peakVoltageAcc xs (max x acc)

def peakVoltage : List Nat → Nat
  | [] => 0
  | x :: xs => peakVoltageAcc xs x

#eval peakVoltage [3700, 3850, 3600, 4100, 3900]   -- 4100
#eval peakVoltage []                                -- 0

/-! ### The Mapcode instance

State `X = (remaining, best)`: `remaining` is the samples not yet folded
in, `best` is the running peak voltage so far. Each step peels one sample
off `remaining` and folds it into `best` via `max` (fix for bug #1). -/

@[reducible]
def peakVoltageMC : MapCodeUnverified where
  I := List Nat
  A := Nat
  X := List Nat × Nat
  ρ
    | [] => ([], 0)
    | x :: xs => (xs, x)
  F
    | (x :: xs, best) => (xs, max x best)   -- FIX (bug #1): was `min x best`
    | ([], best) => ([], best)
  π := Prod.snd

def peak (l : List Nat) : Nat :=
  peakVoltageMC.run l

#eval peak [3700]             -- 3700
#eval peak [4200]             -- 4200
#eval peak [3800, 3800, 3800] -- 3800
#eval peak [3700, 3850, 4100] -- 4100 (now matches the spec, unlike the buggy version)
#guard peak [3700, 3850, 4100] = peakVoltage [3700, 3850, 4100]
#guard peak [3900, 3600, 4000, 3700, 4050, 3500] = peakVoltage [3900, 3600, 4000, 3700, 4050, 3500]

/-- `θ (remaining, best) = peakVoltageAcc remaining best`, i.e. the peak of
`best` and everything still in `remaining`. This is preserved by every
step and matches the spec both at the start and at the fixpoint. (Fix for
bug #2: no spurious `+ 1`.) -/
@[reducible]
def peakVoltageMCV : Mapcode where
  toMapCodeUnverified := peakVoltageMC
  f := peakVoltage
  σ | (remaining, _) => remaining.length
  θ | (remaining, best) => peakVoltageAcc remaining best   -- FIX (bug #2): no `+ 1`
  σ_decreases
    | ([], _), h => (h rfl).elim
    | (x :: xs, _), _ => Nat.lt_succ_self xs.length
  θ_init
    | [] => rfl
    | x :: xs => rfl
  θ_preserved
    | ([], _) => rfl
    | (x :: xs, best) => rfl
  θ_final
    | ([], best), _ => rfl
    | (x :: xs, best), h =>
      absurd (congrArg (fun p => p.1.length) h) (Nat.succ_ne_self xs.length).symm

/-- The verified computation: `peakVerified l` really does equal
`peakVoltage l`, which is what a safety-critical overvoltage monitor must
guarantee. -/
def peakVerified (l : List Nat) : {a : Nat // a = peakVoltage l} :=
  peakVoltageMCV.runWithProof l

#eval (peakVerified [3900, 3600, 4000, 3700, 4050, 3500]).val   -- 4050
#guard (peakVerified [3900, 3600, 4000, 3700, 4050, 3500]).val = 4050
#guard (peakVerified []).val = 0
#check (peakVerified [3900, 3600, 4000, 3700, 4050, 3500]).property

end Q2
