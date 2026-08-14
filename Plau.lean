import Plausible

example : ∀ (xs ys : Array Nat), xs.size = ys.size → xs = ys := by
  /-
  ===================
  Found a counter-example!
  xs := #[0]
  ys := #[1]
  guard: 1 = 1
  issue: #[0] = #[1] does not hold
  (0 shrinks)
  -------------------
  -/
  plausible

#eval Plausible.Testable.check <| ∀ (xs ys : Array Nat), xs.size = ys.size → xs = ys

example : ¬ ∀ (xs ys : Array Nat), xs.size = ys.size → xs = ys := by
  simp
  let as : Array Nat := #[3]
  let as' : Array Nat := #[5]
  refine ⟨as, ?_⟩
  refine ⟨as', ?_⟩
  grind
