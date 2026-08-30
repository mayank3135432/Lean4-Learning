structure Mapcode (I : Type u) (A : Type v) (Xi : Type w) [DecidableEq Xi] where
  ρ : I → Xi
  F : Xi → Xi
  π : Xi → A
  f : I → A -- Specification map
  σ : Xi → Nat -- Bound function for termination
  θ : Xi → A -- Invariant function π ∘ F^⨅

  wf: -- Well-foundedness condition (proof that σ decreases) [14, 26]
    ∀ x : Xi, (F x ≠ x) → σ (F x) < σ x

  invariant : -- Invariant properties (initial, preservation, agreement at fixed points) [14, 26]
    (∀ i : I, θ (ρ i) = f i) -- Initial condition
    ∧ (∀ x : Xi, θ (F x) = θ x) -- Preservation
    ∧ (∀ x : Xi, (F x = x) → θ x = π x) -- Agreement at fixed points

namespace Mapcode
variable {I : Type u} {A : Type v} {Xi : Type w} [DecidableEq Xi]

-- `runTillFix` with invariant for verified Mapcode, returning the fixed point along with a proof of invariant preservation [14, 24].
def runTillFix (m : Mapcode I A Xi) (x : Xi) : {xFix: Xi // m.F xFix = xFix ∧ (m.θ xFix = m.θ x)} :=
  let x' := (m.F x)
  if hx : x' = x then
    ⟨ x, ⟨hx, rfl⟩ ⟩
  else
    let ⟨xf, ⟨hfix, hθ⟩⟩ := m.runTillFix x'
    ⟨xf, ⟨ hfix,
      hθ.trans (m.invariant.right.left x) ⟩⟩
  termination_by (m.σ x) -- Termination is guaranteed by the bound function σ [24, 28]
  decreasing_by
    apply m.wf
    intro h
    contradiction

-- `runWithProof` for verified Mapcode, returning a result along with a proof of its correctness [24, 28].
def runWithProof (m : Mapcode I A Xi) (i : I) : { a : A // a = m.f i } :=
  let x₀ := m.ρ i
  let ⟨ xout, ⟨hFix, hθ⟩ ⟩ := m.runTillFix x₀
  let result := m.π xout
  ⟨ result, by
    have hInit : m.θ x₀ = m.f i := by
      exact m.invariant.left i
    have hFix_prop : m.F xout = xout → m.θ xout = result := by
      apply m.invariant.right.right
    simp_all
  ⟩
end Mapcode

#check List
/- def factMap : Mapcode Nat Nat (Vector Nat i) where
    ρ := fun ii => sorry -/
