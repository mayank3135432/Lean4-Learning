/-
example (he : ∃ n, n > 0) : Nat := by
    have := he.1

example (he : ∃ n, n > 0) : Nat := by
    rcases he with ⟨n, hn⟩


example (he : ∃ n, n > 1) : Prop := by
    rcases he with ⟨n, hn⟩

example (he : ∃ n, n > 1) : ∃ n, n > 0 := by
    have := he.1
 -/
example (he : ∃ n, n > 1) : ∃ n, n > 0 := by
    rcases he with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    grind

-- (∃ P : Prop, P) : P ∧ P
#print And
#print Exists
#print Sigma
#print Sum
