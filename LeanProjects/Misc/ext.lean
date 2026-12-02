def successorSpec (n : Nat) : { m : Nat // m = n + 1 } := by
  refine ⟨n + 1, ?_⟩
  rfl

-- 3. Extract the raw value at runtime using `.val` (or `.1`)
def fastSuccessor (n : Nat) : Nat :=
  (successorSpec n).val

-- 4. Run it natively
#eval fastSuccessor 41  -- Outputs: 42
