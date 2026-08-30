
def powSqrAux (gas b e : Nat) : Nat :=
  match gas with
  | 0 => 1
  | gas+1 =>
    let e' := e / 2
    if e % 2 == 0 then
      powSqrAux gas (b * b) e'
    else
      b * powSqrAux gas (b * b) e'

def powSqr (b e : Nat) : Nat :=
  powSqrAux e b e


theorem toProve : ∀ b e : Nat, powSqr b e = b ^ e := by
    intro b e
    unfold powSqr
    unfold powSqrAux
    induction e
    simp
    rename_i n a
    by_cases hn : n = 0
    simp
    sorry
    sorry
