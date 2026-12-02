theorem stuff (a b c : Nat) (h₁ : a = b) (h₂ : b = c) :
    a = c := by
  grind only

#print stuff
#print stuff._proof_1_1


/- example [CommRing α] [NoNatZeroDivisors α] (a b c : α) :
    a + b + c = 3 →
    a ^ 2 + b ^ 2 + c ^ 2 = 5 →
    a ^ 3 + b ^ 3 + c ^ 3 = 7 →
    a ^ 4 + b ^ 4 = 9 - c ^ 4 := by
  grind
 -/
