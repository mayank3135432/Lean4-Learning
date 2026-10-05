inductive Term where
| Var (n : Nat)
| Abs (t : Term)
| App (t₁ t₂ : Term)

--def Term.Shift
