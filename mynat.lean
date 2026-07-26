inductive MyNat where
  | zero : MyNat
  | succ : MyNat → MyNat
deriving Repr
/-
inductive Bad where
  | mk : (Bad → Nat) → Bad -/

-- add (m,Succ n) = Succ (add (m,n) )

def add (a : MyNat) (b : MyNat) : MyNat :=
    match b with
        | MyNat.zero => a
        | MyNat.succ n => MyNat.succ (add a n)

#eval MyNat.succ MyNat.zero
#eval add (MyNat.succ MyNat.zero) (MyNat.succ (MyNat.succ MyNat.zero))


def mul (a : MyNat) (b : MyNat) : MyNat :=
    match b with
        | MyNat.zero => MyNat.zero
        | MyNat.succ n => add a (mul a n)
