#print List

--inductive NonEmptyList

inductive myNat : Type where
|   zero
|   succ : myNat → myNat
deriving DecidableEq
