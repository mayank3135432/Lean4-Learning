/- inductive nL (α :Type)
| head (α)
| cons (List α): nL -/

inductive nonList (α : Type)
|   sing (a : α) : nonList α
|   cons (head : α) (tail : nonList α) : nonList α



structure nonList2 (α : Type) where
    head : α
    cons : Option (nonList2 α)
