import Paperproof
@[grind]
inductive myList (α : Type) where
  | nil : myList α
  | cons (head : α) (tail : myList α) : myList α

@[grind]
def rever {α : Type} (l : List α) : List α :=
  match l with
  | [] => []
  | a :: as => (rever as) ++ [a]

@[grind .]
theorem target{α : Type} (l : List α) (n : α) : (rever (l ++ [n])) = n :: rever l := by
  fun_induction rever
  · simp
    unfold rever
    simp
    unfold rever
    rfl
  rename_i a as ihi
  simp
  simp at ihi
  unfold rever
  rw [ihi]
  simp
  conv =>
    lhs
    unfold rever

theorem rev_rev (l : List α) : rever (rever l) = l := by
  fun_induction rever
  grind
  rename_i x xs ihi

  --have := target (rever xs) x
  grind -- uses target

#print rev_rev


theorem rev_rev2 (l : List α) : rever (rever l) = l := by
  fun_induction rever
  grind
  rename_i x xs ihi
  generalize hrev : rever xs = ls at *
  sorry


theorem lemma {α : Type} (l l': List α) (n : α)
  (hl : l' = rever l) : rever (l ++ [n]) = n :: l' := by
  rw [hl]
  fun_induction rever
  · simp
    unfold rever
    simp
    unfold rever
    rfl
  rename_i a as ihi
  simp
  simp at ihi
  unfold rever
  rw [ihi]
  simp
  conv =>
    lhs
    unfold rever
  sorry
