import Mathlib
--import LeanCopilot

#check List.argmin_eq_none
#check Option.get
#check Option.isSome
#check Option.ne_none_iff_isSome
#check Finset.sort
#check Finset.mem_sort
#check Finset.sort_toFinset
-- Mathlib has no argmin for finset that is computable so I made my own
-- For the special case of a LinearOrder

def argminFinset [DecidableEq α] [LinearOrder α] (s : Finset α) (hne : s.Nonempty) (f : α → ℕ) : α := by
  have list_ne : (s.sort (fun a b => a ≤ b)) ≠ [] := by
    rw [←Finset.sort_empty (fun a b => a ≤ b)]
    apply Finset.Nonempty.ne_empty at hne
    by_contra nn
    simp only [Finset.sort_empty] at nn
    have : (s.sort (fun a b => a ≤ b)).toFinset = ((∅ : Finset α).sort (fun a b => a ≤ b)).toFinset := by
      simp [nn]
    rw [s.sort_toFinset (fun a b => a ≤ b)] at this
    rw [(∅ : Finset α).sort_toFinset (fun a b => a ≤ b)] at this
    exact hne this
  have : List.argmin f (s.sort (fun a b => a ≤ b)) ≠ none := by
    by_contra nn
    rw [List.argmin_eq_none] at nn
    exact list_ne nn
  exact Option.get (List.argmin f ((s.sort (fun a b => a ≤ b)))) (Option.ne_none_iff_isSome.mp this)

#check List.le_of_mem_argmin
#check List.not_lt_of_mem_argmin
#check not_lt

theorem hargminFinsett [DecidableEq α] [LinearOrder α] (s : Finset α) (hne : s.Nonempty) (f : α → ℕ) : ∀ xn ∈ s, f (argminFinset s hne f) ≤ f xn:= by
  intro x hx
  unfold argminFinset
  simp only
  rw [←Finset.mem_sort (fun a b => a ≤ b)] at hx
  rw [←not_lt]
  apply List.not_lt_of_mem_argmin hx
  aesop -- how does this even work ??? Feels like magic .


#check List.argmin_mem
theorem h2argminFinset [DecidableEq α] [LinearOrder α] (s : Finset α) (hne : s.Nonempty) (f : α → ℕ) : (argminFinset s hne f) ∈ s:= by
  unfold argminFinset
  simp only
  rw [←Finset.mem_sort (fun a b => a ≤ b)]
  apply List.argmin_mem (β := ℕ) (f := f)
  aesop
